import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 155655) (lf 495422350444281870) (lf 16443449557) (lf 83572547584016)) (node (lf 113811198697611) (lf 64874944544806) (lf 16242229475) (lf 1572928)) (node (lf 7969822190145161576596) (lf 1433759) (lf 7449960551) (lf 7969822190145161576596)) (node (lf 160532187676712) (lf 981897982156300426) (lf 136905574121688) (lf 160532187676712))) (node (node (lf 11208417415) (lf 62126769446957) (lf 118211594469526) (lf 105563317338136)) (node (lf 3422740499) (lf 136902151184537) (lf 1908841) (lf 128657222615126)) (node (lf 120409073885339) (lf 1745101) (lf 132506990543024) (lf 120409073885339)) (node (lf 3288670247) (lf 4058707078566841499662) (lf 1056891) (lf 3288670247))) (node (node (lf 10403045515) (lf 7084346957107568115856) (lf 1117012018828214424) (lf 126454307012636)) (node (lf 954862087519248530) (lf 103916399648939) (lf 1117024664621220008) (lf 136354877866086)) (node (lf 12684861589) (lf 127008023044231) (lf 134156727894194) (lf 12684861589)) (node (lf 58827831877675) (lf 114912858284177) (lf 3285391) (lf 58827831877675))) (node (node (lf 918828892453707914) (lf 133053390684339) (lf 14698520733) (lf 1425454)) (node (lf 963857191877664914) (lf 103916399599773) (lf 1941613) (lf 963857191877664914)) (node (lf 18144022437905) (lf 14564270217) (lf 8121147479) (lf 18144022437905)) (node (lf 4094042157) (lf 133605361377491) (lf 3350935) (lf 4094042157)))) (node (node (node (lf 1204363) (lf 97318524510351) (lf 4353854988144777773126) (lf 102264245534736)) (node (lf 7600842263877932630150) (lf 1515577) (lf 4353927054535982596166) (lf 133053792796736)) (node (lf 1269787) (lf 576496490458316848) (lf 7449927727) (lf 1269787)) (node (lf 12081004712) (lf 14027432139) (lf 1121530463204868280) (lf 12081004712))) (node (node (lf 84122371432583) (lf 132503030849709) (lf 66526426882073) (lf 1245208)) (node (lf 14161191059) (lf 1116998273120764056) (lf 136905372803303) (lf 128657491050586)) (node (lf 120409073868947) (lf 56630687948871) (lf 67627817787443) (lf 120409073868947)) (node (lf 11879653543) (lf 114912858300559) (lf 1007735) (lf 11879653543))) (node (node (lf 13624369291) (lf 8855301943827497287824) (lf 423388398255423514) (lf 95668115193886)) (node (lf 5838675991) (lf 846779546229620890) (lf 4501501009324950700106) (lf 136355548954736)) (node (lf 10805829787) (lf 1646665) (lf 1675403390463148084) (lf 10805829787)) (node (lf 129204361732267) (lf 1080978823360118984) (lf 3178789) (lf 129204361732267))) (node (node (lf 43433863553039) (lf 7852171315) (lf 119860996178076) (lf 105565599039546)) (node (lf 1253401) (lf 12953559221) (lf 132507057873069) (lf 1253401)) (node (lf 35736342732817) (lf 50033081294923) (lf 974963) (lf 35736342732817)) (node (lf 12685025453) (lf 1089990970954121427) (lf 3293511) (lf 12685025453)))) (node (node (node (lf 4765048839) (lf 11745419407) (lf 119311441748167) (lf 119856431841296)) (node (lf 97316511015053) (lf 8120705081) (lf 128108608643271) (lf 1687630)) (node (lf 50031738740763) (lf 12953559225) (lf 4722875450107926020144) (lf 50031738740763)) (node (lf 10847144907794660253702) (lf 15906513101) (lf 8255266907) (lf 10847144907794660253702))) (node (node (lf 110511187435657) (lf 132503030849681) (lf 119311441666201) (lf 136349643374616)) (node (lf 12013756563) (lf 67624059232307) (lf 136904835915945) (lf 1884262)) (node (lf 8043618171440365453450) (lf 118211393167559) (lf 4501537042520553046098) (lf 8043618171440365453450)) (node (lf 12416589993) (lf 114363102478478) (lf 974943) (lf 12416589993))) (node (node (lf 95117487743115) (lf 7718002739) (lf 14698569931) (lf 117658348077086)) (node (lf 87421443301523) (lf 33539064438813) (lf 130307900334283) (lf 87421443301523)) (node (lf 10671579287) (lf 14027399367) (lf 16443662549) (lf 10671579287)) (node (lf 129204361715851) (lf 63228026216531) (lf 3326245) (lf 129204361715851))) (node (node (lf 87420906365067) (lf 12148170901) (lf 6376054863) (lf 126456320278586)) (node (lf 101715094462601) (lf 12685058205) (lf 16175177901) (lf 101715094462601)) (node (lf 88521357598865) (lf 113813212455051) (lf 2039929) (lf 88521357598865)) (node (lf 15906349229) (lf 1089990970954113170) (lf 3342697) (lf 15906349229)))) (node (node (node (lf 13355786375) (lf 35737416622121) (lf 118761685926086) (lf 136349106503696)) (node (lf 7674638247921714299016) (lf 136902151184565) (lf 127558852821158) (lf 133054732320846)) (node (lf 102814874558611) (lf 869298094524989600) (lf 132507057660081) (lf 102814874558611)) (node (lf 95668787273862) (lf 15906480269) (lf 16443613373) (lf 95668787273862))) (node (node (lf 1138699) (lf 106114751733905) (lf 1117012018962530504) (lf 113260167282716)) (node (lf 86321931657363) (lf 549472143847800858) (lf 136904835670185) (lf 2031736)) (node (lf 10537361557) (lf 118210990497927) (lf 134706483716307) (lf 10537361557)) (node (lf 15637881001) (lf 62127843434513) (lf 8658034753) (lf 15637881001))) (node (node (lf 95118293082253) (lf 102816485367955) (lf 120410617757850) (lf 128653464518686)) (node (lf 118207768879239) (lf 106115557187741) (lf 129758144512170) (lf 118207768879239)) (node (lf 1318945) (lf 14564335817) (lf 136905641074869) (lf 1318945)) (node (lf 1053937981860438154) (lf 133605092925651) (lf 3309867) (lf 1053937981860438154))) (node (node (lf 113809185431687) (lf 16443187381) (lf 63229100089443) (lf 136351925076026)) (node (lf 119309428007061) (lf 1581231) (lf 7584211051) (lf 119309428007061)) (node (lf 106113677893777) (lf 120410416439435) (lf 4722911483303528431672) (lf 106113677893777)) (node (lf 26941189316623) (lf 1745107) (lf 3309941) (lf 26941189316623))))) (node (node (node (node (lf 141838208024582) (lf 495422350444249102) (lf 2007253) (lf 85771570872336)) (node (lf 113810124955783) (lf 64874944544790) (lf 16242262243) (lf 126456722931776)) (node (lf 7969822186296669536392) (lf 105565599940766) (lf 7449960527) (lf 7969822186296669536392)) (node (lf 1417385) (lf 1053962173263995018) (lf 136905574121656) (lf 1417385))) (node (node (lf 13355901063) (lf 62126769446953) (lf 1777753) (lf 113259898847256)) (node (lf 5570453523) (lf 136901614182553) (lf 66528037642343) (lf 136353804124246)) (node (lf 120407194820755) (lf 14228750536) (lf 132506722107568) (lf 120407194820755)) (node (lf 3825541159) (lf 4058707078566841466894) (lf 1056887) (lf 3825541159))) (node (node (lf 11476787339) (lf 8855301943827497320616) (lf 1794139) (lf 128653330300956)) (node (lf 1237015) (lf 12550824107) (lf 1925227) (lf 131957099724906)) (node (lf 12684861581) (lf 963883583378350214) (lf 134156727763122) (lf 12684861581)) (node (lf 58827831894059) (lf 132505178595473) (lf 3293443) (lf 58827831894059))) (node (node (lf 1171471) (lf 133052988022930) (lf 1794205) (lf 126455514972206)) (node (lf 963853893275631750) (lf 12685107373) (lf 1639371844329504812) (lf 963853893275631750)) (node (lf 35736342749209) (lf 15638012041) (lf 991351) (lf 35736342749209)) (node (lf 11879686315) (lf 120410953375891) (lf 3195205) (lf 11879686315)))) (node (node (node (lf 9799024774) (lf 11879702695) (lf 4353854988144777773078) (lf 105562780467216)) (node (lf 7600842271574581174410) (lf 4362543157) (lf 4353927054535982596134) (lf 136352327729216)) (node (lf 32437673631771) (lf 576496490458316832) (lf 7449731119) (lf 32437673631771)) (node (lf 1368103) (lf 1679563) (lf 8255332459) (lf 1368103))) (node (node (lf 110510650499207) (lf 106114751783081) (lf 136903762043093) (lf 126454038577176)) (node (lf 10403111059) (lf 1116994424494424216) (lf 132506789404873) (lf 131956025983066)) (node (lf 120409073868939) (lf 56630151012359) (lf 64329148555315) (lf 120409073868939)) (node (lf 12416524455) (lf 114912858267791) (lf 1007727) (lf 12416524455))) (node (node (lf 13624500363) (lf 1466419) (lf 549490837693284378) (lf 102265185058846)) (node (lf 2080563219) (lf 1548349) (lf 4501501009324950700074) (lf 136355683172466)) (node (lf 10805829783) (lf 7047028807) (lf 16712114419) (lf 10805829783)) (node (lf 102815948431499) (lf 941365585509941392) (lf 3195173) (lf 102815948431499))) (node (node (lf 25840603750411) (lf 7852204085) (lf 6376087639) (lf 113262180548666)) (node (lf 101715094462613) (lf 106115557073053) (lf 15906726093) (lf 101715094462613)) (node (lf 35736342700049) (lf 58829979639883) (lf 7986798679) (lf 35736342700049)) (node (lf 11879686285) (lf 981902380739747986) (lf 3318163) (lf 11879686285)))) (node (node (node (lf 9597689991) (lf 792729753094504590) (lf 119311441748119) (lf 1179664)) (node (lf 88520417992841) (lf 8120639513) (lf 128108608643239) (lf 126457662455886)) (node (lf 87421711769747) (lf 12953559217) (lf 4722875450107657584688) (lf 87421711769747)) (node (lf 127005338443943) (lf 14027432077) (lf 8255266875) (lf 127005338443943))) (node (node (lf 110512261243017) (lf 106114751766673) (lf 136903762043033) (lf 86871887822876)) (node (lf 14161240211) (lf 67623924949035) (lf 136905372803273) (lf 1917034)) (node (lf 8043618172539877081226) (lf 127007486189767) (lf 4501537042520553046066) (lf 8043618172539877081226)) (node (lf 11879653513) (lf 114363102445710) (lf 909407) (lf 11879653513))) (node (node (lf 112709673787531) (lf 7717937171) (lf 14698569883) (lf 119857371365406)) (node (lf 118207768879251) (lf 35738221977629) (lf 130307900334251) (lf 118207768879251)) (node (lf 10671579279) (lf 14564270279) (lf 16443662517) (lf 10671579279)) (node (lf 129205167022219) (lf 50033618214931) (lf 3162407) (lf 129205167022219))) (node (node (lf 113809185431691) (lf 16443154611) (lf 6376054815) (lf 128655343566906)) (node (lf 119307280507017) (lf 12684992669) (lf 132507057627309) (lf 119307280507017)) (node (lf 106113677910169) (lf 129207314784459) (lf 66528305946681) (lf 106113677910169)) (node (lf 15906218125) (lf 7852433491) (lf 3178861) (lf 15906218125)))) (node (node (node (lf 10134610055) (lf 35737416622097) (lf 118761685926038) (lf 85772107743256)) (node (lf 7674638256168252850316) (lf 136901614280857) (lf 1044962122311188646) (lf 136353267253326)) (node (lf 120407060603027) (lf 178126521466952) (lf 132506789224625) (lf 120407060603027)) (node (lf 126455515512999) (lf 1695823) (lf 2007229) (lf 126455515512999))) (node (node (lf 2885804043) (lf 132504104607913) (lf 977398781112287384) (lf 117658213859356)) (node (lf 117108257235091) (lf 549471593488007194) (lf 1117024664621465800) (lf 128658296356966)) (node (lf 10537361549) (lf 127008023109831) (lf 134706483716275) (lf 10537361549)) (node (lf 15637749897) (lf 132505178595533) (lf 8657969217) (lf 15637749897))) (node (node (lf 112710479126669) (lf 133603213615283) (lf 1794261) (lf 131951999451166)) (node (lf 118208171532435) (lf 12953559227) (lf 129758144315562) (lf 118208171532435)) (node (lf 18144022470681) (lf 15638077641) (lf 1117027414004367540) (lf 18144022470681)) (node (lf 1053944578930204810) (lf 118211795902611) (lf 3162419) (lf 1053944578930204810))) (node (node (lf 113810124972175) (lf 12685058197) (lf 194621209395299) (lf 113262583201856)) (node (lf 119309428007049) (lf 1581215) (lf 7584211047) (lf 119309428007049)) (node (lf 106113677861009) (lf 129206509461643) (lf 4722911483302723125304) (lf 106113677861009)) (node (lf 61026184060967) (lf 16443416787) (lf 3342709) (lf 61026184060967))))) (node (node (node (node (lf 1138823) (lf 495421800352890894) (lf 1745045) (lf 86871082516496)) (node (lf 113811198697607) (lf 64874944446486) (lf 1892455) (lf 128655746220096)) (node (lf 7969822190145161576584) (lf 1581121) (lf 7449960495) (lf 7969822190145161576584)) (node (lf 1482921) (lf 1679437) (lf 136905573990584) (lf 1482921))) (node (node (lf 13356032135) (lf 62126769446929) (lf 66526426882133) (lf 117657945423896)) (node (lf 10134659219) (lf 864792845361676440) (lf 13282160193960348811304) (lf 1785946)) (node (lf 120407194820747) (lf 1630279) (lf 1085497268139327664) (lf 120407194820747)) (node (lf 7046832169) (lf 4058707078016750108686) (lf 1056879) (lf 7046832169))) (node (node (lf 13624270987) (lf 8855234388183685070992) (lf 67626072694859) (lf 131951865233436)) (node (lf 2080579607) (lf 12550824091) (lf 61030076604459) (lf 133056611369066)) (node (lf 6936696433977169445004) (lf 1035941177416278150) (lf 133605831098546) (lf 6936696433977169445004)) (node (lf 58827831861259) (lf 132505178579089) (lf 3326211) (lf 58827831861259))) (node (node (lf 25840603766799) (lf 133053390676114) (lf 1745053) (lf 128654538260526)) (node (lf 963857191877664902) (lf 12685107357) (lf 16175177963) (lf 963857191877664902)) (node (lf 35736342749201) (lf 8560262142083443769480) (lf 7986896999) (lf 35736342749201)) (node (lf 12684992683) (lf 133605092909203) (lf 3293509) (lf 12684992683)))) (node (node (node (lf 1543626759) (lf 97318524477583) (lf 4353854988144777674774) (lf 113259361976336)) (node (lf 7600842271574581174406) (lf 4362543145) (lf 4353927054535982366758) (lf 117661569302606)) (node (lf 50029859676187) (lf 576496490458251296) (lf 1974385) (lf 50029859676187)) (node (lf 3154452519) (lf 15906480331) (lf 8255332443) (lf 3154452519))) (node (node (lf 110511187370119) (lf 132503030849705) (lf 119311441764505) (lf 128653061865496)) (node (lf 12013723795) (lf 1116998273120665752) (lf 132506789404841) (lf 133055537627226)) (node (lf 6862900449933387776138) (lf 12027664488512367419398) (lf 67627683307571) (lf 6862900449933387776138)) (node (lf 11342766217) (lf 114363102478534) (lf 1007711) (lf 11342766217))) (node (node (lf 7453250302387237781643) (lf 7717953587) (lf 549490837693218842) (lf 105563719991326)) (node (lf 2080563207) (lf 35738222026805) (lf 4501501009324950503466) (lf 2080563207)) (node (lf 10805829775) (lf 7047094345) (lf 136905641320661) (lf 10805829775)) (node (lf 129205167038635) (lf 1080978823225868432) (lf 3260709) (lf 129205167038635))) (node (node (lf 25840603750407) (lf 12416622771) (lf 6376087631) (lf 119859250413626)) (node (lf 119307280507029) (lf 12953559213) (lf 15906726061) (lf 119307280507029)) (node (lf 88521357631641) (lf 120410416455883) (lf 974951) (lf 88521357631641)) (node (lf 15906250925) (lf 1089988771796639890) (lf 3342691) (lf 15906250925)))) (node (node (node (lf 10134560903) (lf 1450033) (lf 119311441649815) (lf 128652524994576)) (node (lf 6493974569610265067656) (lf 66524816023577) (lf 128108608413863) (lf 128656685744206)) (node (lf 87421711769739) (lf 12953559201) (lf 132507057856721) (lf 87421711769739)) (node (lf 127004935774343) (lf 1941709) (lf 8255135803) (lf 127004935774343))) (node (node (lf 900812294115631238) (lf 132504104607917) (lf 136903762026649) (lf 102265050841116)) (node (lf 14161436819) (lf 549472143847866410) (lf 136905372803241) (lf 1966192)) (node (lf 1286173) (lf 113812943986823) (lf 4501537042520552914994) (lf 1286173)) (node (lf 15637815465) (lf 113813011087502) (lf 576527830432464990) (lf 15637815465))) (node (node (lf 95118293049483) (lf 63225878437907) (lf 14698504347) (lf 1294366)) (node (lf 87421443301511) (lf 35738221912093) (lf 130307900137643) (lf 87421443301511)) (node (lf 10671546511) (lf 15638012103) (lf 16712114389) (lf 10671546511)) (node (lf 837765199746654346) (lf 63228026183699) (lf 3211559) (lf 837765199746654346))) (node (node (lf 87420906365063) (lf 12685090997) (lf 6375989279) (lf 131953878499386)) (node (lf 119309428007063) (lf 7084401006900703232156) (lf 15906480301) (lf 119309428007063)) (node (lf 88521223381137) (lf 120410282221707) (lf 4722911483303528562776) (lf 88521223381137)) (node (lf 8707709976289488486540) (lf 7852466261) (lf 3285391) (lf 8707709976289488486540)))) (node (node (node (lf 11208351879) (lf 62126769446959) (lf 972895731106496662) (lf 86871619387416)) (node (lf 7674638256168252850312) (lf 106115288604825) (lf 127558852591782) (lf 1753174)) (node (lf 102814874558603) (lf 1679561) (lf 132506990739664) (lf 102814874558603)) (node (lf 126455112851590) (lf 61028197556295) (lf 1941693) (lf 126455112851590))) (node (node (lf 11476770955) (lf 132503030800529) (lf 1117012018962530456) (lf 119857237147676)) (node (lf 99516339658901) (lf 12685107379) (lf 1080992019110232232) (lf 131956831289446)) (node (lf 12684894365) (lf 118211393151111) (lf 133605898215603) (lf 12684894365)) (node (lf 8560118009301034123400) (lf 114912858316945) (lf 3162371) (lf 8560118009301034123400))) (node (node (lf 112711552868493) (lf 133603213598867) (lf 14698586269) (lf 136350046027806)) (node (lf 118208171532423) (lf 103916399665309) (lf 1062978719843958954) (lf 118208171532423)) (node (lf 18144022470673) (lf 14027399305) (lf 8121147507) (lf 18144022470673)) (node (lf 4094009387) (lf 133605361361107) (lf 3277107) (lf 4094009387))) (node (node (lf 113811198713999) (lf 7986421799) (lf 133606435250403) (lf 117660629778496)) (node (lf 6789122479188201341064) (lf 1532079) (lf 7584211023) (lf 6789122479188201341064)) (node (lf 864779649745649816) (lf 129207314768011) (lf 136905641238745) (lf 864779649745649816)) (node (lf 61026049810471) (lf 14295916693) (lf 3187075) (lf 61026049810471))))) (node (node (node (node (lf 1204359) (lf 11879702699) (lf 1761367) (lf 95667175669776)) (node (lf 6420178585566483398790) (lf 64874541793302) (lf 57731273252903) (lf 131954281152576)) (node (lf 7969822190145161560200) (lf 292766964886405152) (lf 7449927759) (lf 7969822190145161560200)) (node (lf 1482925) (lf 7315497035) (lf 136904768684216) (lf 1482925))) (node (node (lf 7305658333200028598407) (lf 106114751783085) (lf 66526426882121) (lf 119856968712216)) (node (lf 10403094675) (lf 1116998273120764072) (lf 13282196222757367775272) (lf 126458467762266)) (node (lf 120409073901723) (lf 56630151028807) (lf 1990771) (lf 120409073901723)) (node (lf 7046897705) (lf 114912858300615) (lf 1056863) (lf 7046897705))) (node (node (lf 11476885643) (lf 8855301943827497320592) (lf 549490837693284426) (lf 136349911810076)) (node (lf 47830836387863) (lf 12550758555) (lf 58830516477995) (lf 136355146301546)) (node (lf 1302559) (lf 1035945575462789254) (lf 2007157) (lf 1302559)) (node (lf 10994736881380184383498) (lf 132505178546321) (lf 3350935) (lf 10994736881380184383498))) (node (node (lf 43432789811215) (lf 4094074931) (lf 1679517) (lf 131953073193006)) (node (lf 963857191810515078) (lf 106115557138589) (lf 132507057873101) (lf 963857191810515078)) (node (lf 35736342732825) (lf 1663051) (lf 7986896983) (lf 35736342732825)) (node (lf 15906218155) (lf 133605361344659) (lf 3211591) (lf 15906218155)))) (node (node (node (lf 2617434119) (lf 11879702671) (lf 4353854987594686316566) (lf 117657408552976)) (node (lf 7600842271574514024582) (lf 4362543129) (lf 4353927053985891008550) (lf 119860592590926)) (node (lf 50031738724379) (lf 576496490189815840) (lf 4722875450107926216752) (lf 50031738724379)) (node (lf 6912598055) (lf 1712333) (lf 8255332411) (lf 6912598055))) (node (node (lf 92919001391241) (lf 106114751783057) (lf 136903762043081) (lf 131951596797976)) (node (lf 14161207443) (lf 1531963) (lf 136904835915977) (lf 136354072559706)) (node (lf 8043492070650799079562) (lf 12027736546106405347334) (lf 63228563054643) (lf 8043492070650799079562)) (node (lf 15637749927) (lf 936862535504150670) (lf 974959) (lf 15637749927))) (node (node (lf 86321394720907) (lf 3959840787) (lf 4501428942383386017818) (lf 113260301500446)) (node (lf 5838725143) (lf 35738222026781) (lf 4501501008774590709802) (lf 5838725143)) (node (lf 87421577519247) (lf 7047159881) (lf 136905641320629) (lf 87421577519247)) (node (lf 102816082649227) (lf 1728595) (lf 3309861) (lf 102816082649227))) (node (node (lf 43433863667727) (lf 12685058227) (lf 6376087583) (lf 1523770)) (node (lf 101715631349911) (lf 12953559197) (lf 16175177933) (lf 101715631349911)) (node (lf 88521357631633) (lf 129206509478091) (lf 974935) (lf 88521357631633)) (node (lf 12684992653) (lf 1089990970819895442) (lf 3211625) (lf 12684992653)))) (node (node (node (lf 11208302727) (lf 35737416622125) (lf 118211661586583) (lf 131951059927056)) (node (lf 7674566190327676371080) (lf 106115288703129) (lf 127558852821190) (lf 131955220676686)) (node (lf 120407194837147) (lf 12953526449) (lf 132507057856689) (lf 120407194837147)) (node (lf 127005338427527) (lf 1679501) (lf 2007277) (lf 127005338427527))) (node (node (lf 900812294652502150) (lf 132503030833297) (lf 136903761928345) (lf 105563585773596)) (node (lf 7748434236364146507923) (lf 549472143847866394) (lf 132506789159081) (lf 1982578)) (node (lf 10805813403) (lf 127008023060679) (lf 4501537041969656250418) (lf 10805813403)) (node (lf 12416524425) (lf 1712209) (lf 8658034801) (lf 12416524425))) (node (node (lf 112710479093899) (lf 11289920815357093109778) (lf 120410684874907) (lf 126454441230366)) (node (lf 118208171548823) (lf 11658617006051033448476) (lf 129758144512202) (lf 118208171548823)) (node (lf 720663361889681550) (lf 13490512009) (lf 16712114357) (lf 720663361889681550)) (node (lf 1053944579064430763) (lf 120410953392339) (lf 3162411) (lf 1053944579064430763))) (node (node (lf 96216999387271) (lf 12416622741) (lf 1859683) (lf 133053390143546)) (node (lf 101715094446217) (lf 1581243) (lf 1080994218401956012) (lf 101715094446217)) (node (lf 106113677893785) (lf 129207314800843) (lf 4722911483303528562744) (lf 106113677893785)) (node (lf 1433647) (lf 14564368595) (lf 3277173) (lf 1433647)))) (node (node (node (lf 13355835527) (lf 62125695688721) (lf 118761685827734) (lf 102264782405656)) (node (lf 7674638256168252833928) (lf 136902151184553) (lf 127008761233574) (lf 126458199326806)) (node (lf 120407060603019) (lf 1745097) (lf 132506990739632) (lf 120407060603019)) (node (lf 126455515504774) (lf 4058707078566841499718) (lf 16376496316) (lf 126455515504774))) (node (node (lf 13624254603) (lf 132504104607889) (lf 1117012018962432152) (lf 1277980)) (node (lf 117108525703317) (lf 12685107371) (lf 1117020816129196200) (lf 133056342933606)) (node (lf 10537312397) (lf 127007486173319) (lf 134156727894226) (lf 10537312397)) (node (lf 1400875) (lf 132505178595529) (lf 3187075) (lf 1400875))) (node (node (lf 918828891648401546) (lf 102266662445202) (lf 1794253) (lf 105564793733166)) (node (lf 711652314142883974) (lf 12685107381) (lf 129207784521898) (lf 711652314142883974)) (node (lf 35736342749213) (lf 15638143177) (lf 8121147495) (lf 35736342749213)) (node (lf 7315234859) (lf 120410819158163) (lf 3277117) (lf 7315234859))) (node (node (lf 113810124955787) (lf 7986372647) (lf 15705358563) (lf 119859653066816)) (node (lf 7969714099905612644488) (lf 1532063) (lf 7584210991) (lf 7969714099905612644488)) (node (lf 864779649745649808) (lf 1053962173398221003) (lf 136905641238713) (lf 864779649745649808)) (node (lf 495422350444281894) (lf 1777877) (lf 3219847) (lf 495422350444281894))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1982366c3e10831 0x197a367c613043e 0x182a32fc21f044a 0x181e32f8607043a) (w 0x182e27d84fd0d25 0xec232fc3590645 0x198a368c3b506a2 0x199a331c6bd09fe)) (q (w 0x198e33184fb0a12 0xc3a369c0650401 0x63c24746d58436 0x1ac425186b88daf) (w 0x1b6e167830c8db3 0xc3a36ec043010d 0x4443374225844a 0x1b861ac84408dbf))) (q (q (w 0xc8a371c47d092d 0x16542da46e58862 0x1ba614882808dcf 0xeca375c1af0981) (w 0xe2432f46ed8036 0xc8a378c3b30ddf 0xc8a379c3bd0782 0x63c0ff46f586e2)) (q (w 0x1be610e830e8def 0x107a37dc2cf0c89 0x164c33646fd81b2 0x158434f46ff8b22) (w 0x140435e47018abe 0x15ac351470389f2 0x1a92380c7010d82 0x1a8a382c69d08d6)))) (q (q (q (w 0xed2383c56f0ac6 0x15b436046f18de2 0x11bc32a47098ac6 0x70c100470b8d4a) (w 0x1c3e0b286128e1b 0x176a388c25d0015 0x8740ff45db8bfa 0xd441ac841e8e27)) (q (w 0x1c5e251857a8e2b 0xd441a283bb0645 0x1c6e136825e8e33 0x1c760f281e70b3d) (w 0x1bba38fc4e50a39 0x10cc2c3472187ee 0x1c962a585428e47 0x1922393c4e509ad))) (q (q (w 0x2a324c2fb05f2 0xeb2394c119023a 0x10b4372472b8676 0x2c03f86908dcb) (w 0x1cbe238869c8e5b 0x1a6a398c251050d 0x15bc33e47338ac6 0x1cde22f83228e6b)) (q (w 0x1ae239cc4330b09 0x1cf6340873b8522 0x173412b85c10bb9 0x1cfe2b1865c8b83) (w 0x171e0c085c70ba1 0x19522e8c54b0b09 0x13bc28e474188e6 0x1d162b186b88e87))))) (q (q (q (q (w 0x13623a3c54b0a81 0xf44225474988fa 0x1d362a585808e97 0x1d3e2db85bb0d15) (w 0x14823a8c5b70d71 0x16e435c475389de 0x50406047558d02 0x21a0a0c27b080a)) (q (w 0x9ee1d983ad008a 0x1bfc33985950d51 0x196c27c86588dff 0x1afc1e886a68eaf) (w 0x19c416786408eb3 0x1d76285867a8eb7 0x29c20281390181 0x4e63a0869c814f))) (q (q (w 0x1d0635b84790d65 0x1d7e31f810d0d49 0x1d8621683db0835 0x1d8e0d481af0a45) (w 0x148428f835b097d 0x140427d86c28ecb 0x195c08586408ecf 0x1d4435a47698ce2)) (q (w 0xd641af85228ea3 0x1b0c28286668ed7 0x13fc27c86648edb 0x136c24146658eda) (w 0x1414359476d8092 0xd923b8c6610edf 0x136a3b9c3bf0956 0xa123bac1e503e2)))) (q (q (q (w 0xcfc1d947778192 0x1dee0e182b88ef3 0xaa615681850551 0xaae0c181870555) (w 0x252156c251056d 0xa9a01ec03d0086 0x9023bec183030e 0x6ac0cd477f8362)) (q (w 0x1e060c786a68337 0x14ca3c1c3cf0a61 0xcf41da478584a2 0x1e260dc83648f0f) (w 0x1a923c5c1c30409 0x16f23c6c69108da 0x60400185c90bfa 0x1e4606282848f1f))) (q (q (w 0x1e4e36382910d09 0x16f62df85bd0005 0xeca2dfc351068d 0x94415a47958046) (w 0x1e66091800a8f2f 0xec23cdc28f0509 0xae22dfc3b50b7e 0x92c14142b9837e)) (q (w 0x1e7e0c582848f3b 0x18c23d0c215061d 0xa123d1c28f0522 0xa4c2bc47a5831e) (w 0x1ea61df83228f4f 0x18923d5c18f0409 0x18a23d6c681051e 0x1ae439e829302e6)))))) (q (q (q (q (q (w 0x1ebe1bb83b482e7 0x147c290835b0795 0x10c02284de8f63 0x1c141bb86908f67) (w 0xa4418747b58e5e 0x1ee627284d88f6f 0x167c3ddc5470a65 0x1a4423a86548f7b)) (q (w 0x1f0638583770f7f 0xa023e1c2cf0615 0xa4432647c584a2 0x1f2612885368f8f) (w 0x8023e5c4e10a21 0x116c39b47cd843e 0x1cbe39786908e6f 0x4a609483e308b1))) (q (q (w 0xa0a3e7c18f0405 0x1f4e14987d1818a 0xa123eac2510505 0xcc439b47d78186) (w 0x1f6e2d9848e8fb3 0xeca3eec4790dad 0x5c430747df877e 0x1f86255851c8c1f)) (q (w 0x1e341cd80830e59 0x1f9610a85228fc7 0x11623f3c5470af1 0x86c30b47e986ee) (w 0x199e0fb821d0cce 0x1a2a3f5c1c303fd 0xfe419147ed8526 0x1fc61f084588fdf)))) (q (q (q (w 0xec23f9c33b0769 0xcc419147f58082 0x8401284208fef 0x1fee1ff83228ff3) (w 0x106a3fec3310759 0x20061a287ff86a6 0x12fa390c721083d 0x200e28e8521036a)) (q (w 0x1082402c1e905e9 0xe2c1c14807867a 0x106c1a987fa9013 0x5341d8480b8842) (w 0x9240c18246901b 0x9260348200848f 0xa92407c18f0915 0x6e425e481184da))) (q (q (w 0x1062409c5810b0a 0x169c289481587f2 0x100c2c048178b66 0x53e0a783b49033) (w 0x51240dc4a3101d 0x206a40ec05505d6 0x150240dc5b30b62 0x87c101481f88ee)) (q (w 0x208e0c782869043 0xd0a412c5a7061d 0x1241da482786a6 0x1bf2414c07f02ae) (w 0x100c29f482b8dca 0xc2a417c3dd105b 0xddc1d648318b42 0x12e421785809067))))) (q (q (q (q (w 0x16040dc8584906b 0x1ffe3ff8420906f 0x9a429485c10301 0x16b42d4840a8b83) (w 0x20ee1c584589073 0x12723a5c5950e95 0x14fa41ec35b06a2 0x16e4185483f88fa)) (q (w 0x210e2dd85b49083 0xda422c23b0a3d 0x6dc423c01906ae 0x212e25485229093) (w 0x133a426c1110899 0x4c01b484f86d6 0x1082428c09f0136 0x7413d48538676))) (q (q (w 0x1243fa48558766 0x215e28585b48feb 0xdbc42cc4eb09ad 0x217603d83b290b7) (w 0x150a42fc24b0a85 0x151c42f48618f3a 0x218e194840c90bf 0x1602432c02901f9)) (q (w 0x43c15b48678a2a 0x1064011841a90d3 0xec400f83ac90d7 0x21ac1a2841890db) (w 0xeb4436834690df 0x21ce088844a90e3 0x102243ac3fb1025 0xe5419148778652)))) (q (q (q (w 0x12640d5858690f3 0x941a1487b8962 0x127a43ec4970932 0x1bac24f487f867e) (w 0x12a42c046eb892e 0x220e08882ba9103 0x21c2442c029012d 0x179418d488786de)) (q (w 0x157c2db85748bcb 0x12d40c445b78946 0x222e03383a09113 0xa0a446c0670745) (w 0x4ac22c488f819e 0x21362ca884c9123 0xe02449c3290911 0x225626c84d70096))) (q (q (w 0x106244bc4a10a3d 0x12a428e48998676 0x2276147830e9137 0x1ad23f1c7e30e15) (w 0x34c3b0489f8b76 0x1dce19987728ec3 0x22320b9c1730f7d 0x15bc2da488d88ea)) (q (w 0x170e2e180029143 0x602001c5c50005 0x172c0c045c58b92 0x172e2e681808b93) (w 0xc6a0c0c5cf0301 0x17f42e9431b8bc6 0x173e2fe85d68b9b 0xc6a2e4c5ff0b91))))))) (q (q (q (q (q (q (w 0x17d42e5431b8bfe 0x174e2f585e88b97 0x17922e1c5eb0b85 0x178400145d78bd6) (w 0x17862b186e88007 0x1c4a2f1c46f1099 0x11c3b645e589fe 0x17ae235874a8bd3)) (q (w 0x17d621384250bad 0xec22fec38b0fdd 0x16442da45ff8716 0x1c4e1b584468dd3) (w 0x1d2e1f580b50a81 0x14fa3b6c4ef1005 0xfe4416484d8a96 0x15041fd8544905b))) (q (q (w 0x1ba628186e89147 0xeb4452c0450705 0xf6444c48a78766 0x215642a849c9153) (w 0x222a455c0af07d5 0x10c0ec488b8772 0x22be3d08520915b 0x112a40fc24b103d)) (q (w 0x140444948b1821e 0x141a383b29167 0x21c41c188b5808a 0x22e600e800a916f) (w 0x2252298c5470a61 0x17bc25248bb89ca 0xf4443b44a58b92 0x21de23c84c88bdf)))) (q (q (q (w 0x111a45ec16b061d 0x7c21044478b1a 0x23061b58876917f 0xc8a461c0d70835) (w 0xfba462c46508ce 0x231e20f8419015e 0x12ac24b48c9866e 0x14ca466c3371197)) (q (w 0xcdc20f48cf88ee 0xd541a8851c91a3 0x14841ad851e91a7 0x235e06b841e91ab) (w 0x148a37ec3410df9 0x13bc19148d9847e 0x237623e84d691b7 0x237e2bd826b0a91))) (q (q (w 0x23862a883d90a7d 0x15022bac8df0ae9 0xdcc26b48df8aa6 0xb9c0c448e389ce) (w 0x17c62e385f091cb 0x662473c3370831 0x7940ea48e98352 0x23b619b873691d7)) (q (w 0x1262477c11f0fe1 0xc2a478c49f06aa 0x165c29f48f38512 0x23741c5889491eb) (w 0xd0420f48f788fa 0x23ee469841891f3 0x23f61ac835f0e3d 0x23ea47fc5290505))))) (q (q (q (q (w 0x150247dc4e511fa 0x167a480c55304b6 0x231a44ac8950a72 0x2322481c31f06a2) (w 0x29406048c9863e 0xc8a482c105020e 0x23e2483c46108ba 0x940cc490981ba)) (q (w 0x21ec485c499092e 0x243e27384d6921b 0xc8a488c4b30645 0x125a489c42f0856) (w 0xd4c43e4915895e 0x10d41914917892e 0xe3c32f4435886e 0xa842c3465f87fe))) (q (q (w 0x246e0d581989233 0x2162486c4a91219 0x6c42c3485986e6 0x139425a851f123b) (w 0x24860f18240923f 0x14922f7c5650bdd 0x117c4894923846e 0x249e1c78322924b)) (q (w 0x150a494c4af0e6d 0x11a2495c54f04b6 0x24b62a5859f05ca 0x14fa497c4f10b3d) (w 0x6d425e474b8e96 0x24ce19d84969263 0x24d61d6835310e1 0xc8a49bc4370e6d)))) (q (q (q (w 0x79c0ea493986de 0x24f623c84889277 0x14822acc5590b09 0x1bb420f493f89aa) (w 0x155440946ed867a 0x13b42cf4941863e 0x251619987369287 0x231a4a3c5970b01)) (q (w 0xec24a4c31f0662 0xdec26f894b8086 0x243e1b7890e929b 0x6624a7c01d0331) (w 0x2ec05b4951800a 0xc6e18d85e692a7 0x171a2f3c31f08d1 0x1fea4aac2210446))) (q (q (w 0x25141d949578716 0x25661aa83ac928b 0x14724adc37b0761 0xeec254872b071a) (w 0x257e1b783ac92bb 0x1ff23d4c3bb0f51 0xf9420d47fd877e 0x221e18e888692c3)) (q (w 0x148a4b1c8fd0ff5 0x7a42cf49658362 0x22941d949678a42 0x10e2452c33b0e56) (w 0x229a21cc31d0642 0x97a4b4c31d0662 0x12b4422496b84de 0x25be27288d492db)))))) (q (q (q (q (q (w 0xed24b8c4a91265 0xfdc1f74973867e 0x107c057889892eb 0x6a424e49778676) (w 0x2cc055885292f3 0x125c1af86ea92f7 0x12c4151858692fb 0x2456199891492ff)) (q (w 0x15d24c0c3910645 0x102a2bac5d70bf2 0x1b9446b45d787a2 0x235e08981568bf3) (w 0x31e2b380c70bad 0xf844c1c3310831 0xd4c47e88a6930b 0x251c28e4987863a))) (q (q (w 0x16124c5c4b31313 0x100c191498d8aae 0x167a4c7c38f0b3e 0x197c2c049918aae) (w 0x17ae08785ea9327 0xc8a4cac5530b3d 0x30c14147438e86 0x266614f8586932f)) (q (w 0x1cda3c1c7830831 0x7b42cf499b877e 0x267e23b848a933b 0x15da375c47d0dd5) (w 0x2bc00549a18e7a 0x137a4d2c0211347 0xfdc37849a788fa 0x26a6403833d083e)))) (q (q (q (w 0xc324d5c06f0401 0x8642e249ad843a 0xf143a94219842e 0x21240dd8586935f) (w 0x8344744849908e 0xfdc29f420d803a 0x26c623e88e98802 0xfaa4d9c0810769)) (q (w 0x64c24c49b587ee 0x22ae1fb88aa936f 0x10fa4dcc3890705 0x211a21ec43d063e) (w 0x10fe04b809b0366 0x27c0dd836310a1 0x26ee0d7819c90a3 0x15024dec35f0645))) (q (q (w 0x14824dfc25b0a9e 0x159c2eb49c183d2 0x270e1b5844c8baf 0x271622f83330645) (w 0xa3c39e84330c51 0x135c38a8980938f 0x197c20c49c99066 0x27360e184ca9397)) (q (w 0xeca15cc2b909b5 0x80a4e7c33d00f2 0x11dc26749d18316 0x275632f83ac93a7) (w 0x21400549d786f2 0xefc1d649d98102 0xc8c1c8894c93b7 0x4e419e83310016))))) (q (q (q (q (w 0x25363e087bf09ae 0x1f644e5c9cb1065 0x6c021800a93bb 0x137c4a689c9076a) (w 0xf8c1f083d70902 0x1efc09c87c113ba 0x9cc13147c18e16 0x14c62988580929b)) (q (w 0x107a4e4c65f0e55 0x127a4eec419134a 0x218424149df8f3e 0x18a435c829313be) (w 0x16c421684010856 0xcec44c80c31396 0x1efc09c88530e16 0x244c3d386b890c3))) (q (q (w 0x1fc42a1836d0a8e 0x25ec21185b10b4e 0x2c0698629015a 0x275c43086f10036) (w 0x214c385833b1132 0x27224efc7bf0272 0x125c1af832306da 0x272c43089df0906)) (q (w 0x1efc09c833b1132 0x275420c48618e16 0x19ba4eac7bf0272 0x63c128866105fa) (w 0x1ac42d882850506 0x1ae414980c310c2 0x1b9431484211226 0x1c2c3df89d506da)))) (q (q (q (w 0xdb635b81390832 0x2b44eac01b0015 0xdb447485450de2 0x1064210847f13ae) (w 0x1c2c3df81391396 0x4e43df87d910c2 0x8a43b2436d8e16 0x16cc10147d98306)) (q (w 0x20436b866090c3 0xeb41d8800b064a 0xf8c2d885b310da 0x11443df872b0d62) (w 0x1d0409c870b06da 0x1cac35883e10f82 0x1c2c1b684510f7e 0x274441e49cb8272))) (q (q (w 0x144c29886d893af 0x275c35887c10e82 0x16b42d885b30b4e 0xedc1f086b7079e) (w 0x1ad4367835b0cbe 0x184c3308065077e 0xf5c1c783230782 0x272c385813906da)) (q (w 0xed2298c6550f7e 0xc8c198853113b2 0xf5c22889cb071e 0x1efc385836d07c6) (w 0x1cdc3c641398272 0x14c6147830a86db 0x107a385c28f0505 0x2b4005474192ea)))))))) (q (q (q (q (q (q (q (w 0x11641fc89268f7f 0x25d64dc83b28f83 0x14c2390c7210765 0x20042104531859e) (w 0x26e61f085449003 0x92c12889cb8d6e 0x14fc139854493af 0x7743c749df87c2)) (q (w 0x277c12f85448f1f 0x16c438549df87c2 0x1e6609287988e17 0x1fea4f0c78d0272) (w 0xc0409c49e39076 0x37406d800a93cb 0x127c0d7819893cf 0x70c35949e9892e))) (q (q (w 0x27b617d813893d7 0x218236dc1690db5 0x1ec309821b00c6 0x27b434081390f1a) (w 0x1ada430c9e50cc2 0x11dc1e783e50f92 0x1ac419d89e910a6 0x16b42d88861031e)) (q (w 0x19bc4f286610f1a 0x4e406d800705fe 0x169c18447c98e0a 0x7cc0304861859e) (w 0x14841d8809b071a 0x86c35a86130786 0x271c4308215043a 0x44c059863f0836)))) (q (q (q (w 0x2406d87c902ae 0x279433087050f1a 0xbfc33789ed0d02 0x1fd400547c98272) (w 0x184c430c3c3139e 0x27be10e821b0d6a 0x1fd44f8c33d0015 0xfdc20f49f38766)) (q (w 0x402403c33d100e 0x271c31488c307fa 0x5a44128289051e 0x201c00581150c7e) (w 0x218430983bb0646 0x19844f6868113de 0x55c4f9871513ca 0x1e343e487e30272))) (q (q (w 0xef430943fd8e0a 0xfec412832302d2 0x10442c388130512 0xedc40b86d90942) (w 0x18a21fdc4850d6a 0x271c219882502ce 0x205c36c83fb0836 0x27bc41481150c7e)) (q (w 0x1c541db89ed0d02 0x1f243f1815713e6 0x198424287050f1a 0xff435a813913ca) (w 0xfec19d86b087f7 0x4e44d4800b1052 0x1f243f187050f1a 0xff63d286b087f7))))) (q (q (q (q (w 0x19843c685b10676 0x18a414780c313ca 0x1a0438283fb01ae 0x184a3d2c13913da) (w 0x86c35a88078786 0x16c41424817843a 0x1ac44e989e8904b 0x1acc0e18825031e)) (q (w 0x1e941da836706f6 0x35c0058629051e 0x1f8c1fd80c301ba 0x1a0417f866f0f92) (w 0x1e34382866113da 0x279409c85ad0b66 0xed41b384ce87f7 0x4e42d685b300f6))) (q (q (w 0x1e9445e86128f4b 0x205c2d3849f08ee 0x1f023e4c9e50cc2 0xcec1d380e30156) (w 0x53c3e047e3867e 0x1f8c3e486b306ee 0x3a441e83fb0272 0x2c041897281d3)) (q (w 0xddc3e081250246 0x1e640ab414f8272 0x3a43e4833f0756 0x20f40a786b30272) (w 0x1e643e040e987f6 0xfec09c833f074e 0x354068800a8757 0x1f041bc83a902ae)))) (q (q (q (w 0x18fa3e4c3fb0272 0x45c3f1c66f0db6 0x209609c85a7024e 0x1f24314828f01d1) (w 0x11dc3d28613104a 0x53c35983ab093e 0xfec0c786b1107a 0x279433088170316)) (q (w 0xeae17f866e81d3 0x20f40a786b30386 0x62c1fd813901d2 0x2794330818f0d62) (w 0x1e964f5866e81d3 0xccc1ca83df0645 0xddc41984db08b2 0x8040df81c30d66))) (q (q (w 0x1cb410d82ff0cde 0x18c03d80830c26 0xe6c1fd81390b66 0x2794330818f0d62) (w 0x1ac41fd894501d2 0x3a44f28661031e 0x1e64041877887bf 0x63c35880e907be)) (q (w 0x279433083fb0272 0xddc3bd86b281d3 0x279433085ad10da 0x45c31f82cf0212) (w 0xfec3cc81270cde 0x169c18643df8272 0x204c40d86b88ef7 0xffc20184770d62)))))) (q (q (q (q (q (w 0x1acc1bb84df029e 0x279433081bf0386 0xf0419181ff0d6a 0x5a430983c3077a) (w 0xb3c1ef88170ef6 0x49c08b866f0c7e 0x19841fd81390b66 0x161a074c0e913ca)) (q (w 0x18a43e4843706b6 0xc14144873d051e 0x118c31f412781d2 0xf7e18482cf029f) (w 0xfec2d38817024e 0xf7a093c9e50cc2 0x2a1efc3fb0b4e 0xec406a80d106f2))) (q (q (w 0x3561fd813902ae 0x2e408084610869 0x184c39686db0c7e 0x35403d808302aa) (w 0xa2439e828f0c52 0xfec09c85a707be 0x49c074839b060a 0xecc06a884687bf)) (q (w 0x148c03d809d0376 0x87410d86b50c26 0x4e409383df042a 0x19bc07489e50cc2) (w 0x278a06ac13905fe 0xf8c074c41b0ffe 0x1d4038800b024f 0xf7e09c81550e5e)))) (q (q (q (w 0x19bc2d386db029d 0x198410d813905fe 0xfec1ef861313ca 0x1f5435b43df81aa) (w 0x19bc2d883e10e5b 0x18a414780c305fe 0x1dee09c872f01ae 0x1cb23e4c33713d1)) (q (w 0x4e417f866f0b62 0x1cb44e989de8e5b 0xd9c1be86b30386 0x2c147877b08b2) (w 0x37406b80db0c52 0x16cc1ef81570186 0x279433083fb0b5a 0xbfc33780d50e5e))) (q (q (w 0x16c43ed43df8272 0x275c15b45b1831e 0xd0435885b108ee 0x19842d68421064a) (w 0x127a2d8c72f13ca 0x62c0c786b10682 0xf8415686b68e5b 0x54431f82cf0b62)) (q (w 0xf7c084811713c2 0x4e42d682ff0cde 0x35606a872f07f6 0xf7e26f893b09ad) (w 0x4e406a82fb0d01 0xfee1af849c81ab 0x18ea2d8c33b093d 0x70c37b463b88c6))))) (q (q (q (q (w 0xec41a887c08ef7 0xcdc19147db876a 0x206e0c5883c9027 0x137a412c33b13d1) (w 0xe54234482986ee 0x87c30448478b3e 0x173e2e785c490c3 0x227218dc31b0659)) (q (w 0x1284245432d843a 0xf361c783cc917b 0xcb249dc14b01a9 0x1a0406a81590b4e) (w 0x1f8a4a2c13905f6 0x5b40b886130b4e 0x35410e89450c52 0x4e417d868105fe))) (q (q (w 0x19823f1c9e50cc2 0x1c84429494593ca 0x1bc2390c33b0fe6 0x7fa4e9c3f70822) (w 0x1acc29081c3042a 0x1c641d8836f071a 0x1ad42d987198646 0xbfc33789a90fc6)) (q (w 0x251439086b1031e 0x4e44e987ff0842 0xfe438c49d387fe 0x274c20d841f0662) (w 0x19bc39086b1031e 0x4e42d982ff1352 0x1c663f186b5128a 0x1272246c18f0919)))) (q (q (q (w 0x52c38c49d38676 0x1f0238cc13901aa 0xd5420f49d78e2a 0x271c2c349e186be) (w 0x1a0406a828902e6 0x5ce187813905f6 0xdb44f08523042a 0x5642d389d70d6a)) (q (w 0x1c6406a81490f1a 0x275e09c82fb0d02 0x3540ac85a702e5 0x5ce09c82fb0d02) (w 0x120c359872d0fd5 0xc8c1ba83730016 0x19842d9817313c2 0xbfc33783d713ca))) (q (q (w 0x3540a480e907c2 0x18fa1bac1390f1a 0x5c40b786290a62 0x19bc1ba821b0c26) (w 0x279433081590b4e 0x35417d868105fe 0xdd638c89d70272 0x8740b989e106d9)) (q (w 0x4e417d868106ea 0x5ce38c89e50cc2 0x5cc093c123024d 0x24ec38c878d0272) (w 0x16b415a41738272 0x7c24f436d8386 0x8741004375803a 0x4e40a681728a63))))))) (q (q (q (q (q (q (w 0xfe41f6417381aa 0x1400480e28b5b 0x1cbc3da87da8b67 0x1ad238cc1730e0a) (w 0x63c358472d8fc6 0x18ee167863a8f1b 0xc2c10d860f0f59 0x3540ac85a7061a)) (q (w 0x4e417d8681128a 0xcd43ef45a782e6 0x1a0431d85a68c1f 0x4e417f866f05f6) (w 0x23d22d3c1730e0a 0x271446983e708fe 0xefc30783b30016 0xde438c8737063e))) (q (q (w 0x5240a6872d0fb6 0x1cbc382813901aa 0xdb4359417382e6 0x3540a4814d0e32) (w 0x5cc35b8251128a 0x52609c82ff0cde 0x5b431480c90e15 0x9440a482cf0c7e)) (q (w 0x19bc2d381730d6e 0x4e417d82ff0d02 0x12a424c40d581aa 0x52619983fa8273) (w 0xd1a0a6c4790995 0x100c2c2416d86aa 0xdb61a9834682e7 0x14722d3c4790a65)))) (q (q (q (w 0x13b40c4463b8966 0x1c6c13682c309b2 0x1d2a382c585106e 0xb0c26f84511226) (w 0xb0e2a5853f0a82 0xb0c38d89bd0b05 0x150429f80b50e0a 0xb0412f42c38a96)) (q (w 0x167c1c5826f09ba 0xb8c2cf42c189d6 0x1c6c136818909da 0xb0a26ec585106e) (w 0x2d416084dd11d2 0xb062a585410a7e 0xb0e26c838d09bd 0x1376034806f0c09))) (q (q (w 0x137432780650c19 0x183610e820289bb 0x1c16067856f0815 0x1912385c05b013d) (w 0x1c6633a865b0216 0x1a02396c4e909b1 0x1cbe0ac809f0e1e 0x19323d6c21d0cf5)) (q (w 0xfba3dac67b00de 0x156a3efc45307f2 0x1f8e2cf855b8806 0x127a47ac8f10685) (w 0xca433e493b88fa 0x11f424c49458d06 0x275e1fc83ea937b 0x1f62016c02d01fd))))) (q (q (q (q (w 0x13b426c49e389e2 0x27a4f5c1c913cb 0x139428f405d80ba 0x27be1f2880093db) (w 0x27ce14c829f0311 0x1824fac54b0b3d 0x27de04a809d0726 0x132a4fcc39509ed)) (q (w 0x27e42cf49fb88ee 0x106c43580de93f3 0xd6c28a83c893fb 0x13a426d49ff8722) (w 0x280e0e4872c9403 0x1d8a502c1b10a3d 0x12dc24c849706a2 0x282601880fe940f))) (q (q (w 0x282e0d581a90631 0x2702506c4a90a3d 0xe3c1e54a0f89e2 0x22c62ca88b08797) (w 0x28462ab82df0b3d 0x20da509c1b10a49 0x13942cf4a158aaa 0x28661e88536942f)) (q (w 0xc8a50dc29f0b05 0x1c1a24a1d878e 0x26d21a2c3ef118e 0x11f41604a1f9226) (w 0x288e1af84c09443 0x1b8e1af83530dc5 0xc8a512c4b10931 0x10a43144a27895e)))) (q (q (q (w 0x28a634e84298d72 0x28ae20c835510dd 0x28b611d82350311 0x1952517c2990311) (w 0xd4c4ab470f8e1e 0x136a518c3b30762 0xada519c3890722 0x2f40834a358216)) (q (w 0x1c36282870c946f 0x28e621a829b146d 0x12fc1af8363020d 0xc74190843a9477) (w 0x22ae20988aa947b 0x1a023efc0b30fbd 0xefc31d470f8e1e 0x11ce2398704947f))) (q (q (w 0x28022ebc46b0bad 0xd6448141c98392 0x17be23685ee8e0b 0x271a481c359130d) (w 0x164c4e64987860a 0x222e23a888a938f 0x1022063c46f018d 0x11c4431440988e2)) (q (w 0x218e2dc88ae88df 0x22e04580050119 0x236070800701c9 0x271a070c42f1291) (w 0x16ec19640e58a0a 0x14c627f8530865b 0x222a374c46d0dd1 0x16ec37c488b89fa)))))) (q (q (q (q (q (w 0x13de0f384f6915f 0x4b245fc01b117d 0x1f6a096c005000e 0x12544dd494986ee) (w 0xe241c04025804a 0x10261948408892b 0x13024ddc04b0b7d 0x7524e3c49911e2)) (q (w 0x273626c84d70096 0x1a42253c5f1094d 0x2a1dcc6130772 0x23d424f45f18102) (w 0x120c29e8458893f 0x1a942eb869c91eb 0xdac2664a418d6e 0x4be055812e9487))) (q (q (w 0xda522c0ab01bd 0xe640304a4786c6 0x29262ad892e8733 0x25622efc5cb0bbd) (w 0x25ca4acc4bd06b6 0xf8429f4973810a 0x29361f0886a9497 0x1612448c37d1121)) (q (w 0x161a527c55507fe 0x1812528c35b06b2 0xa4c3bb4605843e 0x160c50d8a2e8eef) (w 0x294e15285849437 0xc6a52ac18f0d25 0x166428f431b87e6 0x197c29145998b06)))) (q (q (q (w 0x8ec25a8a578b0e 0x13bc4c7852094b3 0x29762aa832314b7 0x141423c856d101d) (w 0x13bc5278322901f 0x295c2598a5d0b3e 0x167c28b858294af 0x142428286ba94bb)) (q (w 0x2986085863c94bf 0x22ce2b284791165 0x39252eca5d14ad 0x12a448540e588f2) (w 0x29742ab818894c7 0x295e52b823514b2 0x296617482ed0311 0x1941014a5d94ae))) (q (q (w 0x299e2a5858294cb 0x29a6348836b0d49 0x2982156c58f0559 0x12d42cc4a618222) (w 0x166652b8a5d0476 0x178a52bc57f0b3d 0x13c40c44a5d86d6 0x166414c829f14d7)) (q (w 0x15b40c787c494db 0x29c64f9859894df 0x166428f857f125d 0x29b453882ed046a) (w 0x163c2c586728b33 0x29c62b686be94db 0x189606780c50c49 0x29ce12885690505))))) (q (q (q (q (w 0x18ca3e2c5690f89 0x184a53ac10f0222 0x1dec358416182c2 0x1dee52f866f0d66) (w 0x19c432580650f9d 0x63c3604a778c12 0x29ee06a85b494f3 0x3a253ec3c30a45)) (q (w 0xd7c36640e987c2 0xd643664a7f86aa 0x11d41d24a8186a2 0x2a0e0678284874b) (w 0x80c0ff803b0f1d 0x2a1606782868f1f 0x207a184c21d0611 0x15dc2f0848b0a8e))) (q (q (w 0x27960e689e4903f 0xc2a543c18f0eed 0x2a544c28f02c6 0x12c44cc4a8b81b2) (w 0x1414d80de9333 0x155c3aa4a8d8012 0x2a460378690951f 0x2a4e285806f0405)) (q (w 0x1aea54ac7a90e3d 0xe8c1d0832906d6 0x199c3038686952f 0x1c340c786ba8c0f) (w 0x141434a46678406 0x6c41214a998a16 0x16ec2dc86c89537 0x25c0d98242953b)))) (q (q (q (w 0xa8c0c442438136 0x2a86056841a953f 0x2a8e19485070745 0x17ea552c5950899) (w 0x21fa4aac54912aa 0x3c0c84197832e 0x21fe4788322801f 0x127a3bcc0790ef1)) (q (w 0x6a44854aa786ea 0x2aae1bb886c9553 0x2892556c4a90b05 0xdbc26d41938326) (w 0x136a557c4e7144b 0x2ace2738ab186e6 0x1322107c20f0761 0xa642c24ab586d6))) (q (q (w 0x3342de4ab78a9e 0x2aee25689ec9573 0x2af627888d51189 0x1cda3dbc5b90f6d) (w 0xac41414abf91aa 0x2b0e21b88c49583 0x1712562c5bb061d 0xb3c51a45cd8b9a)) (q (w 0x1b441e683b0946b 0x7fe13e81fe879b 0x148443cc76b10f1 0x2b2611f8a7c958f) (w 0x2afa55cc0cb1571 0x15543d44acb89ca 0x2b3e41e87e0959b 0x12c450d4ad1918a))))))))) (q (q (q (q (q (q (q (q (w 0x2b4e05a825e9437 0x21fa56ac4e50a41 0x194243fc47d0aa2 0xffc56346518c4a) (w 0x1eee23b87ba958f 0x1f6a3e6c0650f99 0x2b5e26f87b3008e 0x136a56cc37707be)) (q (w 0x244256dc1e303da 0x13ce290852309e6 0x13cc1e2c3c51439 0x9e413a859e89e7) (w 0x299c1af89309223 0xd7c46249318ba2 0x1f8250ec5d114ce 0x13ac43f4add878e))) (q (q (w 0x15ec1fa854890ff 0xf1c2914adf8aee 0x155c4fc4ae18956 0x2b9656e88c495c7) (w 0x1aea193c3270911 0x1782381c7030ece 0x30c2eb47678496 0x2ba62568a7c95cf)) (q (w 0x1b5a16bc5df05ad 0x15bc44745df8652 0x161a575c24b0daf 0x2832576c3230972) (w 0x1a420f8c1f103d2 0x13e43554aef8a16 0x140c27c869695e3 0x2bd61b1803495e7)))) (q (q (q (w 0x2bde28585090d25 0x160c1ff835f0875 0x8f42914af98b0a 0x188257dc3c3096a) (w 0x18723f6c7a30fda 0x189620386250192 0x1612396c1cd0e59 0x1d2a57ec5570536)) (q (w 0x13ac5124aff8a96 0x16342c886c4944b 0x24e649c84d69603 0x622581c0cf0bad) (w 0x1f3a582c2e305be 0xa4444747cf8a12 0x1be614886f8911f 0x1ad2583c5910d65))) (q (q (w 0x1dc427f8b0989ca 0x92610d82489617 0x2c3628584ff0d2d 0xc8c587c4b70a45) (w 0x2c4e11e8aba9623 0xaea2dec5bd0be5 0x12322f9c28703fa 0xab435b448d8652)) (q (w 0x170605185c0962b 0x161a58bc1a90a3d 0x7ec1424b198952 0x1aa42c586ac9637) (w 0x9cc0c44b019602 0x198c23e8664963b 0x2c8616581f4963f 0x148a13ec27d1525))))) (q (q (q (q (w 0x157434c4b23895a 0x180e16786028d33 0x2c9627682f313e9 0x1be2593c4e51421) (w 0x158444746f98b72 0x2ba611e8ae8911f 0x2ca611e84b714f9 0x26b2595c04f012d)) (q (w 0x13a40fa49ad8b76 0x1612596c059039a 0x177a597c29b0a9e 0xa4434d45df8ade) (w 0x15bc2b6869e9663 0xa8c25885828d3f 0x2cd61288a189667 0x14fc2a080b50e35))) (q (q (w 0xc8c2758938966f 0x25064a08aec9273 0x160a576c2e30311 0x11dc3c24b398a9e) (w 0x2cf60e188829677 0x62259fc58f0cd1 0x15a45384b4183c6 0x19dc2c986c494e3)) (q (w 0xbb4524467794da 0x222e1b5888a8d8b 0xa5c5a1c29d0311 0x2d1e2b186ae968b) (w 0x2d260c382e913f1 0x2d2e36385910d5d 0x1b0a302c6050cb5 0x192a5a6c6750386)))) (q (q (q (w 0x19d25a7c66b00de 0x158c33c486190c2 0x5760ae863e96a3 0x187a5a9c5610d35) (w 0x25b2313c6270b2a 0xca435e4b5589ca 0x270e2c889c296af 0x1a325acc2330311)) (q (w 0x8cc18c468d96a6 0x61c3624b5382f2 0x2d6e27289cc8d8b 0x1325aec42f0979) (w 0xbac5a94b5f8716 0x2d86190844096a7 0x1afe2ae855f0d7d 0x1b2a175c2eb11c9))) (q (q (w 0x1afe35f86c10aca 0x107a34cc6990d35 0x74c26f4b638676 0x26764ce89f896cb) (w 0x1a3a4a1c2ed1285 0x11025b3c66b0b2a 0x110620d842106a6 0x209a5b4c33b0de1)) (q (w 0x912413c023082a 0xbac18c41ed83da 0x23c04d4b6b82ee 0x2db609280e88137) (w 0xe62523c1bb148d 0x7dc303439983e6 0x2d6611c8b588c0f 0x1982238c4711545)))))) (q (q (q (q (q (w 0x16643624aa39616 0x2a0e2b78a828d8b 0x177a585c2371659 0x61c52445df8a0e) (w 0x1dde2b187769493 0x1b52124c50b0491 0x141c2464b2d82ca 0x2cd62c68b34891b)) (q (w 0x80259ec5911679 0x11ac54b4b6f8a16 0x11d623a885688d7 0x2c2a42bc55f0af5) (w 0x11b44e14a9785c2 0x12362b5848c88db 0x199a4e1c56f1669 0x8dc279466794be))) (q (q (w 0x22fc00f874089e7 0x18b42c9861e8e83 0x2c2e03484708c3f 0x1852410c0651041) (w 0x18560e18b4d043e 0x1a9a59ac4ff0405 0x1a5a5a6c641021e 0x182e30586bd0a0e)) (q (w 0x2dc635885070d21 0x576309815d0ca9 0x2dce33985010ce1 0x2dd632085010c85) (w 0xec25bbc15b0c7d 0xc8a104c4db0412 0x140c34948e791ce 0x19c42ca86a696f3)))) (q (q (q (w 0x2df64a1818896f7 0x2dfe33a84fb0ce1 0x2e0635a84fb0d61 0x2e0e337858f0d6d) (w 0x19e25c2c58f0ce9 0x164c3594b878b1e 0x11b25c5c66f1713 0x128c42b4b8d821e)) (q (w 0x2e3e14a88ae90af 0x19fa5c8c4030a85 0x1cc4ad4b938b22 0x2e5601888c492b7) (w 0x2e5e05c817501f9 0x5125ccc3d90a85 0x165433f4b9b82ea 0x16543554b9d8cd2))) (q (q (w 0xc404b4b9f8cea 0x2e8e23186469743 0x106c21083530e6d 0x1a0c2808684974b) (w 0x252e025894a974f 0x25a45d4c76d0645 0x79452449698f52 0x200a5d5cb5b0f72)) (q (w 0x229c1d6831d071a 0x1ee40f28b5a871b 0x2afe2ce8abe975b 0x1aea4a2c9450cf5) (w 0x234c1d64b7996f2 0x139439b8377077e 0x2ec63d483ac975f 0x2de428085070d29))))) (q (q (q (q (w 0x195c280865896f3 0x19a407286889767 0x135a072c6850d06 0x15125dac4e508aa) (w 0xe025dbc0b10166 0xf0c4ad4bb98752 0xd1e01883469777 0x2ef632d8b8f0c39)) (q (w 0x2e623a0c0070e81 0x1141d94b998aa2 0xc2c3018608977f 0x18264bb800a8c07) (w 0x19424bbc0c514e5 0x5c0cc46258c4a 0x12741b287630416 0x229200bc4ab0a46))) (q (q (w 0x752328c72b0716 0x1fc0ab4bc19296 0x258606d89609787 0x25c04e81eb00c1) (w 0x2f1e40986cc978b 0x161441b88110a81 0x2f2e26883ac9793 0x1eba5e6c3510831)) (q (w 0xfe44614bcf867e 0x41413b80c097a3 0x13f43614bd381fe 0x1f3c33846c395e6) (w 0x7c00d841e97ab 0x21ce06a887297af 0x3543894bd9879e 0x29a42f186548e27)))) (q (q (q (w 0x58432a45e38d66 0x178c35241618c52 0x194c0af863c97b7 0x18840ad864c97bb) (w 0x58c30d415b8c6e 0x2f7e2b186c68c37 0x19fc30881c30491 0x18a40b586128493)) (q (w 0x1d4e1c7875282d7 0x2f8633d85070d05 0x1db25f1c2f90cc1 0x2b6c3a9476d871e) (w 0x2f644734be58716 0x2bcc361869491cf 0x1cfc52e8bde8d2b 0x1cfe1f2825e8d87))) (q (q (w 0x1c6a10fc21f0f9d 0x124429f4a5d815a 0xa6439f4af38b02 0x1cfe2c2853f0a82) (w 0x2212579caf30831 0x57c30d488597ae 0x2f6603487ce8c37 0x112a5efc56d0d4d)) (q (w 0x1bfc2da444b81aa 0x2d1a5f3c0d5055e 0x1a1a361cbe70d86 0x20aa3a7c74f153a) (w 0xb3c31f4a9d8672 0x16d25f4c30b17cf 0xabc3aa86ff0e8a 0xc043308a9901aa))))))) (q (q (q (q (q (q (w 0x2e365c6863e8b6b 0x1a425f5c74514f5 0x1aca361c7550d86 0x1a443618bed8a06) (w 0x57c32a45b58b6a 0x1952361c6810c7e 0x2fb434848e791ce 0x2e406980fe97db)) (q (w 0x1f263e4832297df 0x24241ca88e10602 0x239a484c8f708fa 0x35437348e78b2a) (w 0x13f458488f697e3 0x16d45f8869116e2 0x24243844b098eaa 0x238447349098b6a))) (q (q (w 0x1c2447b847d072a 0x16d62da8b091212 0x11f41ca88e108d1 0x16d435248e791ee) (w 0x179e18e85e68b6b 0x11a2484c59510e5 0x179c437876d07f2 0x18fa47bc4e511ee)) (q (w 0x1a42458c0d51162 0x1acc3528b09971a 0x15041f2871a971b 0x2314257847f1456) (w 0x16042e882af171a 0xbd25f9c5b50a96 0x211c2fe82750eea 0x17442a582af0bce)))) (q (q (q (w 0x2b1435a4bf587f2 0x5ac3404bf78d02 0x13c3038bf717f3 0xbc413b8115028a) (w 0x19840a582a50016 0xa2418085f901ba 0x242432a414b87ca 0xd544f0814b0d4a)) (q (w 0x2fd423388c50966 0x2fcc5108a2b079e 0x152c2c088370ba2 0xbec5ed414b8b6a) (w 0x844f445b58296 0x11f419b88f1083e 0x1a943a88bf08bf3 0x23dc58688e70e12))) (q (q (w 0x52c2da82f90cc2 0x225447d832291ef 0x2c34373489589ca 0x1a9406a87090ea2) (w 0xbbc44a83230bf2 0x198447b846708ca 0x16d60a585b505f2 0x12bc24888150645)) (q (w 0x250c4fa847f072a 0x1cfc14c818914b2 0x152c2e88581106e 0x52e157814b0b6a) (w 0x1db22dac29110c5 0x2e34373c5e711ce 0x1cfe0a583ff08d2 0x1d1435986e90d21))))) (q (q (q (q (w 0x205635287550edb 0x52c39f846712c6 0x23de58486b28e7f 0xada37dc6fb0d0d) (w 0xb3c1e785b710be 0x1ad445886b1021e 0x165435c86810c7e 0x1cfc21188f711ce)) (q (w 0x1ac215bc6a50296 0xa543b686e310ae 0x1ad446286e50c52 0x52c21186b90d02) (w 0xadc233873f0e9e 0xbec2f142958d4a 0x119c3734295852a 0x11dc19342b792c6))) (q (q (w 0x151c1f9853f0aea 0xe141e7855f0b6e 0x11a445886b10db2 0xffc211852711ce) (w 0x1ad427e87510d72 0x52c14a8691056e 0x157c1498716864f 0x1b9437186290d62)) (q (w 0x1ad41938467118a 0xa5435c82b70ea2 0xa56352814b0846 0xa5421788c51719) (w 0xb2c15c42b78296 0x1a9431f810f0b2a 0x211c1ca838b0573 0xa542a583ff08d2)))) (q (q (q (w 0x10bc46282b70296 0x18ca0a5c14b052a 0x56c30d861d02ce 0xa5655089fc82b7) (w 0x184a15bc3f91721 0x15b435843278daa 0x15d60df8b6e87e7 0x16de340898717ed)) (q (w 0x207a2f1c1d90591 0xffc437461b8522 0x63c35e471787f2 0x24ac41b8a528e7f) (w 0x186a3a7c3f90806 0x19ba30dc18f0946 0x1b8c2fc476d8296 0x207e37c86b88bf3))) (q (q (w 0x11a433086e70d6a 0x239c3b6871705fa 0x1b0a373c5e7102a 0x1a043b686e705fe) (w 0x1ac430d86b48dcf 0x19842fc8af70ac6 0x1ae440a889505fa 0xb942328467118a)) (q (w 0x1a0437387550eda 0x200a2fcc76d05ee 0x24c230dc4e5131e 0x222c32a46e78362) (w 0x1a9435986b50c26 0x215e17e876c902b 0x1db23a7c3ff0e9d 0x284c533485f85fe)))))) (q (q (q (q (q (w 0x2052445c189096a 0x2a6c0db8691013e 0x20560be84b114ce 0x205423f82bd0e8d) (w 0xe5c42f888b160a 0x167416f82e3071e 0x1db43a7884708d2 0x1d3e42b85f90a96)) (q (w 0x1c5c40acaed108d 0x179c2fc854b0eda 0x2bcc1fc881490af 0x174441b829b10ae) (w 0x152c3b6874f0866 0x5ac2db474f8bf2 0xc322dbc6070d02 0x181c340889f02d6))) (q (q (w 0x215e25a851c902b 0x20522dbc8510b6d 0x16dc53381b7013e 0x217c0be88570dce) (w 0xe5c0c488370866 0x167416f82e3071e 0x1c5c42384690596 0x1db417e86610bce)) (q (w 0x17e43a788e70a96 0x5122dbc76d05ee 0x3ac077800b023a 0x2f2412e89e1153a) (w 0x27e423f81f30e8e 0x160425784b3143a 0x3be2a582e51226 0x2144387860717ed)))) (q (q (q (w 0xb2417f81370276 0x96c14d8a9b0cc2 0x13b4269818905fa 0xa2441a80ef0582) (w 0x160425989ff143a 0x23142a584671226 0x119449682f705ca 0x1db42fc85b708ce)) (q (w 0x21bc38b834481df 0x15a4365413781de 0x354226413b8ac6 0x112606a844883e7) (w 0x103a206c0d50819 0x354205440f81aa 0x113606a844e8817 0xe8a1d0c0d50741))) (q (q (w 0x3541cf43a381aa 0x113e06a88a0873f 0x2a92223c0d5088d 0x35442145b781aa) (w 0x156614c855881ab 0x10322fcc3cf0815 0x2b6c29046e78c4a 0x20442a144e989d2)) (q (w 0x1d3e2a683f90b0a 0x1db62d28367073d 0x7e00f801306c9 0x1a82225c10d0895) (w 0x802235c36b08d6 0x244c30446a18b4a 0x1fcc39583bd00e6 0x1d0600d8740902b))))) (q (q (q (q (w 0x22ba1d1c3250745 0x198213ec21d04fa 0xbf433048358602 0x215e2aa88809087) (w 0x226a42fc2790549 0x1cc1d9488b89e2 0x227e0b98322912b 0x2bf225ec9e10979)) (q (w 0x12cc29148a1886a 0x69e0d384a69163 0x119446283c51741 0x239e1778318894f) (w 0x27a47bc65f020d 0x29ea496c0ff0cbe 0x13f453d49318a16 0x27e60398b2a930f))) (q (q (w 0xe9201bc361006d 0xe245dc43a580de 0x284e5808a7a93ff 0x20ca06ac4ff01a9) (w 0x1fec529c35906a6 0x1f3627f87cc9543 0x103a4bac9750769 0x94436b4aa5864a)) (q (w 0x2c06488858495e7 0x7be0f481ef013d 0xe02271c5bd09c5 0x169444645bd8716) (w 0x26401f8398911b 0x20340bf40998762 0x27f21ccc4670716 0x17fa406c45f07de)))) (q (q (q (w 0x203400485ff810e 0x1dea406c2290dda 0x119c482880d05fe 0x78c33083990f72) (w 0xc8c01a81890452 0x12d42408a8f0dda 0x2c642c287a90966 0xe6610a85d10b0e)) (q (w 0x13c42c08a8f0311 0x203651f84b30ef7 0x622183cbe7060d 0xc8c2778b099222) (w 0x1d541cc81b1101a 0x13bc28e857f12ce 0x1ea40d8880d0646 0x236a1ccc7550732))) (q (q (w 0xe6429185210966 0x1a021ccc7550f52 0xe642bfc6b50b76 0x283c1d387748733) (w 0xfe42cf81890832 0x161441b84e51222 0xe9e2bf87550aaa 0x236e3588a6f0d6d)) (q (w 0x1ac4359893d0d6d 0x23841fc8419064a 0x160425083a708fe 0x15fc3aa855510ae) (w 0xe662d285a30732 0xabc181838b041d 0x10ac48987a90a42 0x199a107c3990afe)))))))) (q (q (q (q (q (q (q (w 0x19841c583b100c6 0x148410782150602 0x244c3d484ef12ba 0x83e1cc857f0856) (w 0xe9e5088aed0b3d 0xdbc5f282090481 0x12d41d3866f041e 0x13bc290851d0afa)) (q (w 0x10ac2bf89130f52 0x1ea2107c7550732 0x7621ccc51b1032 0x78c4a581db05fa) (w 0xe6410382469033 0x6221ccc7551032 0x161413a883703ca 0x1adc2f5863e9033))) (q (q (w 0x7941d389f50cde 0x24f62aa818309e2 0x76c00280811375 0x12d41d341d783ae) (w 0x219c4ddc51f12cf 0xefc462893d03ae 0x1554352820f0d3a 0x15fc1cc87a910ae)) (q (w 0xe0c43841d78eaa 0x148c4a584ef0966 0x62249ec84b0a42 0x2bb62c28a6f84ea) (w 0xe640eb893d0afd 0x6220ebc755041e 0x20dc57643998536 0x1c745c6c59f127b)))) (q (q (q (w 0xc8c44d88869723 0x2e425dcca3f0f52 0x83c3aa8bb90aaa 0x75e0eb857f09ca) (w 0x236a5c8c51b0b01 0x2bcc35b4bc98512 0x2f6e33083010caa 0x293c41682891792)) (q (w 0x19bc23f820f0d3a 0x2e4442b85551376 0xefc1dd83230aaa 0xc8c2aa88670eaa) (w 0x26ee3aa83bf0776 0x21a62d088690c6d 0x5644348817060d 0xd410980ff0cc2))) (q (q (w 0xa943378007033a 0x146c125871b015a 0xea41448275074e 0x247c2c085430596) (w 0x23141fc8405149e 0x1394240898f09b6 0x155442b89bb0f72 0xefc1dd86a50646)) (q (w 0x25920cec1d70eaa 0x12cc45b4307896a 0x1484425852309de 0x283c53743a795aa) (w 0xe9c28b8a568753 0x21a43bd851c90d3 0x674183820f0752 0x12cc4a3477b8eaa))))) (q (q (q (q (w 0x145c2c348b7947e 0x22d43dc88089377 0x28fc44d88710902 0xe9c3bd85d11376) (w 0x75c3aa820f033a 0x22dc39b419d8afe 0x183a3bdc57f03af 0x1dec0ce401f803e)) (q (w 0x21dc358419d8eaa 0x168424186b7122a 0x1acc1b384e10b4a 0x14743aa83531066) (w 0x6741af857f06b2 0x150c18388108ef7 0x11442cb877b14ce 0x15fc1ac835f0a3a))) (q (q (w 0x240c0ce8755086e 0xc7c1a9857f1762 0x13bc3fd477b833a 0x1dec3aa88711136) (w 0x67432f820f033a 0x1dec0ce89570afe 0x6741e1857e833b 0x15fc0eb8754841f)) (q (w 0x2a3c28b85808ef7 0x1dec1d382370312 0x15fc0ce8afb041e 0x7543dc48118eaa) (w 0x22d41c584810706 0x244450888710ba2 0x2a3c4408811147e 0xe9c11b82310312)))) (q (q (q (w 0x15fc57d820f0ef6 0x2c023bdc755033a 0x148411b8189151e 0x6742bf8afb041e) (w 0xb2418148118eaa 0x1cc03d88ad025e 0x9b404c841b00fa 0x2bf442483f90a2e)) (q (w 0x229c19185810b0a 0x13942ce85970312 0x231440884f109de 0x83c3bd880d03ae) (w 0x1d540ce857f15f6 0x19bc12c82c88ef7 0x1e4456800b0e1a 0x1bc444a845500c6))) (q (q (w 0x1acc1a989031762 0x13bc272859d0646 0xffc2798189042a 0x8c4330875515f6) (w 0x674107877b158e 0x1ec18144558afe 0x28fc50889570762 0x13cc118818908aa)) (q (w 0x2bec3bd83ff158e 0x83c0ce87550afe 0x1222107c691033b 0x115623c85a50b46) (w 0x16841ea82550a6d 0x70427142558b46 0x168412a884f038a 0x143422a832b0b4a)))))) (q (q (q (q (q (w 0x132423c820f0afe 0xe14277851d0942 0x11e42f7869d1226 0x15fc21185a50b42) (w 0x706107836b0eaa 0x152c474814b0e95 0x67435281c10d6e 0xd7c2c1414b8eaa)) (q (w 0x14fc39b80b50e36 0x2f6a0e0c54b0e8e 0xa24489869d11b6 0x70428e858309de) (w 0x11fc35886b30296 0x165c3aa857f055e 0x52c39b835f0c76 0x15fc3aa86b308fe))) (q (q (w 0xae42cf414b8d62 0x15f4233838b0e6e 0x23f44b184e50e3e 0x52e2bf87550296) (w 0x1d5428e857d12cd 0xbfc37341c18afe 0x1a74194869d0b46 0x70427784351226)) (q (w 0x108c358814b0cde 0x52e107857f0eaa 0x114c16487eb0cdd 0x1400381d9136a) (w 0x62c10586610332 0x150c1918353093a 0xea40c4826d07fe 0x120c2a58a670362)))) (q (q (q (w 0x13bc3598913122e 0x226c445871f042a 0x16940a584a91096 0x52e2bf8755033a) (w 0x11e42d285a11569 0x168c2d087848383 0x83c0348612838b 0x52e32f814a84ab)) (q (w 0xe7a15cc2cf0559 0x2942195c5a50652 0xd4424e83011236 0x30407f438586b6) (w 0x18a41478a728183 0x230c20d80c30cde 0xf3c17f814b0d3a 0x1f74341439f87a2))) (q (q (w 0x168c3428483121a 0xc9433085270b4a 0xa921eac14b0832 0x21bc4408b190aae) (w 0x1d541ea88fb123e 0xc041cf867d1186 0xf3c2bf814b033a 0x28ac2c0439f87a2)) (q (w 0xe0222ac88107ab 0x2f9426d83818012 0x139438e82ff0e36 0x150c23f826d0312) (w 0x152c29f84b50952 0x67435b85d10e9a 0xe7c3aa84c98296 0xe7e2bf83cf0886))))) (q (q (q (q (w 0x52c54789110b11 0x12cc0a5891c8887 0x11e40e244e38afe 0x120c359890d0d62) (w 0x1ee20e2c6b70296 0x167c2a381c5119e 0x62411481e903c6 0x19bc46a825109c6)) (q (w 0x1d3435b85a30b42 0x1cdc25984430296 0x15fc1cf87550d4a 0x1cdc259894705fe) (w 0x52c1cf87550d4a 0x151c59d41c58afe 0x78c2cf866f0f72 0x138c0c481e905fe))) (q (q (w 0x1684272896f0886 0x12cc3a686b70b46 0x1d540a5857f0e6e 0x85412a8b6e873f) (w 0x70c31d88d5078e 0x15fc3aa87370cde 0xbfc41a839f0d66 0x52c39b84b3128e)) (q (w 0x160212ac7550afe 0x234c4c7439f8296 0x231c2cd84e38a3a 0x1d341fc83e90b02) (w 0x9542bf87550296 0xd161a283e889e7 0xd142e883a913e9 0x12a41fc8323071e)))) (q (q (q (w 0x67427984b3096a 0x9543aa857f0296 0x15fc25987ee868b 0x70435b43a98eaa) (w 0x7063aa814b0e9a 0x125c191833707d1 0x120c0e086b110ae 0x139435983a90e9a)) (q (w 0x52c1a284e109de 0x95435287550afe 0x120c180890c8383 0xd121f4c4e5068b) (w 0x9540e084c90a4e 0xd162bf814b0eaa 0x263c2de80050709 0x78c0f4834509b6))) (q (q (w 0x226c50681b10312 0x12a42ab858707d2 0x149c0a5819d1102 0x9543aa81c10992) (w 0xe2c45d43458afe 0xfa60ce838589ae 0x16841f487130d65 0xd1424086a5038a)) (q (w 0x1d540e084c90a4e 0x1aca0e2c57f04aa 0x71427084e51182 0x70426483450d62) (w 0x16843aa82550d4a 0x2e320e0c57f0b4a 0x15543b684e50392 0x1acc1b5832a838b))))))) (q (q (q (q (q (q (w 0x215c3588329038a 0x1d540a583b7078a 0x1ada0e2c57f0d4a 0xc8c1fc853f1166) (w 0x12cc2cb86b308fe 0x148456a86b10942 0x71442585230ea6 0x184c2bf82310eaa)) (q (w 0x195403780670cc2 0x13bc1d441c58382 0x212c29185211456 0x1d542bf814b033a) (w 0xf1442b87168393 0x184c11881c9078e 0x1a7403780670cc2 0x15fc0a5819d0caa))) (q (q (w 0x7160e287550382 0x116c39b83c51161 0x19c33086130462 0x15fc0e2865500de) (w 0xc8a033c7550382 0x15fc22f845b1316 0x6220e2c7550296 0x146411682290886)) (q (w 0x22320e4c7550afe 0x1c5434e42558652 0xa1406180cf0657 0x70432a85a3031e) (w 0xd163aa8a510512 0x11e412a87830d39 0x25bc50686b30d62 0x70432a85a30b42)))) (q (q (q (w 0x151c1a8874d0d6e 0xedc1e386130b02 0x52c3aa857f0966 0x1ac440d8a9284ab) (w 0x19840e08655068a 0x165c12a82150392 0xc8c25981c50b02 0x15fc0a5845f08b6)) (q (w 0x247c24141c58eaa 0x72625a874d10f6 0x4dc2c3870512c9 0x4de0e484b50e9a) (w 0xedc1d0846b0d49 0x161c2cb81b10a4a 0x19c2d2891f106e 0x71409b81c9096a))) (q (q (w 0x6740a5857f0eaa 0xf44463869c80cf 0x6761cf8754826f 0x167c1b387751279) (w 0x11b435984e503e6 0x67425988c50ebe 0x1d542bf814b0b42 0x71435281c10caa)) (q (w 0x2f9423686b2833b 0x15fc46283230ebe 0x71435281c10caa 0x6742ab81890aaa) (w 0x111a0e0c0670eaa 0x234c56d8367026e 0x714352814b13da 0x155c0c485970aaa))))) (q (q (q (q (w 0x6742a586b700ce 0x15fc3aa81c10966 0x1a7427188c680cf 0x15540a5844707a2) (w 0x12cc35b859b0b2e 0x6742a5857f0382 0x19c359836b0eaa 0x1132033c1c50d4a)) (q (w 0x19c10741378222 0x1ea4445818880cf 0x215c0e485570d22 0x12d4535414b9102) (w 0x19c53d419d9312 0x71644489888383 0x15542c28bd10549 0xec445a83710646))) (q (q (w 0x1c3c18741f380fe 0x284a107c0670512 0x16142aa832308be 0x8540338a71041e) (w 0x8a43308a5f046e 0x78c4fa84810f72 0x71450781f30a42 0x262425984b5033a)) (q (w 0xc9413d420f8016 0x1a2423c85650912 0x7cc10786850d06 0x1284005866114be) (w 0x8dc4c484b50966 0x27d424087b90452 0x14840e281e3141e 0x199c5ea41f3833a)))) (q (q (q (w 0x29c452f8a7a841f 0x1ee411486610cee 0x78c50789f50902 0x19c0ce8521038a) (w 0xbfc2ff832284ab 0x2412a859f0aaa 0x8dc4c484b303e6 0x71450785210452)) (q (w 0x75c40441f3833a 0x12043dc800510da 0x14840f18a0f13ea 0x6760ce81c503e6) (w 0xbfc546812f0bc5 0xfe417e83a71016 0x13bc2728517108e 0x12cc50881d7118a))) (q (q (w 0x9d413681871312 0x4be0ce85570b0a 0x2dcc5ba87c3174d 0x716033815b14f6) (w 0x3940b586d50c05 0xc040aa86610132 0xfe41d3880b038a 0xa2403381d7118a)) (q (w 0x13842ab858514e2 0x12cc27783230a2e 0x291c09784e50cee 0x24444c4819d15fa) (w 0x9d439b88690dda 0x12cc0ce85570b0a 0x231442340999312 0x9d439b80990e9e)))))) (q (q (q (q (q (w 0x6742ab8afd0b0a 0x52c4c484b3096a 0x39618586808133 0x2641e1870f00ce) (w 0x5cc3d4412f8596 0x4be04c812f0512 0x19c3408be90cdd 0xefc278898e82e7)) (q (w 0x14544fa419d8312 0xefc46241c58e9a 0x264097819c83af 0x4bc50a87a8825f) (w 0x9d42c2412f8132 0x2c9c337419d8aae 0x2a2428082cf0d66 0x18a4352858d14f6))) (q (q (w 0x1a0435886b70c7e 0x1cdc2c2829b14e2 0x19540ce81c503ae 0xefc033812f0aae) (w 0x2fc2097c0990296 0x28142c4414b8ada 0x16742cd8aed096a 0x71628086b2833b)) (q (w 0x43c58a88f30ba1 0x19bc39b81690d4a 0x19c34086130c7e 0xb2c0ce82f305c6) (w 0x263a0cec3c3077e 0x219c4c741d789ca 0x2641df819d159a 0x22720cec6910133)))) (q (q (q (w 0xd4424b41f382c6 0x2cc433d425590fa 0xd161e1852084eb 0x1de03b80290139) (w 0xb5a1b2c02306c9 0x30216bc1e10342 0x1602060c31f06b2 0xa6459c439f8922)) (q (w 0x160442f85868743 0xea600e819e874f 0x1cda1f4c4350ba1 0x13e453d44438da2) (w 0x11ae0c38ae2888f 0x16220d2c1a50949 0xffc21d446d886a 0x1f8c32f81c88913))) (q (q (w 0x12b438f818509ca 0x2102252c4830902 0x8341d944c98522 0x29ea24dc49b041b) (w 0x5fc06044e38a0a 0x2cc1f540c186ba 0x2b1a279c3f908a6 0x21e428f450d8cbe)) (q (w 0x1d342a181b107ee 0x12d62a584b514ce 0x6fc28ac5090ded 0x15961c583ac8a33) (w 0x116441e83e71171 0x100c379457f8f82 0x48c05880870a86 0xed42bf84530016))))) (q (q (q (q (w 0xb142a14589875a 0x241c191812d0806 0x1624041801d107a 0xe3c1da857f08a6) (w 0x181c1014453875a 0x1854430457f85ee 0x62c2bf8203040a 0x19841df883d163e)) (q (w 0x1044f489a70f82 0x114c002804300e6 0x114e1da8063075a 0x15fe1f183e104c5) (w 0x19a2c4c3050381 0x57c3e145e385f6 0x17fe5ee867e8bdf 0x180e33c82910cd1))) (q (q (w 0x195230ac3e114e1 0x18c3e7463b8dae 0x60c27887648ccf 0x19f62b48a7a8cef) (w 0x76a344c9630339 0x84c4a581e709aa 0x79e032821e83b7 0x76a10fc4e71771)) (q (w 0xd141d883b3004a 0xf0c118807d14fa 0x76e067840e804b 0x1e6a1d8c7cb09ad) (w 0xddc56b46e7818a 0x1c360ba8a088def 0x1c4e56a81b50e3d 0xfb405780a90205)))) (q (q (q (w 0xcc21a82a30e46 0xce25c831f063a 0x2a721f6c3770da1 0x25bc0eb46d1863a) (w 0x1a923a7cad50e2f 0x1d5635b858d8b1a 0x1f423afc9ed0d55 0xd843fd4765851e)) (q (w 0x4023b6c0fd0202 0x27fa049c1030126 0x85455d477b808a 0x1e1608c81448f07) (w 0x28442ab84eb08d9 0x168436a446d8536 0x1284251875e8f87 0x1f2e4f281888ebf))) (q (q (w 0x1a023e8c17b013d 0x58e314865502c6 0x1a023eec5670d6d 0x29ea3f5c6b501aa) (w 0x169c35447ef8eaa 0x1d5429a83d10d5a 0x1ab63d686968b4f 0x1ad23d6c06f0cad)) (q (w 0x13fc35a43b98772 0x184c3678a649013 0x1654352480d89fe 0x69e1a681a69023) (w 0x2c64200876b0875 0xe241d9434d955a 0x1b3c59a4401876a 0x152c4ce443b8d6a)))))))))) (q (q (q (q (q (w 0x206e03e83b28d9f 0x1aca424cb8f0d35 0x213e35b858b8b16 0x26242fc31f0e6d) (w 0xc2a04cc39b1226 0x17fe2d0867f0bfe 0x26e436688ed08fd 0x150c21187e690cf)) (q (w 0x15441ee854290d3 0x21be23186c290db 0x190a43bcacf0e6d 0xc622c9c6350b26) (w 0x1b0a43cc239053a 0x2e2c23182ff05ee 0x21f658386a490f7 0x16640ce487b90f6))) (q (q (w 0x21e60bd8878833b 0x1f0a1d2c50b0749 0x15bc0ed416582ca 0x8962dd822483b7) (w 0x1a222ddc56d1045 0x5d425346898b32 0x16e62dc8a7a894f 0xc3618280670619)) (q (w 0x168420585c10af1 0x29407345c18b52 0x1f0e19481da814b 0x1e9e2d485a10f4d) (w 0xc2c411cb930d09 0x1aee2c886ba9113 0x2e2a446c8af1069 0xbdc5c5489d85fe)))) (q (q (q (w 0xe5427b82c8915b 0x12a458289f509e6 0x152c3a6883708fe 0x2e2c203884f0e8e) (w 0x22ce21186b91163 0xf3c44e84730cb9 0xe544fa48b59166 0x12bc5828323116f)) (q (w 0x254424e48b98962 0x13dc1a981d9096a 0xb2419182fd0e3a 0x101c4fa84f3072a) (w 0x22c41fb88b90a96 0x213c5c5874708fe 0xa8c312883883b3 0x22e453381d9160a))) (q (q (w 0x1d1c458847f07ee 0x213c1e788b3116a 0x7665c5889d080e 0x1ae2151c59b0a85) (w 0x13de42783f78e4a 0x76642781d907ed 0xc2c1a782670349 0x85c10e85770af2)) (q (w 0x6921fbc30f0dae 0x15c439e4839842e 0x19541fb86809163 0x121417e86611162) (w 0x150c2a3854508fe 0x21ec42785a90b42 0x7645c588ad113a 0x6942fb8ade9163))))) (q (w 0x63410b821d0b96 0x1b5c142830f04d2 0x16a42d083f7019e 0x195434084850692) (w 0xc6c5271086 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,224851335921670),(7,10847144907794660253719),(11,8892371093803142553798),(15,72846340893923491622494343),(18,1085481322133446801),(22,65289410570967669760229511),(25,9187568535829147361433),(27,977373488317800582),(30,6494024117452704669832),(46,62871706577759590912499848),(51,1572993),(59,62870636662092568835793031),(69,927837191354318991),(70,117658348617879),(73,65288783350142316842197135),(76,9187564034428946186432),(77,34564106502593652944883161886815764614),(82,963857191810539654),(83,12080865429),(96,34730158629634643742709629678253129872),(99,4243161012903637934105),(106,549504033309073455),(112,9187568539678377894089),(114,864761501226303520),(116,1094495120403939478),(119,133605294268622),(147,986406526565662867),(148,986406529451647123),(150,837756402579759239),(151,75264524574545525981036622),(155,4501415426636164587551),(156,1121528813870399654),(157,16644980855),(160,12684796050),(164,1040450824827379878),(165,576521232355909691),(166,36876480744838482845556778),(167,1794076),(173,864778000343957537),(174,86871888756769),(176,86871620321313),(177,105563720712225),(178,4538191806897808728081),(181,83572547919905),(182,1049465171377447046),(185,864793393505959968),(192,222104838832168),(198,330792846182770231764413349211989663481888),(201,1121523315976298665),(203,1040455772629491847),(205,126456253759655),(206,136905372663886),(211,36271648864106050285371436),(224,105561304514670),(226,15704383591),(228,1121528813870317737),(235,1085496716839944380),(236,1053940177594941527),(237,47834259308575),(243,508963385896067089),(246,8855504605810728960144),(247,7674696810111240904840),(248,1121528813870096557),(249,576496489652805657),(255,4390820516841187041322),(260,71335294263840300300902575),(262,936862535235543207),(263,8634112156668168364046),(268,1747432393037717551),(271,75264524660117768534352077),(274,508942495779127313),(289,4868293345967603203088656224075916),(291,1080969475564880016),(292,539799890880911529928208900143),(298,8560329705974331482318),(314,1117005970171084857),(317,62871780463815627174445190),(318,35969712453515984150724639),(330,7969961829223145652376),(337,133604757184690),(340,136352328261784),(341,136351858401432),(342,63225945612314),(347,16309199026),(348,517949695235170330),(352,136905507037410),(353,129207784546474),(363,2250764014361543761948),(373,106115557032093),(387,1121528812326559913),(388,4722875425365692973103),(390,35738154827808),(397,289703964160411537646645993478),(403,5313238789718540673056),(405,114912455213142),(406,508942495175147545),(418,1085497266461343889),(419,69521130730605173451858054),(422,75264524642103368145567896),(434,70125667467947568205463687),(438,1035947225669755014),(442,127008760782983),(448,981897982156300435),(450,8892393622247847968974),(454,614091105900292572028834799814),(460,1121498023584923801),(463,9187577554025263595719),(464,1121529913448865973),(465,896276804355612686),(466,355825057190502431),(467,9187523502581048737944),(468,126455515504783),(469,1302586),(472,581900130225998084411711160368),(476,131955220938833),(482,132505379938449),(485,114912791167120),(486,1080977723579564174),(490,75264635318065312367788238),(495,8670987639222433071242),(500,1121529911569744025),(502,1058466322848489614),(505,1884279),(507,174244678830568306296655213743038989074463),(509,1040450824424702118),(510,1035892789239734294),(512,113813212414094),(516,4353895520541424107599),(517,531473140380483606),(518,531473140380385302),(519,531472590289027094),(532,136349643120727),(538,136903761952921),(540,136354006221005),(541,8855220860883738869774),(542,136354006220952),(543,62871485144761566481203340),(544,9150553451042148909206),(545,120410416431246),(547,576527830432489579),(548,50033282596890),(549,549489187821445149),(550,549489187821797402),(551,70376932360279),(553,73450766923752907581472942),(554,75264635367604908268863694),(565,1121528264315601077),(566,9187537022175688433817),(567,4353895520541424082966),(568,463918595744325646),(569,48384350765087),(570,4722915986900672438303),(580,119311374549144),(582,468430991934480431),(586,981899631557959818),(589,70126220951338424833982641),(591,8523413693231168536710),(594,1090003616210059433),(595,8892037792791872520332),(602,1121529914052722857),(606,8855486620552029077654),(612,66524816048160),(622,927828394320977935),(625,576527830432440367),(628,1085496716772851885),(633,14363025563),(635,1053957773471998072),(646,16175014064),(650,56628070441002),(652,94015156781103),(664,508942495175229454),(684,1121515068766822581),(685,136355885498548),(690,114363102503110),(698,770158970211262478),(703,986406530055569587),(708,67078129041473),(709,15704481907),(710,14630740083),(713,1053944577856069660),(716,16712081601),(723,4908922545912900923643358683521074),(726,133055269986450),(728,1040455773166624934),(729,117657945956491),(730,8892393607397393309728),(731,50032745603098),(732,549505682912428097),(733,56628204658710),(734,119860593516682),(735,8486466158039661658246),(736,20439334824658866588895419905951989782),(737,222652312666118),(738,213308745809960),(739,224853617901608),(740,216057524879400),(741,220455571390504),(742,162181455118376),(743,164380478373928),(744,136905506881720),(745,3318087),(747,517963990832963606),(749,3186995),(751,463924643528040495),(752,66524815966246),(753,1302657),(754,508942495175229478),(755,14631379100),(756,1090000867430719627),(757,517963990765625373),(759,4722659249284775665693),(760,932341339932188806),(761,302093036992754342868520484886),(762,1824024375511933004),(764,950324398467506198),(766,14161633480),(767,539799891397641058516497563704),(769,1116998273186873401),(770,8855148803289835233310),(771,1080969473349263407),(772,8523368657784717525126),(773,131956832059503),(774,4169459592354651750414),(775,1085481323139809415),(778,1035948325248589943),(781,9150670557278186832060),(783,1053944577587634200),(786,117658348617751),(787,981886983549706264),(797,86867257524274),(804,12952387614),(808,8634116677871190278351),(815,1777873),(817,131956831797359),(818,131957100232815),(819,78621993992239),(827,1117025214175510701),(830,70376932401262),(836,1121528814138654798),(838,1117010369157455950),(842,131957100494959),(844,1117025762320244814),(847,15436791927),(848,580990743364321294),(854,8855365002462174257199),(861,1053968764897116251),(863,136355684073591),(865,105563720744993),(866,133057081778349),(870,1094495120471548102),(871,9187573055373908082865),(872,118210990121095),(873,4058499894839557218321),(874,4722659247634904252433),(875,47832514314271),(876,136354877808745),(877,4722659249284238778385),(878,6420237140058287759494),(879,102260688543771),(880,1117012018828288152),(881,1094503917571219657),(882,119311441690777),(883,531460492708012057),(884,576525630670856271),(885,74962367014719950362837190),(886,972895730972352647),(887,119311240405195),(888,977397681265098894),(889,116562259992721),(890,954876934080757899),(891,1058470171944542347),(892,544997681681260576),(893,8855301932278463569979),(894,1040450275608043655),(895,128657491705979),(896,136354878636151),(897,131957100691567),(898,1089990971021205705),(899,16644751479),(900,16644882551),(901,62871706577752443885592712),(902,65289410557456870878118033),(903,105563720646689),(904,1094477525801844870),(905,132506923434153),(906,118211527385238),(907,1085496716839846064),(908,8855274911783164182555),(909,102266997989522),(910,16375980203),(911,132506923630800),(912,1040449725315334286),(913,1121523864993988761),(914,136905506832562),(915,132506923581642),(916,102814874558598),(917,1040449725382910154),(918,1085496717980688557),(919,62871226962395530910769183),(920,531487981908049942),(921,136353267245134),(922,117660630048832),(923,1794248),(924,1121530462063755417),(925,16643530809),(926,16644571193),(927,1080990361922691111),(928,1089990971020664967),(929,1085495067773894856),(930,2031735),(931,136905506963634),(932,1094504467595583658),(933,9003105606939157643476),(934,136905507012824),(935,132506923270320),(936,16644964481),(937,16174915760),(938,16242131067),(939,1080992564033478686),(940,8929260079443331440723),(941,8486340029205837258813),(942,927847083804196911),(943,71032435475475663296454746),(944,118211795427475),(945,132505111175335),(946,531460493513318425),(947,98414411391014),(948,8486340030308973068315),(949,132505715417264),(950,7527100332376132337812),(951,15704383535),(952,15704899695),(953,8892371093803075444872),(954,129206173802669),(955,66526292262937),(956,1040445877024596103),(957,119860794843279),(958,136352328261805),(959,7084382987553988771984),(960,1035947767102824487),(961,1085496718316085297),(962,56826413324833400558870668),(963,968387732895285383),(964,65289669010057027776749704),(965,4058765613814977445902),(966,15435423783),(967,2231216100804283317140165992005638),(968,531455544905687065),(969,1117021363334103097),(970,936862532081139847),(971,549502380484812842),(972,120407194820742),(973,531460492707962902),(974,98414209990678),(975,91817140224022),(976,797207507151290400),(977,136349642924089),(978,128655343083563),(979,554009282405400601),(980,132505379938511),(981,495452587014045710),(982,8486213898727913283599),(983,1058466322848465038),(984,8892393606303452627088),(985,129207784038539),(986,7600923336362504347663),(987,66524815949856),(988,132506923581610),(989,9039926980311222476850),(990,71333559882538869542633522),(991,98416425255046),(992,986403230916870298),(993,463918595878543391),(994,63225878478886),(995,864777997994369054),(996,69823804979456633365446790),(997,1058470169796837544),(998,508932599234945041),(999,56628070440974),(1000,62871263855890825760309384),(1001,545000429453565977),(1002,531487981908197398),(1003,83021047201830),(1004,9150670557827942441133),(1005,986402131404865678),(1006,16241320023),(1007,16242073755),(1008,1085497268072218825),(1009,1117025764334076084),(1010,132506722107441),(1011,9039481123398356762680),(1012,1058466323049865370),(1013,1080969471873433647),(1014,136352327991353),(1015,1089990965181988974),(1016,1094495120404332698),(1017,1040449725315760270),(1018,114363102093451),(1019,968390482010407111),(1020,118211594215559),(1021,14564294856),(1022,1085485721589465289),(1023,118211594494102),(1024,8486470663288824971398),(1025,9150670557827942711496),(1026,7084401006900703273116),(1027,132505178595344),(1028,16107036719),(1029,118211594518678),(1030,6420115518122826711071),(1031,517972787999858735),(1032,14630740027),(1033,1040449725651321031),(1034,75264155635160452833616006),(1035,941366125936386095),(1036,1121530462130905259),(1037,936862535235526801),(1038,58337054090517623562469515),(1039,1116954834357313568),(1040,4169459582458443063313),(1041,1053962172458033216),(1042,8523413693780991524998),(1043,119310837670039),(1044,1058470171944542378),(1045,968386083359498375),(1046,16309305557),(1047,133605831172309),(1048,553978492321464352),(1049,1058466322915647686),(1050,1302574),(1051,136905573990569),(1052,277330306866150151540777033775),(1053,120410617782426),(1054,127007620407462),(1055,1099011915513651410),(1056,544971293066723360),(1057,1531950),(1058,1085497268139204777),(1059,1098998170074448028),(1060,614080523334574246919038828569),(1061,1121528813870252208),(1062,136905506963666),(1063,16242262139),(1064,70427603630808318149271692),(1065,1040449725517127830),(1066,574474001369277081037401473168),(1067,1121528813870317781),(1068,129207784661197),(1069,129207784562893),(1070,936862535235395729),(1071,1794261),(1072,8855274904080005603375),(1073,72846488431799445993488416),(1074,55616491349509745386070151),(1075,8966171582546667298994),(1076,601704451066843129302251126840),(1077,118761685926023),(1078,133605361361074),(1079,120409409437729),(1080,8486466158589753508040),(1081,549489187821674527),(1082,75264487744112722557165768),(1083,1085497268072308902),(1084,869298093518168209),(1085,15704481825),(1086,15705260155),(1087,9039999101135031689382),(1088,1121530463808970968),(1089,4501415413990170116127),(1090,534855084408654759800486330503),(1091,8671005660219488985293),(1092,579421831926853218623574966304),(1093,1121528813870252205),(1094,716134467521413152),(1095,544983388030124063),(1096,1058466323049701515),(1097,35667370430758769427931215),(1098,936862535235281035),(1099,132506990280809),(1100,1040450275608510671),(1101,1121528814205984976),(1102,15704776827),(1103,1121515068162900152),(1104,136902889349273),(1105,133605831123122),(1106,70730683825120790760251596),(1107,8634058125577939419334),(1108,8966158070098450620623),(1109,119861331779735),(1110,15705055355),(1111,508942495779250208),(1112,1053957773471998039),(1115,136905506791612),(1116,9187573051525416255675),(1118,8596714223584733315110),(1119,118211594018951),(1121,972895731106177177),(1122,1638557),(1123,8929206035155875692742),(1124,8929264583050610270409),(1125,1085494518957547718),(1126,1085494518957662409),(1127,8375371313497647243314),(1128,1040450275608436886),(1129,132506990485703),(1130,132506990485680),(1131,5903674262249538740366),(1132,1085495067505336465),(1134,1094504467595583690),(1135,133605830860978),(1136,133605831139541),(1137,1085496717980950733),(1138,869298643475431581),(1139,869295894964732061),(1140,133605831155925),(1141,851282595832750218),(1143,8966104026352293486731),(1144,127008761258150),(1146,8634098664021563957402),(1147,7711567773113227837576),(1148,1040450275608019079),(1149,1085496717242679497),(1150,132506923507913),(1151,4538430531217727619094),(1152,133605830910133),(1153,1085487371528036553),(1154,534854176828936409132123234440),(1155,14698479773),(1156,50033282474015),(1157,1044962122310992040),(1159,1085496717980852429),(1160,15839207605),(1161,136903762043084),(1162,1121523315976560841),(1164,1121523865061171353),(1168,7084346957107501006992),(1169,8892393620597372199057),(1170,136903896277207),(1171,14228791496),(1172,136904835915995),(1173,1121529911972421813),(1174,435803256506617749804300730504),(1175,134156593365165),(1176,576527830432210991),(1177,1044962122311327951),(1178,8486479672687237652682),(1179,136903896277145),(1180,1058470171474780360),(1181,1094503917571063974),(1183,8892389103803269775531),(1184,75264487744112721952964777),(1185,134156190752941),(1186,8486466157489234174016),(1188,1058466322848104590),(1189,114363102224523),(1190,134706416214162),(1191,95668787273871),(1193,64383048328715367900954771),(1194,35365286590329650881658929),(1195,14564286664),(1196,8855486620551492485288),(1197,1058460275534078091),(1198,9187564043225576104141),(1199,1058460275534569670),(1200,1094493471136538771),(1201,132506923507916),(1204,614091105900292572029304602831),(1205,103916332540050),(1206,1085497268072095913),(1207,132506923376816),(1208,9187564043226314367183),(1209,1040445326933483655),(1210,8634058125027579117706),(1211,517946396498976793),(1212,1044962120431968425),(1213,1040449725315375251),(1214,9150666051479267909830),(1215,1121523315305160857),(1216,130306356682952),(1217,972895731106570441),(1218,8966104026902922125513),(1219,576527830432489551),(1222,136903694680245),(1223,129756399468732),(1224,136905036890293),(1225,136905574121681),(1226,133606502006965),(1227,83021047201842),(1228,1121523315305357481),(1229,132505849700559),(1230,1099010266178748593),(1231,8375353294700285845542),(1232,74960484942358593976303720),(1233,116008611299462),(1234,116009685147786),(1235,1094503917571096746),(1236,968387729405624455),(1237,4058639506978097152031),(1238,508942496047685664),(1239,132504909906065),(1240,1094503917571219669),(1241,932356186829086859),(1242,981904030141407378),(1243,1044962122311000233),(1246,1094503917638443174),(1247,1121529913046163637),(1248,1085497266528559277),(1249,517967839324987451),(1250,1040451924674601159),(1251,9150666051479267508390),(1252,1040450825364299978),(1253,1017933926738837618),(1254,8707921672960638042284),(1255,968388282986668167),(1256,752161614132011022),(1257,1044962121573064870),(1258,83022926962826),(1259,119861130453138),(1260,113811198722191),(1261,1085481323207401670),(1262,972895730300936330),(1263,8966135553749580988562),(1264,128107534688406),(1265,1117025214175502509),(1266,129207784399021),(1267,118208171532426),(1268,1040455772025503878),(1269,129207784300717),(1270,132506923630768),(1271,73450730012249808406995078),(1272,968387732693991562),(1273,136902151184556),(1274,136905507045564),(1275,435806883542358030672054009992),(1276,62871780292669494613074056),(1277,8375371309099063795754),(1278,7969961829221736317074),(1280,1085496716369961130),(1281,1085496717980590253),(1283,1085494518957547689),(1285,869298093518282912),(1286,1121528814205984944),(1287,132505111339181),(1288,136905036882101),(1291,134156593750204),(1292,36876591447815424607707186),(1293,9187577554022981533865),(1294,136905506619549),(1295,9187460452737296728210),(1296,136905507037415),(1297,1117024664621359272),(1298,129206509478058),(1299,1121524415823773900),(1300,136353804386393),(1302,132504104632497),(1303,1121502422503882920),(1304,119310971953294),(1305,129206643695786),(1306,4501298320399858393117),(1307,65288783476248604570755208),(1308,75263159357832243644145800),(1309,614088687900872197106937569428),(1310,119311374590104),(1311,1121528814205788361),(1312,1089990970953105430),(1313,36876296268389995665547306),(1314,711653963477475462),(1316,1117025764669620397),(1317,1099011914909573335),(1318,1094495120471548039),(1320,136903225057464),(1321,1058466323519627465),(1322,1035941169227751463),(1323,1121526065225236665),(1324,12953559208),(1325,1085480223561449648),(1326,102266997989527),(1327,128658296397871),(1328,981870484633411611),(1329,9187564043226314031272),(1330,4058499894839288782865),(1331,136905507012792),(1332,119860592730187),(1334,128655343706227),(1337,63225878478870),(1338,711654509138894875),(1339,569508638951706712825812877359),(1340,1117019159478525991),(1341,70376932425838),(1343,1094502817254269129),(1344,1094495120404390089),(1345,47832514215967),(1346,531472588141281311),(1347,4464643547224428896281),(1349,968358042658816138),(1352,113252852031503),(1353,355810761995763743),(1354,1085496718383546575),(1355,8892389092256384262289),(1356,128656685785135),(1357,8855301948225745174700),(1359,1121498024121827481),(1360,1058466323519627468),(1361,15906226287),(1362,896281202871910422),(1363,8523413693231168536719),(1364,8560329705971848167591),(1365,1058466322915647623),(1367,1085496716705767594),(1368,1062978719374221482),(1369,1085496717511073962),(1371,1121529912375124149),(1372,213857092165642),(1373,1085496718316142761),(1374,132502963724445),(1375,132505849536688),(1376,4538430500427643944982),(1377,136903761567897),(1378,508942495779258400),(1380,1085495067438227601),(1381,132506923524272),(1382,1121531013564604623),(1383,1085497268072161446),(1384,1085497268071874717),(1385,116010960453811),(1386,132506923434160),(1388,8670987648569691291822),(1389,129206173704365),(1390,1085497268072161425),(1391,921066079319194145931422793780),(1392,1085494517279621265),(1394,1085497268071800977),(1395,680106771759169623),(1396,1085494517682217105),(1397,98412129615903),(1399,13825335343),(1400,1080983764786307162),(1401,517961789863297055),(1402,1049431081818857606),(1403,126457662529583),(1404,1121530461996646552),(1406,136903694655641),(1407,9187573047676253159636),(1409,517963990832963615),(1410,12685107368),(1412,129754788626600),(1413,3800421136337515962385),(1414,131955220668463),(1415,1085481872895901865),(1416,8892285521011907362985),(1417,1085496718316085393),(1419,1085497268139008167),(1420,1121528813870317752),(1421,4353931531743706603542),(1422,134702188298408),(1423,1094506666081501295),(1424,8707655931444491026493),(1425,1085494517749383337),(1426,1121529913650028701),(1428,1085481323140030609),(1429,62870046285209169762017416),(1430,4722659247634904244241),(1431,1121529912375025817),(1433,1121530463137374361),(1435,1099011914909302969),(1437,8375371313497647243323),(1438,3948013091778883608607),(1439,864793391291850816),(1440,98967926169768),(1441,869296444989079705),(1442,106115288629401),(1443,136354072551514),(1444,1099010266178789557),(1445,1117021365079072888),(1446,8486484144393913065499),(1447,7600896314764337471503),(1448,136351925067834),(1449,869295894763380881),(1450,1085496718316282025),(1451,8855473044873370263623),(1452,106114953126033),(1453,8892389113697733558444),(1454,75264487757631218289139880),(1455,7563930766829495091339),(1456,1117012018358452376),(1457,1040450275608486038),(1458,1058470170803527819),(1459,981897980947685454),(1460,8523373161384681005198),(1461,7121271971551621914777),(1462,8966104026349407748235),(1463,355810761995796494),(1464,15436726383),(1465,1053968769125048378),(1467,85764121813017),(1468,128658297176175),(1469,1035947773545898086),(1470,1099007514648150184),(1471,1080990366889271354),(1472,16108011631),(1473,16241868923),(1474,1080966173405634672),(1475,1116994970424639603),(1476,15704481851),(1477,15704998011),(1482,86321931624585),(1483,55616380669045303061651592),(1484,133605092925618),(1485,56825306493165181198278796),(1486,981890284366291008),(1487,1080983769819603056),(1488,62871558931738411075223692),(1489,136354139668508),(1490,120410953367702),(1491,1053968769527701568),(1492,9150670554528199868616),(1493,74962330125735402235445422),(1494,8892389113697934983342),(1495,132506923524303),(1496,1085484072322023622),(1497,1053968767246000158),(1498,1085496717980950683),(1499,133605830647955),(1501,1085496716705276043),(1502,594258977035212479503878324254),(1503,936862535571259531),(1504,7674777882052298899627),(1505,7637672709877644050571),(1506,515044717463179285298995609736),(1507,73450766923757856256327884),(1509,8744815161659289624774),(1510,972895731106586825),(1511,8671010166567827783815),(1513,534854175943384603354314457224),(1515,118761685377159),(1516,463914195550068753),(1519,126458467901530),(1520,1035941176878686272),(1521,1581102),(1522,132506923409581),(1525,136348032778350),(1526,15705161839),(1527,65289927079803932852248712),(1528,576525630872182843),(1532,105563317993505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x63432a87c30d61 0x22b444e887b109e 0x22c41e781d91716 0x7642b888ad0e7a) (w 0x22c41ee845f0646 0x22b4340418d909e 0x85e243832e834b 0x85e10b80a3081d)) (q (w 0x11cc1e787e70a85 0xa4442785a90b42 0x85a134c1d9034a 0x176c56f82570002) (w 0x171c2e285d30bf6 0x68413382d50302 0x2a0c36b830b061e 0x18fc10bc291019e))) (q (q (w 0x16a42d08269084e 0xabc43d884f0a4e 0x694231818d1716 0x63644e865503b2) (w 0x69632c85910ca5 0xb54134c1a10b81 0x85c185830f084e 0x16a42d086d7050a)) (q (w 0xb5a197c0cf0522 0xa14185830f04ce 0xcbc133c0cf0dae 0x213c29385a90b42) (w 0xa445c582af10f6 0x6940ec88ad1046 0x99a16bc89d031a 0xabc43d85a90b42)))) (q (q (q (w 0x22b441182911716 0x63444e81a503b2 0xda41e98448865f 0x17042ee85f504ae) (w 0xb540d085cb0302 0xa14185830f05a6 0xb5c197810d0dae 0x213c29385a90b42)) (q (w 0xa445c582af10f6 0x33c0ec88ad1046 0x6060c6889d034a 0x103c19483f70321) (w 0x152412b80010146 0x17ec2ee85d5084a 0x171c2e585c90b82 0xb4c16a830f0342))) (q (q (w 0x16a42ff86d7050a 0x16841488135019e 0xabc43d884f0a4e 0x76445688231716) (w 0x6340c0889d034a 0x21ec2d485a104ce 0x208c1488b8b055e 0x22740d281d9115a)) (q (w 0x9a41874001831a 0xa1416a8217084e 0xcbc09a85ff0dae 0x69406781810002) (w 0x7640c688230522 0x22744568b8b055e 0x213c29385a90b42 0xd04005400190f6))))) (q (q (q (q (w 0x4433869c8147 0x10c439b4135909e 0x108409180a28303 0x28e1f08b6d01d2) (w 0x16841f088690269 0x213c000869d0b52 0x1bcc4e741238522 0x48e091887c831b)) (q (w 0x48c37f82f71045 0x48c17b86808343 0x1e9c0c0861e8247 0x150c2a381230846) (w 0x1a740d083e1026a 0x13da091c84f0002 0x213c000869d07c2 0xb2c16d8888826b))) (q (q (w 0x60614486ff0b42 0x244c0c08467108d 0x11fc45c874d14ce 0x1bfc5a587470a96) (w 0x2e6443d8123026a 0x48e42780010d3a 0xcec0028b6913b9 0x4d641285b106ea)) (q (w 0x60625687630939 0x2422034c0690409 0x274433041a187a2 0x7661c4837e834b) (w 0x85e02080450f81 0x95e29a85a70eb1 0x92635482490d1d 0x18a2133ca5d0a85)))) (q (q (q (w 0x5ec01a426996ee 0x1262081c1030202 0x19aa0bdc4ad162e 0xb5e327868f0222) (w 0x19ba197ca690899 0x52e35286b10296 0xd261f2825d0a89 0x26821b4c0410265)) (q (w 0x1d4435a86b90db2 0x1f1c32e437f8e12 0x1a1c14886c88713 0xfde45786b487a7) (w 0x16ea212cbbd0cb9 0x15b43384449818a 0x121e0698b9688e7 0x2b1227bc6e517dd))) (q (q (w 0x19522a4c64d0712 0x212431145719522 0x8742a445a78d2e 0x170619686228a93) (w 0x171e32d806f0d2d 0x2da2e5c73d02e5 0x1aec3c040b781a6 0x16b422c45d3831e)) (q (w 0x1a1c27d86828b5b 0x17765ab86968bb7 0x1d522fac45f0ea9 0x23ac26d45f788c6) (w 0x1d344b18b8a8bf7 0x17fe259831d1706 0x1d0a30fc95715b5 0x2f02327c3ff0cbe)))))) (q (q (q (q (q (w 0x255c32f8aaf0412 0x7a427285990132 0x1cdc077850d142e 0x1bfc1cd819d0a96) (w 0x2e0c2ff873701de 0x2438d87248d77 0xe6c26d85bd0bfa 0x13940ce85d11032)) (q (w 0x26d22dec54b142e 0x81c2a181d50012 0x255c40284db04de 0x16f428681e9118a) (w 0x17fc37f84e5142e 0x1aec5c1854b0b32 0x2042103c5ff0e6e 0x1a722dec66f0e6e))) (q (q (w 0x25640778b671126 0x16ac160847709a2 0x2dec25082070b52 0x2e0c37f85bd095e) (w 0x16f2103c74d106e 0x16ac44945ff8bce 0xb0423b86b10b52 0xd5434e88330d22)) (q (w 0x128453f84af06b6 0x18aa35dcb830e9a 0x1a44204840b0192 0x2c438d4409879e) (w 0x1344204872508b2 0x294c34e8af90582 0x108c3718437085e 0x2e0c2a585a90d76)))) (q (q (q (w 0x27d45c585ff0b7a 0x2bf454f40b19706 0x152c1034409886e 0x2e0c4fa80b108c6) (w 0x2d9c064846e840f 0x1a743a584d1075a 0x108c1ac8353085e 0x2dec2048627040e)) (q (w 0x287437f8a2109da 0x16a44fa80b108c6 0x16f418f8b830a96 0x27c0b588308163) (w 0x118c09e8143173a 0x62414f81b105ea 0x167448882890596 0x50e1448172827b))) (q (q (w 0x50c0ac81ef17f1 0xd8409e82f305da 0x2c42de843706b2 0x3962d080e4827b) (w 0x18fc34081690c25 0x3940ac81ef0287 0xd8c1ad82890596 0x62417682f30e9a)) (q (w 0x24442a5813d106e 0x2c45c185bd0b3a 0x299c1af85d08163 0x2c65c185bd0162) (w 0x27d2072c37d11dd 0x3fa09ec4ed0eea 0x19ba0b4c02902e2 0x165435741ef9022))))) (q (q (q (q (w 0x1ff2103c0b10cf2 0xbd619887a9177e 0x29ea204c0b90f09 0x992237c84f0aba) (w 0xbf45b9455d815a 0x19d427c86728b7b 0x41413b80fe8bff 0x43453a863484ef)) (q (w 0x20da086ca610cda 0xb3c33d46278a96 0xe7420746bb8c72 0x189c0c4439d889a) (w 0x8b61168aba8e87 0x11161d28445081d 0xaec22684c71385 0x18cc31e810d07a2))) (q (q (w 0x18d412885930c86 0xecc0228608821b 0x27ba226c6ed0e56 0x96c09144c7800e) (w 0xc8410f4593909e 0x18ce23e8bb6843f 0x1d2e1ec842d0835 0x117c1c5872b01dd)) (q (w 0x1e1645280ee8eb3 0x1e141f087f90331 0x1dac24e87630416 0xc8c4b183370956) (w 0x16123acc65f0eb2 0x59c31f4763966e 0x257a0b3c6290d02 0xf8445f47858776)))) (q (q (q (w 0x19344a281da8f4f 0x1f1e19281da8f87 0x1f9e341856d0381 0x298a1c2c4e50709) (w 0x4e609c8a0d0352 0x6a62a583e915f1 0x26ca3fcc1bb15e9 0x182419d87fd86f6)) (q (w 0x26c437183228c13 0x20460eb871e900b 0x16da1e5ca810795 0x1d5412b45b786d6) (w 0x18c4063865c84af 0x31e35186cb0d5e 0x1e52351c6630381 0x85459046cb8036))) (q (q (w 0xe323cac30f0616 0x252c26d48198f52 0x252c026483186f6 0x1cc3fa837100a6) (w 0x12640dc89c680a7 0xd8c0dd84c09093 0xa8e4b582a290cf 0x21a608a807102ad)) (q (w 0x1b1a43dc07b0e41 0x193a2dbc6790b6e 0x15bc34e84a9085e 0x12a43a648898e8a) (w 0x15a435b87451112 0x224e55484989113 0x24cc2d8851b0419 0x6fc15d420d8676))))))) (q (q (q (q (q (q (w 0x253c01089a88a37 0xc8a44ec5b1104a 0x1b8c4ab48ad8802 0xcec1d6844d0ca2) (w 0x197c454465181de 0x22a607786510f52 0x1612444c88907e5 0xf642a6841b04ce)) (q (w 0x148410481d484cf 0x2abc1b784e709d2 0x3bc34e42098776 0x13a62b486b70ade) (w 0x2c1f280db10a5 0x15365b4808300fe 0x37406d81250015 0x13a41f080a31076))) (q (q (w 0x1d14215854d1226 0x1a742b486b707e6 0x5bc43440a38ade 0x13a619d88ac824b) (w 0x10821cfc39f0831 0x14fc2a18491015a 0x18a43bb86b890d3 0x213c3f48754915b)) (q (w 0x22c60da89788eab 0x1ada31bc10f0c6d 0xc7c17a446f88de 0x22ce49d86b685eb) (w 0x1ada45ac8b70d6d 0x16c21f48b981de 0x217221fc3bd0802 0xcc637983230662)))) (q (q (q (w 0x2f1a160c2c10d6d 0x2176230845d1226 0x19843c6880d0ca9 0x203439f8286901b) (w 0x1b4c32a480d8cc2 0x2a8c45dc6130da7 0x184c58586909183 0x236e1dc86610d62)) (q (w 0x1b5a456c78d1159 0x32452048eb8512 0x19421d48ed8c52 0x1a72477c78d0c26) (w 0xbdc3d248f387a2 0x128440747a580ce 0x245e17d8654921b 0x167a48dc067019e))) (q (q (w 0x9cc0fb82fb1182 0x1e9411d82350312 0x230610a8067047e 0x1d42350c2150d41) (w 0x267413982610d9e 0x1b3e03388c105ee 0x230627089fb0a7d 0x97c2a589f5016a)) (q (w 0x16843a8846b04c2 0x1acc03382f70b4a 0x247e27089fa923b 0x16942d088c10b3d) (w 0x1ac2460c25f016a 0x2c740678a070b76 0x23543ff84f10d3a 0x230429d85510646))))) (q (q (q (q (w 0x195435986cf0496 0x2b417d87a5123a 0x19c17b825f016a 0x230618e8a5a8a77) (w 0x168419189fb1059 0x20f4358493b8b4a 0x168c14385bb0316 0x30c48d832a927b)) (q (w 0xe34077432b927a 0x2a1434e438d8d9a 0xd54358818f071a 0x24ec19585230956) (w 0x9cc2cf850d09c2 0x92c2d188c10a76 0x166432a86b30d9e 0x19c17d87a5123a))) (q (q (w 0xe3648686b084e7 0xcae19588f10a46 0x18a451487d3018d 0x202c19587370206) (w 0x2d43a9850d0332 0x6141368271000e 0x120c13082650aba 0x166432a82730d6e)) (q (w 0xbdc17d86b3123a 0x1e940fb80670b46 0xaea05ac6cf0496 0x1e9415a40c78216) (w 0x168412580b50596 0x2d403382db0cde 0x11fc50d8188816b 0x9963cb86b68207)))) (q (q (q (w 0x1eaa138c2150a29 0x151435b42738b4a 0xcae3f28200856b 0x1e942d287ab0d61) (w 0xc7c1aa88188a77 0x29640334545897e 0x16ee12885ba8abb 0x148a366cb3d0d49)) (q (w 0x1ea425583330936 0x944366845b0e6e 0xd2c1c3831a8937 0x132c26785330a6e) (w 0x33c066880f091e 0x1ac40c784790b76 0x168c2d082510936 0x19ba066c6910b4a))) (q (q (w 0x120c066831b85ee 0x195435987a50a4e 0x1482066c0670bc6 0x165c1a5c189046a) (w 0x228c2a088df0f52 0x2b2442a438780ce 0xc8c3d484ab0666 0x167c2a184ef07f2)) (q (w 0x1ea41a5447980ce 0x11e42cb84030aa6 0x33435b838708fe 0x2d40fb855d0bc6) (w 0x11e2066c0670d22 0xbec4b6859d0b2e 0x165c290434b80ce 0x11fc15b85410f52)))))) (q (q (q (q (q (w 0xd2e033823b0696 0x19c422896d0719 0xbec2f5810c870f 0x231439b866f0d4a) (w 0x24cc1df869d05ee 0x19c11d84ad1646 0x4340a686b0821b 0x1acc2d285a109c2)) (q (w 0x3341a584830d6e 0x7dc3d280b50d22 0x3341a586b7070e 0x2d40fb86b30d22) (w 0x148446a898e819b 0xf140348612821b 0x228c034c18f0b4a 0x1ac429083870d6e))) (q (q (w 0x2d43d2896d08fe 0x19c11d86b3019a 0x228c0348b10829b 0x8ec06680b50f4a) (w 0x11fc0a684ef00ce 0x1bc48b4069890a 0x1684266434b80ce 0x62c10243878b4a)) (q (w 0x21b4191838d907a 0xd2c1c3836b0d4a 0x33405a87a50b4a 0x53427784e10d66) (w 0x8ec03486b11646 0x16941d1406980ce 0x12b45918497076e 0x120c1a582730d62)))) (q (q (q (w 0x3343d2823b00d2 0x242c358406980ce 0x7dc29382730906 0xe320a6c0690f4a) (w 0x11c435842738b4a 0x1adc540869d04e6 0xdac3528737029a 0x3343d283b7070e)) (q (w 0x1a9439b835b0d66 0x3343d2838706d6 0x12ac195414d8d66 0x14ec0a687a50b4a) (w 0x16942d08a42829b 0x9cc39b86a484e7 0x53435980cd0f4a 0xd2c3d286a0829b))) (q (q (w 0x534270810d019a 0x334034855d0696 0x11dc29782b480d3 0xba423540cd879e) (w 0x19540328612829b 0x9ce5ac806680cb 0x8140c588f11189 0x168c0bc8065101a)) (q (w 0xbec3d281f70b4a 0x18fa032c06900ce 0x31403280c7818e 0xbec32a87a50b42) (w 0x19bc35b82510906 0x31a032c06705ee 0x1684032862902ee 0x94417d86550f4a))))) (q (q (q (q (w 0x19c17b866f0d6e 0x85413988ba80cb 0xbec0a687a50b4a 0x18a2063c06900ce) (w 0xc6414482a112ee 0x19bc35b8065018e 0x19c17d865505ee 0x1d1c48f89f480cb)) (q (w 0x1e942d285a100ca 0x40a032c6b3016a 0x19bc13287470a96 0xb2c05a87a50b42) (w 0x19416d82e905da 0x1a43a8406580ce 0x154c5a4406580ca 0x2d64308a7680d3))) (q (q (w 0x1362063c2f71399 0x289c24041038aea 0x2d0426d84d90716 0x165c2cd8319036a) (w 0x19403385570ba2 0xa8448c85850806 0x1f4446d414d80ce 0x6ec32f8397110e)) (q (w 0x10cc34e81b50962 0x1940fb8067086a 0x9962eb86a482f3 0x5e453386b708be) (w 0x33c21182a10312 0x10cc34e82fb0caa 0xc620bcc067086a 0x2642139c2ed0c3e)))) (q (q (q (w 0x13ac139817905d2 0x19c1508065086a 0x19c2cc814d086e 0x1cdc13286b6829b) (w 0x195421a80cf116e 0x108c21b84330d3a 0x19c0a6831505f6 0xc8c25c818882f3)) (q (w 0x11dc26c82c309da 0x94415d8533037e 0x17442aa810b0d6e 0x19bc32a863f131a) (w 0xbdc17d85a30b42 0x24640a6817700ca 0xa840bc85850a8e 0x1eec485410b80ce))) (q (q (w 0x26642d185a10b02 0xc4452b414d80ce 0x233c26b417980ce 0x5e42c285470716) (w 0x5342d185a109d6 0x1adc17b866f04a2 0x7dc03380651442 0x15542ac8b7c82f3)) (q (w 0x5340bc84af0646 0x28844cc86b704a2 0xbdc337806503ee 0x20dc517414d80ce) (w 0x19403389430b0a 0x152c39886b682f3 0x534358818f02f2 0x168c3378655018a)))))))) (q (q (q (q (q (q (q (w 0x18a403382fb05ee 0x112432a414d8216 0x233c48541798c52 0x1adc12881790d62) (w 0x250c2a3857d0a96 0x7dc2d185a10312 0xbdc337814d00ca 0x5e6085806705f6)) (q (w 0x167c1af84eb0ff5 0xa6417485570b06 0x20c4077426580ce 0x135c26d848103aa) (w 0x244c4ab873709d6 0x160c57c835f0962 0x31a077c65f0306 0x152c2cb86b71676))) (q (q (w 0x168c2d080ef0a8e 0xa7c0c1810b0cde 0xbdc0a6826502f2 0x3be033806503ee) (w 0x2502085c7250d6d 0x1694369414d9226 0x1d3c11f8613042a 0xc8c1c584db037e)) (q (w 0x2d542ae8a170806 0x3bc3a884e500ce 0x5e603382fb00ca 0x168429982510635) (w 0x1adc50b85470b46 0x1d3c11a8189132a 0x13940338b550aba 0x756077875100ca)))) (q (q (q (w 0xd2c0ea84770205 0x5e42558a950d22 0x1d3c50b82150806 0x13940338b550aba) (w 0x40e077875100ca 0x40c35882710e9d 0x3bc3a887b9037e 0xb6c5d6417980ca)) (q (w 0x1940fb806702f2 0x21120bcc0ef0ea2 0x16942d18a59117a 0x63c3a8806509ca) (w 0x11dc03380ef0d62 0x28b20eac10302f2 0x12040ea874f132a 0x1d44272810302f2))) (q (q (w 0x196033806501de 0x2f8a077c9131319 0x29ec032c06700ca 0x40e03286e880cf) (w 0x1c0918711109d 0x131c35b41798012 0x13040dc810683ab 0x194498426590ce)) (q (w 0x9ce032844e84e3 0x261a15ac0650611 0x19423a42c380ca 0x1c0457f87dc85b7) (w 0xc56032867c8613 0x1ada18dc7490d6d 0x96c35b432b87c2 0xd2e2a786b684b7))))) (q (q (q (q (w 0x1ada1afc5530d6d 0x14fc35b436b8a82 0xe362a186b6870f 0x1ada1d1c47d0d6d) (w 0x149c24143e18e22 0x113e29e86b68893 0xc3a238c5390d6d 0x149c131430f80ca)) (q (w 0xfbe29383ee84c7 0x1ada23ac54b0d6d 0x1942bc44798aa2 0x120e032857a88fb) (w 0x1ada247c0650aed 0xf7435b43d987b2 0xfc629383f087bb 0x1ada1f3c3e70d6d))) (q (q (w 0x19428843e587ca 0x12c6032850e8937 0x1ada130c52704c1 0x194185425d84ba) (w 0x12e603285128617 0x1ada260c5270bd1 0x149c24044c78fe2 0x132e41786b68903)) (q (w 0x1ada266c527118d 0x20b435b44cf91c2 0x143e45186b689af 0x2322288c8dd0d6d) (w 0x149c38245138a4e 0x14e637586b68a5f 0x1ada29dc8e90d6d 0x149c070453d930a)))) (q (q (q (w 0x14fe4d886b681c3 0x1ada2a0c9df0d6d 0x19436d4543937e 0x153e293855a8a97) (w 0x2fc22a8c5270fbd 0x1b8c35b455380ca 0x156e3a386b68ab3 0x1ada2aeca4d0d6d)) (q (w 0x149c52445759496 0x15e64fa86b68aef 0x1f8a2bdc8df0d6d 0x299c35b457d8a4e) (w 0x168e49586b68b43 0x1ada2d2ca810d6d 0x240435b40e981d2 0x17462e886b68b77))) (q (q (w 0x1ada2ebca1d0d6d 0x269c35b45e39442 0x17ae43f86b68bd3 0x1ada30fc0650da9) (w 0x194596467d963e 0x1afe29386be8d43 0x1ada34cc5270d31 0x149c36246cd907e)) (q (w 0x1b3e2938b828d8b 0x2eaa369cb990d6d 0x149c3a046d58a4e 0x1b8e5db86b68db7) (w 0x1ada09dc5270275 0x2f1c35b46e9964a 0x1c164b086b68dd7 0x1ada0f9c06503e5)))))) (q (q (q (q (q (w 0x1d3435b4711909a 0x1d0655b86b68e4b 0x17ba3a3c5271299 0xfa435b45ef80ca) (w 0x12d625a86b687d3 0x1ada3a4c9bd0d6d 0x114c35b43a18742 0x129629384a488a7)) (q (w 0x16b2019c5270065 0x149c2fa45ad8a4e 0x4f609e86b68beb 0x138a3a1c7430d6d) (w 0x1945f544e380ca 0x189e31386b68e9b 0x1ada2fbc5270bed 0x1940a540e581ca))) (q (q (w 0xd261a486b68297 0x1ada3a8c8a90d6d 0x1943d047538eb2 0x6a60d486b68eb3) (w 0x1ada328c6510d6d 0x21a435b46338c66 0x1e8640286b68f2f 0x1ada2a6c54d0d6d)) (q (w 0x19419342a38546 0x111e0328446864f 0x1ada12bc52704ad 0x1d2c35b426784ce) (w 0xec603283b08e97 0x1e521e5c3cb0d6d 0x1d8c35b479580ca 0x1d5629387548ec7)))) (q (q (q (w 0x1e9603285270fdd 0x11ba3d3c7a70d6d 0x1ada032c52700ca 0x217435b42b7856e) (w 0x149e29388ec88df 0x1ada3d5c9950d6d 0x2cbc35b406980d2 0x1eee14882068d6f)) (q (w 0x19a3eec70900cd 0x2de403347df8ada 0x1f9609d80668fc7 0x19823f7ca9900cd) (w 0x222403347f18a0a 0x201657886a88ff7 0x69e24d81a70961 0x2d82406c70300cd))) (q (q (w 0x162c0334819863a 0xc84202876c905b 0x20be27f8066880b 0x20de383813b1171) (w 0x1d3a41fc50700cd 0xc3c34048458596 0x23140a1884d8e7a 0x8d4114890b0956)) (q (w 0x5ec0868215046e 0x2d2a0bdc4750b36 0x2afa2cdc8230b6a 0x208e2bc85b583d2) (w 0x213e340873d10c5 0x50c340873d0f29 0x8dc11a8b4103d6 0x13c40c1818711aa))))) (q (q (q (q (w 0x19da0f5c73708c6 0x208c0f5479583d2 0x2f6433041eb89e2 0x248a411c2150452) (w 0x1cb40584855878e 0x7ac24087fb0b16 0x217605880668e5b 0x84060886185fe)) (q (w 0x8a41d38199000e 0x226c5068acf0cbe 0x21540c181870e5a 0x13c444487370966) (w 0x3060f586c508c6 0x197c330850b0339 0x30446a851d0452 0x30627887370966))) (q (q (w 0x7ac06085b50aed 0x7ae2a3848e8183 0xe9e2bb82f30bcd 0x19822daca5f00cd) (w 0x163444483010fde 0x13c411b83450182 0x1b1446281430d86 0x15f21d3c0c1074e)) (q (w 0x1a42396c18705c6 0x50c1a2886984e2 0x1dec24982130cc2 0x283c4f6867709b2) (w 0xbcc0f481e50eea 0x163444483a70aee 0x79627886c50182 0x8a41d3c2710cc1)))) (q (q (q (w 0xecc33386b08927 0xc8c3d487e111a6 0x11e444484930d22 0x8540f284f10b3e) (w 0x3040f782290cc2 0x432249c46705fe 0x124e249866789e2 0x13c4086c2350219)) (q (w 0x50c249870e8d8b 0x8dc33344938d8a 0x10140b344938926 0xfe4151838d015a) (w 0x50c4e083c508f2 0xb8c17982ed054e 0x60c0c381e50926 0x19a0f2c15909e2))) (q (q (w 0xe9c34842a78a12 0x13c40a183450602 0x7a417985991112 0x1b0c0f282e30162) (w 0xe9e0f2859905e6 0x28345bc88610d85 0x50c11b874f068a 0x22240f28599074e)) (q (w 0x12cc42a440589e2 0x20d2249c4f1118a 0x14bc34e466789c6 0x28343a7852504ae) (w 0x95e2a384b30af2 0x1ac429a851311e5 0x167c2a382571046 0x119c4628435033a))))))) (q (q (q (q (q (q (w 0x1a94337816b04a2 0x1c3c17f86130d02 0x166444484050926 0x13c41d385790b1a) (w 0x298a0b5c0c103ca 0x95e0c18a0d0452 0xe9e24083850fc5 0x15e42c688891116)) (q (w 0xe6c06082f309e2 0x16341d34405833a 0xe6c17984f10af2 0x1424a43a7833a) (w 0x11245678adb0332 0x283412b88c50452 0x6741cd8405074e 0x15e406088890306))) (q (q (w 0x1a721d3c2f309e2 0x108c48984350a4e 0x13c42bc8467074e 0x232a1d3c2f30182) (w 0x21f4033440591a6 0x198452f80c10927 0x125644483a713c6 0x12ce3f087a90fdd)) (q (w 0x2af425982290cc1 0x222424a887d118a 0x125627884650182 0x12543a782151099) (w 0x43417983a702d6 0x1b12086c4f105e6 0x16343fd43a785da 0x210a259c0c1092b)))) (q (q (q (w 0x149e33889e514be 0x14243308a030b79 0x12ce24084b30a4e 0x1f64290865f0339) (w 0x141c28486610452 0xae4341452789e2 0x4342938b4d0c82 0x125425980c1074e)) (q (w 0x18dc33f42b98182 0x11242f38810892b 0x13c412b84a903e2 0x43e08786ae84af) (w 0x43412b872d0b95 0x5ac1d382b90182 0x123c34d425789e2 0xa4424742b984ea))) (q (q (w 0x12cc08786468967 0x143441f819c821f 0x12cc34045278162 0x13c428f84a10d72) (w 0x15e2297c3a71112 0x97a2dec4f1141e 0x11fc15b813d0702 0x6743b184690736)) (q (w 0x11d42de865f071e 0x13c40c3852f141a 0xabc12b810d0182 0x92442785b6827b) (w 0x128433082af0572 0x12445d842498a3a 0x5ac444824902f6 0x2f941d38229046e))))) (q (q (q (q (w 0xe3c401851d0716 0x11a412b85e70af2 0x7a4060859f0806 0x5ee08684f1027a) (w 0x12840bd810f0929 0x15e41d388890a3a 0x100c234838f04ae 0x7a408680c10b3e)) (q (w 0x225a087c4f1027a 0x19e430184b30eb2 0x1fc425986c6827b 0x166c28e80670942) (w 0x100c234838f05fa 0x13c409e82e30b3e 0x4340b580c11112 0x1e5209ec10f074e))) (q (q (w 0x11e41fc8a170d9a 0x30409e8be508d2 0xe9c3408257021a 0x7a42938670827b) (w 0x4f42bc81f105c6 0x95c44484f1021e 0x18ec33386b2821f 0x1d4437f869d0e7a)) (q (w 0xe3412586770636 0x14841c7846907f2 0x3040f482e30e3a 0x151c49784f1021a) (w 0x22241d38257021e 0x5cc14485d08183 0x24bc17185bd0cbe 0x5ac08785470182)))) (q (q (q (w 0x30612b83a7021a 0x3e141800f0501 0x2e5c34e842315cd 0x24443d58487146e) (w 0x436178803102b2 0x40e34881030d65 0x434272847f0612 0x1a7423284630d4a)) (q (w 0x1c3c462803109ee 0x436233816302b2 0x16fc2a280910a45 0x9dc3b980ab028a) (w 0xe0c0c48a391206 0x1c27284f10b3a 0x11941e284630012 0x119c01884f70172))) (q (q (w 0x28ea087c8c51652 0x147451f82371612 0x2ca40878add068a 0x1c3c1e288c502b2) (w 0x43e0b180b908ca 0x2b942b084e50205 0x1a9451c810d0d72 0xc427b869d08c6)) (q (w 0x119c0b1870f118a 0x27a081c10f02b2 0x2c3a086c23700b2 0x40c0868189047a) (w 0x58c46283c50062 0x40e23281590e1e 0xd8c2a2808f0139 0xf1457088d9096e)))))) (q (q (q (q (q (w 0x8fc17c874f118a 0xbbc2cc8009000e 0x43e5a2876c811f 0x17c05c81450156) (w 0xbbc0f2808f02c2 0x118c23381030b32 0x23e004815908ca 0xf1419180310fa1)) (q (w 0x6841c640ab847e 0x4f611f89ae8207 0x1a7417b81030cdd 0x1a9408787bf01a6) (w 0x2ec1fc840308b6 0x18400382690156 0x240ac815d027a 0x23c361859903ca))) (q (q (w 0x6ec083408f8caa 0xba4286851f0312 0x2d1418c859d0282 0x79432a82690157) (w 0x1b0c0ae8599047e 0xc62081c08f02b2 0xc62087c23f168a 0x2f45a281890476)) (q (w 0x4cc087805f028a 0x119c231808f02b2 0x79408182f705de 0xd5c266405f8b32) (w 0x1b9417a81071172 0x62405e876d01ce 0x2d1405583230476 0x23c0ac805f000a)))) (q (q (q (w 0x40c233846308ca 0x16d202fc59903ca 0x119c232832315c2 0x1d3c37f82f90cc2) (w 0xbdc4448463047e 0x17c08182ef02c2 0x13c54580fe80bf 0x1ca41b440ab827e)) (q (w 0x2f413b814501b2 0x129c11e818905e2 0x43423180ab0e5e 0xf140ac81630062) (w 0x119c04783230e1e 0x2ae02f810308ca 0x2444073851706c9 0x8f40c48277146e))) (q (q (w 0x40c018810d011e 0x275407f410d82b2 0x1cbc04e813f009e 0xc40ac80ab021a) (w 0xc8c38783c502c6 0x40c2328467011e 0x1dc40e0408f80be 0x21f4383876b0462)) (q (w 0x23c47e84370862 0x17c38781630646 0x40c233846308ca 0x282c0cc405f8caa) (w 0x2ae00287c8811f 0x1ad2081c35307f5 0x162c18a410d905e 0x4ce5868066821f))))) (q (q (q (q (w 0x198209ec569105d 0x1ad436782f9105e 0x4f20a0c2f70ad2 0x504361413d8b1e) (w 0x2b4074417380be 0x2b62a089cb0dc6 0x139422d84050645 0x16320bdc3a311c6)) (q (w 0x187a0d0c58b1542 0x1a043148613051e 0x140403341bb97f2 0x7a627d806683cb) (w 0x31a0f8c1df038d 0x1cc00540c785f2 0x87425842298e1e 0x92605789d6846f))) (q (q (w 0x95e17a86f51761 0xade03986f3075d 0x1ac215cc4a10971 0x2e2c03341c5838a) (w 0x8c22883b485eb 0xc2605780e70036 0x1af418dc18f1505 0x13ec353436387a6)) (q (w 0xd965bf81370d56 0xc26057830913ad 0x1bcc0c688950015 0xc241ec8417015e) (w 0xe0627684da86d3 0x184435587811041 0x126c39f43a78ca6 0x6f21d7c0630406)))) (q (q (q (w 0xebc10a8607168a 0xc8c1ad83810312 0x67c1db84e10722 0xeb426d867d0cc2) (w 0x1ecc12b80810086 0xe061ec800b06f6 0xe4630483a313d1 0xdec1ae898109b5)) (q (w 0x9ee043827b0dba 0xe021aec0af0be1 0xf64057835d04f6 0x105c06c839106d2) (w 0x211a13dc3090826 0xd7652c8b4516d6 0x13841ae8607075d 0x19f40f68661076e))) (q (q (w 0x10c1d684db08e2 0xdec3d982570102 0x9ec0c281870016 0xe441b483d9015e) (w 0xc24209841701b2 0xed41bd800a83db 0x105c05780d903da 0x154c1d341ed8612)) (q (w 0x1f2a05ac709016a 0x16ec12382a9037a 0x198c16080b505ee 0x6f4582859e84f7) (w 0x134417b82470552 0x1c9413d80b508e2 0x541b486610cc6 0x1ea41da80211166))))))))) (q (q (q (q (q (q (q (q (w 0x6c200832306b6 0x37c37683d9082e 0xc2420980af03da 0x84459814a816b) (w 0x2d417e8309082e 0x52e05781ed01be 0x52c2d583650ca9 0x1ea41b380b505fa)) (q (w 0x6c37688b3076a 0xf640f680df0042 0x105c20980af079e 0xfe426640b58612) (w 0x104c20b80b50297 0x198c03340b58612 0x20f40c5843a83db 0x1ff410b84810cc2))) (q (q (w 0x20cc3d780630dee 0x6c5d886f30016 0xf5c3d783771066 0x105c05780b50656) (w 0x15a440640b58612 0x162c4d285b1042f 0x2d41958449048f 0xc2420b83d71762)) (q (w 0x26cc332831484f7 0xf5c20b8bb104f6 0x2d4184832b0b16 0x9ec1bc824684f7) (w 0xc2419580b50892 0x1ea4365800a848f 0xde41eb80af048e 0x195a123c30904f6)))) (q (q (q (w 0x91c43e8bb30fbe 0x16043a2427b816a 0xd6c499847100ce 0x1272154c3d909d2) (w 0x198430281a50572 0x196c154806313b2 0xf643d486f30eae 0x2d4123887d015e)) (q (w 0x105c209844d076e 0x7020d2c30904f6 0xaa643e875705f2 0x1924325838914e5) (w 0x7dc154897105fa 0x15a42d88021104a 0x30c13d81a50892 0x69612380b50612))) (q (q (w 0xc2420984170295 0xbf4332414b848e 0x5d45d085fc84f7 0x1bcc03982b7009e) (w 0x12c22782c882eb 0x1c943ee87f30156 0xc8c1ad82e505fa 0xf6443e83b3071e)) (q (w 0x20f4493404b823a 0x80c0c5878d089a 0x20433082f70c0e 0x5d413d804b00c6) (w 0xeb2025c3d904ae 0x12c2348371071e 0xf6405a82470826 0x37c18484170296))))) (q (q (q (q (w 0x2f7a025c0af000a 0x1c0c03384731212 0x24242ff4175879e 0x24245a3427b900a) (w 0x1c9413d806716a2 0x11341c7832306b6 0x95c43e83cf02ea 0x6940a5804b07b2)) (q (w 0x104c20b80b5048e 0x2e84191404b8612 0x1cc15b8371007e 0x1ea4365403f8de6) (w 0x2c00d89748297 0x2d41238417015e 0x1932025c3090096 0x21d205ac65b0a92))) (q (q (w 0x2bc45583eb063e 0x696193866082eb 0x30c123c4290815 0x275a13dc56f079e) (w 0x29cc1d542a988a2 0x223435a814b07ba 0x6920a5c04b0186 0x1b2c0ba83010786)) (q (w 0xfac19083831166 0x8c13d814b07e2 0x101c07185b30042 0x1a04147804b015e) (w 0x79435840e38c52 0x27a20a5c5690d66 0xf64224814b0602 0x21f444686b504ae)))) (q (q (q (w 0x105c4f3837906f6 0xa3c071869d01ba 0x38e02586810c52 0x38a0a5c79d0245) (w 0xaa2071c04b05f6 0x2bc02580e301ae 0x5440aa87da81c7 0x185434f41518096)) (q (w 0x696071815082eb 0x694057841713ad 0x6940aa83b4834b 0xed2071c04b01c6) (w 0x20c01180dd0552 0x69602580af1346 0xbec5fc83c10bf9 0x16cc20b83b50766))) (q (q (w 0x12c0d2807f01c6 0x38c06b824881c7 0xde40a8404b8096 0x1bc2025c1a50096) (w 0x1162071c415085a 0x260a0a8c379023e 0x163418a41a58096 0x39c0d288c483cb)) (q (w 0x79415141a5800a 0x23dc16c872b0cc6 0xdc40a88177028a 0x104071415180ae) (w 0x1b94216825702a2 0x105407680f501e6 0x39c02582f9034a 0x2f8a079c00501be)))))) (q (q (q (q (q (w 0x22e42c6813b0266 0x51207ac433023e 0x1b9402b817705de 0x37c07380ed01ea) (w 0x239a076c0f3000a 0x37c07881770366 0xfbc45c40f5800a 0x13c17c824482a3)) (q (w 0x2dac175814500aa 0x37c0bb80f101ea 0x20745a240f5800a 0x37c0bb80f5020e) (w 0x22e207ac0ed000a 0x83a0d2cb0d03ca 0x2ae33084490156 0x2ac2a086eb08fd))) (q (q (w 0xe2c0d2837d05ee 0x198404584dd009a 0x89c02a81e316a6 0x22e0bb8319042a) (w 0x2d7a055c9190275 0x2ac03341a580ae 0x2c3423188b90b1a 0x6240da822b0cc2)) (q (w 0x5dc07383190116 0x2f407580ed01e6 0x1406f80f5017e 0x1e9445c408b85de) (w 0x3cc045811f0157 0x2f8a076c00501ce 0x3b607980ed161a 0x47c07685691171)))) (q (q (q (w 0x3cc00280e70116 0xa7411d88e68117 0x47c45c40ed82ee 0x15c4f481450982) (w 0x10cc3728431097e 0x1fe428b8a37104e 0x28da02bc0bd000a 0xd600280350c9e)) (q (w 0xd5c20c846302a1 0xd418f8431020e 0x8d40c480bd00ae 0xbe40bb8b6b047e) (w 0x2a64055403585d6 0x12408f80471402 0x3ac5a28055028a 0x222407682eb006a))) (q (q (w 0x3cc04582f90cc2 0x1407380df02ee 0x11e2fb8066806b 0x27f2024c0351515) (w 0x11840a840559226 0x238c2c640578642 0x154c352408b8b16 0x3ae39e86d68157)) (q (w 0x3b644c804b16c5 0x3d64ae80f39226 0x132408fc2151089 0x23120bbc291061e) (w 0x243c3d041b392de 0xffc5d8420f8746 0x89e1bb80ed0676 0xcec076878512c5))))) (q (q (q (q (w 0x3b42c6820e8457 0x42428d4235844e 0x12840f5423b89be 0x9260ca88b283d7) (w 0x4d212bc3a315b1 0x4d61d180ed0a76 0x9ee39b8a530a79 0x216042833d0de1)) (q (w 0xf7a151ca451075 0x272407642a986e6 0x80c0c58876856f 0x16a447f848e8573) (w 0xbae17f86ce85b3 0x1202184c4511015 0x2d3c1bb8ad90fe6 0x163c2c5858d0cc2))) (q (q (w 0xdcc184432780c6 0x5f2184c58b0b1a 0x18c26e8bc505ee 0xd763d68a54867b) (w 0xd962d3806f0849 0x1b841b4c17d1789 0xac19e43719056 0x217c19187150da2)) (q (w 0xbac3c384dd08c6 0x18c18482fd0cc2 0x2c367858d08be 0x163436783090252) (w 0xc26094800a8057 0x5f4121865f1799 0x279403082f711f6 0xbf406983e300c6)))) (q (q (q (w 0x90e26e873708c6 0x106437783611789 0x120417b833702fa 0x1cdc33084dd0486) (w 0x34c42f82fd08c6 0xdcc1bb800b07c6 0x18c2c5858d0612 0x90e36782ff0056)) (q (w 0xd6454d858706c9 0x5f41e4809506b6 0x18426e8063067a 0x2ac2030c15b0f6a) (w 0x56e2c5858d09d6 0x1544fe82f706e1 0x1c0ad845b0aa2 0x198426e80d9002a))) (q (q (w 0x8c3d780dd05fa 0x18c2c5802b0486 0x156163858d0242 0x541b483c500c1) (w 0xbf433084dd01b2 0xac01187af01ba 0x162c22f885f00c6 0xb9417b82430b1a)) (q (w 0xbdc030415b85c6 0x37427684e500c3 0x8c3d780d9002a 0xac17e866100c6) (w 0x118c121858b08be 0x734164417d8b1a 0x167c1e2874700c2 0x1c17b815b06d2))))))) (q (q (q (q (q (q (w 0x198426e80d9002a 0x8c3d780dd05fa 0x117c42f80630056 0x118c121858b00aa) (w 0x56367817d0b1a 0x17141098ab90f3d 0x78416982150446 0x180c0af84c9061e)) (q (w 0x139417c8b85167e 0x192c19381d109b6 0xdf401c80630b52 0x2e1c2c5858d002a) (w 0x163c2fb86350162 0x9d4457402385d6 0xbf42b886608057 0x8c095894905fe))) (q (q (w 0x162c2c68063002a 0x8e1ed8952802b 0x19ba02ac3c3139d 0x16343f240618156) (w 0x106c1ff84408257 0x5f62d4844482b7 0x7463a481eb06d5 0x92c0c581230746)) (q (w 0x7862b18283050a 0x21f40f5c32b1749 0xc8c3d088d08427 0x13ac1c585108487) (w 0x90e1d184cf0486 0xcac0a842138426 0xdd429f8b690842 0xe8c00388f90682)))) (q (q (q (w 0xae015869685a7 0xc14184c1f70d45 0x7dc0f643278e12 0xd6658d830e867b) (w 0x1b320b7c16f11ad 0x15ac245435b86be 0x11a41c7805286cb 0x1bcc4ad40539172)) (q (w 0x841a088b286d3 0xcec4be402185a6 0xdc63e3883285a7 0x55a1b9c0d31015) (w 0x1c120b8c17100f6 0xdf63a285690866 0x106a1c0c2ef10f1 0xf9405b438381a6))) (q (q (w 0x7b618081ec816f 0x92042c0850cc1 0x2401a402585fa 0x9a61348654806b) (w 0x2620a8c15113ad 0x15a427140998b32 0xe262af8a8685fb 0x19a1c5c3790fb5)) (q (w 0xde422143918d7e 0x19a1d5c081074f 0x33c39843af8eae 0xede27c8642876b) (w 0xf2633088ef0ca9 0x15a41edca5f1059 0x131c15b84810dee 0xf761d5866106f2))))) (q (q (q (q (w 0xeac33081750b69 0x114a1efc37908b2 0x16b41d583df138a 0x11641fc83dd0012) (w 0x91a1efcb8b06f2 0x5d43928bd30c4a 0x27140b6836d06ae 0x1fc00280e70d3a)) (q (w 0xf7400485ad0716 0x1cdc22c83f9079e 0xf22073c37908c6 0x5fc0738bb108a6) (w 0x1cc1d5846305ee 0x242d6838b00fe 0xde422c83f907ba 0x1ea41b840e787be))) (q (q (w 0x39c2f486550792 0x11642d683cf07f2 0x10c03f83dd0d3a 0xde4004838b00e6) (w 0x94c14340738756 0x1cc02083a680ff 0x139c41882088083 0x197c4af40738776)) (q (w 0x5b64ed887081cf 0xaea0bac70100cd 0x12f209bc137098a 0x5a104c7250c4e) (w 0x270c1d142478666 0x270c33f425388ee 0xdc6031820486db 0xde634784fd0d55)))) (q (q (q (w 0x2c8a1c5c2510fa5 0xa413b423d847a 0x2fc19143a781b2 0x99e21582668757) (w 0x26a023c569008d 0x244c2d280e50aba 0x11bc230890708fe 0x175a04dc8b9015a)) (q (w 0xaac5a943bb8532 0x9e4136838c8557 0xe362c7806684f3 0x19a1eec3151171) (w 0xf7e13687710246 0xcec1e18bcb1049 0x1ad43588055068a 0x142c27f85090d22))) (q (q (w 0xcac0f743eb8cc2 0xfac023806704f2 0x624173831907be 0x9e617b87450556) (w 0xa6402386e90311 0x2392155c3eb04f2 0x1c921efc31916a6 0x1bcc04f8851006e)) (q (w 0x11c04d8267031a 0xaac0c4877100b2 0xbdc13c83df0532 0xde17d82f902b2) (w 0x1dc417b8b8b0e99 0xbe40ac88e7053e 0x564473409b806e 0x1a444e986b084f3)))))) (q (q (q (q (q (w 0xff214cc50b0a12 0x1d1414c80470e92 0xa240dc81ab053e 0x31401b809b04f2) (w 0x198417d86290caa 0xff4330403785f2 0x2e2c271409b8e8a 0x26c01081b98d66)) (q (w 0x1ad427f80470e8a 0x27cc2eb42798cc2 0x1ad427f804704f2 0x9e61198661047e) (w 0x1acc0e181ff09c5 0x2d720e1c6b509fe 0x4f43a083a10042 0xa4c35c80b10386))) (q (q (w 0x31435a821504f2 0xbdc33781890caa 0xdc11f82390466 0x18a417d82f90cc2) (w 0xe842f18b5c83ff 0x2c40e1813d0e82 0x1ad431482930d72 0x70e33782f90cc2)) (q (w 0xd6c12184171165 0xeec3a2809b0372 0x7fc0cc81c3008e 0x62406284ff05ee) (w 0x8e411986550d6a 0x18a401b8215047e 0x9a417c866105f6 0xde17d816105f6)))) (q (q (q (w 0xda04dc0350015 0x3ec20d41618702 0x1645cd892d0166 0x70e06980b90312) (w 0x1c2a0ffc70d1189 0x7fc37280fb0cbe 0x544379809e83ff 0x3e407b841b027e)) (q (w 0xa5c0e181ff017e 0xa5c0e180490632 0x5840ac80370632 0x219207bc2ef08c6) (w 0x119c37240f981b2 0x34c080c101027f 0xd408041c3817a 0x2f407c81c30016))) (q (q (w 0x56401b8189052e 0xd607b823302c2 0x1b9407d865f00b9 0x5041f2841b00bb) (w 0x8cc18c80d302d6 0xc8a07bc03702b2 0x27c0fa835109ea 0x2c0788051007a)) (q (w 0x146435841b0832 0x174028832b00c1 0x1ad40a084ff0da6 0xdc150874502d6) (w 0xbdc38d82f90cc2 0x3dc0ac82330632 0x14601b88790312 0x10cc313405d85da))))) (q (q (q (q (w 0x1b4c05d896a813f 0x120205dc905020e 0x1aca078cb5b16aa 0x984078812305fa) (w 0x50417c82f70cc2 0x3c602882ed0312 0xea40cf800513ed 0x31a07bc4bb037a)) (q (w 0x3dc17a84eb0746 0x27c21886e50e8a 0x13fc0c4802f0176 0xd407882f90cc2) (w 0xc4c1888159006e 0x14417680510d6a 0x1b9405d409f85ee 0x624017829d135e))) (q (q (w 0x27c11f82f700ba 0xdc0ac805101e2 0xba418c4035806a 0xa5c0ac823f00a3) (w 0x14202ec037006a 0xdc01a829702b2 0x12843a486d880a3 0x1b941d3808f0962)) (q (w 0x1a41ca873909c2 0xba40a0835f0f56 0x13fc01b829702b2 0x1ad410a80350cc2) (w 0xd6028822f00ba 0x3b2028c43315f9 0x91202ec72101c6 0xc640c3818500be)))) (q (q (q (w 0xa5c01a815d05ce 0x1a617c8159006e 0x57401b80d30135 0xa64033408f806a) (w 0x10c406c802c8137 0x27e1ab841e805b 0x10c4016808f01fe 0x57401b8159120e)) (q (w 0x10c404f40bb806a 0xd40ae8037118a 0x1fd4043409f811e 0x255c32f82f9079a) (w 0x1b941cb81450862 0x3f4188815d01fe 0xdc01a808f013e 0x66404d40c782b2))) (q (q (w 0x22e42c682f90cc2 0xa7405d8525018e 0x1ae42b183950cbe 0x3f407f86e50542) (w 0xdc0ac808f013e 0x26c2908a228137 0x197c07e82a1053a 0x27c07f86e5072a)) (q (w 0xc5c01b808f02b2 0x564047809f01fa 0xb4462409b806e 0x57401b81590136) (w 0x2d0c18c402d806a 0x5740ac82ef02d6 0xd401b8069145a 0x107c00c87f880d3)))))))) (q (q (q (q (q (q (w 0xa8448c8049020a 0xb405c81590866 0x6601a815d006e 0xb601b80d9011d) (w 0x19ba01bc4ff17c5 0xb412182f7027a 0xbe433080690d6a 0x1ac40f38612805b)) (q (w 0x195401b82f5005a 0xd435c856305ee 0x2f8c00c80690d6a 0x2243d388b88033) (w 0x6617d8018805b 0x70201ac43317ad 0x142c3a2803783de 0x702024c0190d22))) (q (q (w 0x142c02480e90bee 0xbfc34881430e8a 0x1d4041803502a6 0xc0433080dd0032) (w 0xd041f981c0806b 0x640f786910a16 0x10cc3a281c08093 0x45c0f78049083e)) (q (w 0x6434881430a16 0x55c17f83010cc2 0x56406e80351352 0xe9c05381688093) (w 0x37401a804902ae 0xfcc033406982b2 0x2741c980948113 0xe3c1cb8096811f)))) (q (q (q (w 0x12401480690dca 0x55a01ac159006a 0x2fe2024c1590aa2 0xd400c804900ea) (w 0x12606e83410842 0x244a034c32f0d49 0x1a4359409b916a 0xf3c08481531352)) (q (w 0xd04210832b0486 0xb2034c04901ba 0x55c18080750106 0x140ac804900d2) (w 0xbac109402d81ba 0x182016c0dd005a 0xd400c8167022e 0x2bdc17f83f302ae))) (q (q (w 0x198406e80751352 0x2fe401681590602 0x1e22016c019006a 0x16419181890672) (w 0x564442403580b6 0x58c01680190e1e 0x58a024c02d0032 0xd2034c02d0032)) (q (w 0xe9c08280ff017e 0x1a406c870f0052 0xb400c81590092 0xd601680190d86) (w 0x1e40038057117d 0x16c0ac8029012e 0x6438786c30dca 0x640b1802d006a))))) (q (q (q (q (w 0x643874035805a 0x58a034c02d0093 0xb400c80690052 0x21ac02b83228053) (w 0x2fc37980070da2 0xa40ac80d901fe 0xb438786c302c6 0x19a014c0350032)) (q (w 0x197c01a402d8dfe 0x6443740298052 0x15e06d8126806b 0xd402b80290015) (w 0x1d62b4827080d3 0x10406b80e90d22 0x11a041c3010cc2 0x104180866115de))) (q (q (w 0x1bac1b08096813f 0x1184483847f0b4a 0x27c05680e508ba 0x20c5fc8071009e) (w 0xd40ac801900d2 0x55c038800a80d3 0x1a40b3814301ae 0x56402b80290032)) (q (w 0xa401a8799006a 0x1a61be806680af 0x198403d86910a16 0x4c40b381430602) (w 0x28c2041c0570032 0x1d8446188690de6 0xc04330808306fa 0x2cc00c81670286)))) (q (q (q (w 0x2a041c0570262 0x1a44285802900d2 0x640b383010cc2 0x35c0a1808302e2) (w 0x14a034c01902ce 0x55c0848057055a 0x35c0a1806900e2 0x18fc167815902ce)) (q (w 0x14e00c866f0d02 0xb3c02982ad0e95 0x55c08486810c7e 0x50c06b806900e2) (w 0x640ac81670cde 0x21ec5dd89e680a7 0x13fc34886b10d6a 0x2a034c50b0a12))) (q (q (w 0x20e4f3807182de 0x20c1bd87f30111 0x1984034802900f6 0x22e2041c0530602) (w 0x1984034809f808e 0x14c02b80830602 0x11c133874c80d3 0x14c18080690ee2)) (q (w 0x20e153866080d3 0x1ec014812500e1 0x1ee3ff832280e3 0x1c4348850b07b9) (w 0x14c180866100ae 0x27e577809e80e3 0x55404f843f0661 0xc04330807101ae)))))) (q (q (q (q (q (w 0x14c02b815900d2 0x1c608a8bc280d3 0xf9422480e70dc9 0x214c41280ed0676) (w 0x2fe401487cf0d62 0x55c03186610032 0x184c10d800b0226 0xc0433080290d02)) (q (w 0x645fc80d700e2 0x1d4330407182b2 0x1c445c86910602 0x14e02b805300d2) (w 0x14c1a888c50d85 0xfe41e240698032 0x1a4427e84190d6a 0x14c387865f00d2))) (q (q (w 0xf6420c40718032 0x15c0a84075808e 0x1d4034865f0832 0x1a432f86c300e2) (w 0x107a038c01900a6 0x1a432f807101a6 0x1a600c805302c6 0x15b4038c1e90d69)) (q (w 0xf0c37280ed0d62 0x640b1870f077a 0x1982034c06900a6 0x142435a8025804a) (w 0xf9420d407589f6 0x12403a8066813f 0x14c35886b90abe 0x1ac428383908093)))) (q (q (q (w 0x75203ac0490d22 0x1d445c40a781a6 0x27e2024c0570092 0x1b0c0b18159172a) (w 0x34c04f40758e1e 0xa445c80750016 0x1d600c81630866 0x6436180e11189)) (q (w 0x141c023409f80ea 0x1b0c03a809f0d22 0x1a402b80190d62 0x2312023c04900a6) (w 0x15c36188b90a26 0x14c02380ed0032 0x6409f86c2808f 0x14c0b18053008e))) (q (q (w 0x118c0b340478032 0x126023801903de 0x7bc014879901d1 0x1b3c02480d7008e) (w 0xd40f74049808e 0x2caa01ac0470092 0x2c01885a5008a 0x131c41d8373120e)) (q (w 0xa40ac81210656 0x6438786c302c6 0xda445c4031806a 0x46405c80b6808f) (w 0xd4014800b07c2 0x12600c86c302c6 0x643878031008d 0x6436184650092))))) (q (q (q (q (w 0x13411488b8808f 0x47401880090052 0xd43878049009e 0x512026c0190d86) (w 0x22e2029c0bd05ba 0x6c447b80bf0de6 0x624017803d012e 0x14c01881cb0086)) (q (w 0x12408e870f009e 0xd400c81630d86 0x2fc47b403d82b2 0x2540ec81b10de6) (w 0xfa021c02f012e 0x69445c80bf0fee 0x10c0c482e1028a 0x14c01e804d008a))) (q (q (w 0x12408e804f008e 0x58c01a81590062 0xc600c870f0d86 0x72c01ec2630591) (w 0xb84204800b023a 0xa40ac818700b2 0x1c3c3618163006a 0xf201fc0310032)) (q (w 0xb940ac803500a6 0x1b0c08e80090062 0x2601a801902c6 0x162c28283150061) (w 0x73c0e986610d66 0x2601880350012 0xbc24381b11259 0x34c05c80530312)))) (w 0x564004800b0232 0x1b0c0b180350052 0x2601f80190e1e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,128654806835287),(1,224851335921670),(4,118208104333345),(7,88860401632674591468273704),(10,118205755318287),(11,8892371093803142553798),(12,14429986849),(15,72846340893923491622494343),(16,1058472920454586482),(17,64987621918987124745617555),(18,132505043869742),(20,14429511713),(21,614090802635648786482554331168),(22,1053962172055339118),(25,9187428918740993122419),(26,14429929505),(27,981890284366250094),(30,56826413414912540334506099),(31,118209111113761),(32,14698537099),(37,14161666199),(40,136903627546777),(41,56523960509000859153277068),(42,1085485721588998279),(46,1040449725315358862),(47,16174530593),(48,119859250643054),(50,128650981564526),(51,8188248174),(56,131949583581287),(57,1085496716705767610),(59,62870636662092568835793031),(61,968390482211733654),(63,531487980498632723),(65,95665699864679),(66,8006855318471955243054),(68,15436038254),(69,1085491768768553075),(70,117658348617879),(71,7563957791725995540616),(73,65288783350142316842197135),(76,1121528812796502220),(77,1121515618656813170),(81,14563926135),(82,963857191810539654),(83,8486470661086244921458),(85,119854687174715),(86,1017933926738903154),(88,16711630971),(90,74962256118040382444666910),(96,1974445),(102,97863179329587),(106,549504033309073455),(112,9187460451637516640371),(116,986406526230118514),(117,1116998266543030303),(118,127008090284239),(119,1121514518406955189),(121,1121523315238363340),(122,1121528813870309583),(129,127008157278374),(133,136903291977842),(134,131949583581231),(135,15704416366),(143,132506922229809),(145,15704932475),(148,986406529451647123),(149,136354072518766),(150,837756402579759239),(151,75264524574545525981036622),(153,1080977168454828079),(154,8671010164368804790386),(155,2474728826676348497582946217353242),(156,9187564045975429071022),(157,16643973235),(164,1040450824827379878),(165,1053909940689109014),(166,75264487744112172197150889),(167,1794076),(168,981901281160970386),(173,1117010919181975702),(177,105563720712225),(178,4538191806897808728081),(179,105563586494497),(182,72846267097939997529555142),(185,86871888519201),(186,1117019165787373678),(187,1085496710933258272),(188,128655411011707),(189,1085496718316494962),(190,304560755936689072120994717718),(192,1085494517749563561),(198,968390482009923719),(201,1121523315976298665),(203,1040455772629491847),(205,126456253759655),(206,136905372663886),(208,977394932284088435),(211,2434168960136523942336522487201836),(212,1121513968651141234),(217,132506923171997),(220,128655343665199),(221,105563317993519),(224,105561304514670),(226,15705358447),(228,1121528813870317737),(232,4766938253467168992095462935642168),(235,1085496716839944380),(237,47834259308575),(240,8522949771336083767318),(242,14630674542),(245,120410952876146),(246,1080990365077422198),(247,14631256187),(248,10994750418568285085706),(249,35737349382169),(259,119859250684024),(260,75264487744112722690883698),(262,8892371099301170503857),(263,8892389116448593272946),(265,1040449721489907826),(267,1080992568865407091),(268,1747432393037717551),(271,9187564045424532250829),(274,508942495779127313),(275,8892389116448727556303),(277,1085496718316462287),(278,1085496718316134569),(282,8892389116448459055227),(283,4169459615997977174063),(285,71032730740493125799075890),(286,1085494517749325969),(289,1058472920454709362),(291,8892371093803142602953),(292,8671010155020405497970),(297,8671010170958089216059),(298,8560329705974331482318),(299,71032915284523648158122098),(301,102816485367922),(302,102816350888050),(306,614090803631881119930512515220),(307,1121514519010951282),(312,67078128787503),(313,8188182615),(314,1117005970171084857),(315,7969808679346279465096),(317,1058466323385409650),(318,35969712453515984150724639),(330,7969961829223145652376),(337,66196437179736700558172294),(339,67078128984111),(340,71032730817081811550978186),(342,63225945612314),(346,508942496047759407),(347,127008023109834),(348,596758434082292666471253663758),(352,136904970092658),(353,67078129066063),(361,74962256293718162717466831),(363,8043708259925788049435),(364,4538444040916359905302),(365,549504031027224607),(387,1121528812326559913),(388,8855473088856184504367),(389,35738154893344),(390,35738154827808),(391,35737886392352),(394,8188223598),(397,463918594133450783),(403,9150666050922531528751),(405,120410953375858),(406,508942495175147545),(414,1080990362594361391),(418,1085497266461343889),(419,69521130730605173451858054),(420,1017931725836279922),(421,136905640812658),(422,75264524642103368145567896),(428,35667407148580689433329686),(430,69520835398024365252861967),(433,614090803521092520713786875935),(434,4058752127208774098982),(437,134155586650226),(438,65893541236689433545670715),(440,644075223007969318),(442,127008760782983),(444,1080983771161682010),(447,1117024664419827828),(449,972895731106128019),(450,1085496717980942542),(451,134155586912370),(452,544992185599516697),(453,4464643553819619483673),(454,64878904459323),(456,1117019159613300846),(460,1121498023584923801),(462,2474746159045824335052068446486550),(463,75264635322574959376261330),(465,129208120270962),(466,355825057190502431),(469,918844285683703957),(471,8855491084562996314142),(472,71032730740470035249758256),(474,4353949563185317330975),(475,1053928082295873564),(476,131955220938833),(482,132505379938449),(484,1080990366084350096),(485,8080642293117458972786),(489,1117024661869035577),(490,75264635318065312367788238),(493,1053968764561678383),(496,842271545871089778),(498,118211661160562),(499,120410684416114),(500,1121508469750571122),(502,1058466322848489614),(505,1884279),(507,1080899648455303200),(510,1035892789239734294),(512,113813212414094),(517,531473140380483606),(518,531473140380385302),(519,531472590289027094),(538,136903761952921),(540,136354006221005),(542,136354006220952),(544,9150553451042148909206),(547,67078129066091),(548,15705333875),(549,549489187821445149),(551,124808731189362),(554,75264635367604908268863694),(565,1121528264315601077),(566,9187537022175688433817),(570,16712114290),(572,16443416690),(574,545000433883217976),(576,15436898419),(577,545000433077911608),(580,119311374549144),(582,468430991934480431),(583,545000433883349048),(585,128657491148910),(591,8523413693231168536710),(594,1085492317383893107),(602,1121528810313162866),(612,66524816048160),(613,124259512524914),(614,8043753311868605218931),(615,124259244089458),(619,15168348274),(622,927828394320977935),(625,67078129016879),(628,8523364152535823220878),(633,14363025563),(635,64987289796530653948436616),(646,16175014064),(647,124259109585010),(649,8523377665534265466995),(650,56628070441002),(652,94015156781103),(664,508942495175229454),(668,74962256311735308865028210),(669,124259378307186),(673,1121520564580032626),(676,614076293754570188337744969758),(677,292766414593564689),(678,69823472938063306794721394),(679,136355884990579),(681,64878568759355),(684,1058472920589344882),(685,136904365719666),(686,986407080079450226),(690,114363102503110),(696,113260301246479),(698,1099002568590942322),(699,1117025211356913779),(700,136905036890226),(701,124256962101362),(702,1117022462577901683),(703,986406530055569587),(708,67078129041473),(709,15704481907),(710,14630740083),(713,128655411290235),(716,16712081601),(720,136904768422002),(721,1121511768487010418),(722,986406529921523826),(726,8080637785666051260531),(728,1040455773166624934),(730,1053968764830138415),(732,549505682912428097),(733,124257364779122),(736,62265288029301453409869856),(737,222652312666118),(739,8855364983772758269967),(740,216057524879400),(741,1116998273187676192),(742,162181455118376),(743,164380478373928),(744,136903694680178),(745,8634112174265387573287),(749,1080990367291924544),(750,8855473096552094556231),(751,463924643528040495),(752,66524815966246),(753,136904970133618),(754,508942495175229478),(757,9039972078437486870642),(759,292766415130451997),(761,302093036992754342868520484886),(762,13758324851),(764,950324398467506198),(765,71335294236808805858263178),(767,1080992565912526906),(769,1116998273186873401),(771,1080969473349263407),(773,131956832059503),(774,4169459592354651750414),(775,1085481323139809415),(781,9150670557278186832060),(786,117658348617751),(787,136903694557298),(793,1058472916428152946),(797,86867257524274),(807,132506722181320),(808,1040451375120121970),(815,1777873),(817,131956831797359),(818,131957100232815),(836,1121528814138654798),(838,1117010369157455950),(842,131957100494959),(844,1117005965272440910),(847,15436791927),(848,292764765259030545),(854,8855365002462174257199),(859,1121515066619011186),(861,7600923335263932358715),(863,136354877857907),(865,105563720744993),(869,114363102060679),(871,12483256435),(872,118210990121095),(873,118211795632242),(874,74962293205220706565341299),(875,47832514314271),(876,136354877808745),(877,981902925864427635),(878,6420237140058287759494),(879,102260688543771),(882,119311441690777),(883,531460492708012057),(884,1121525511442636914),(885,69823546729544850863652978),(887,119311240405195),(889,116562259992721),(892,544997681681260576),(893,8855301932278463569979),(894,1040450275608043655),(895,128657491705979),(897,131957100691567),(898,972895727683526770),(899,16644751479),(900,16644882551),(902,65289410557456870878118033),(903,105563720646689),(904,136904365981810),(905,132506923434153),(907,1085496716839846064),(908,8855274911783164182555),(911,132506923630800),(912,1040449725315334286),(913,1121523864993988761),(914,136904768684146),(915,132506923581642),(921,136353267245134),(922,117660630048832),(923,1794248),(924,1121530462063755417),(925,16643530809),(926,16644571193),(927,1080990361922691111),(929,1121515066552057970),(930,2031735),(932,1058473471284396146),(934,16643997806),(935,132506923270320),(936,1085494518420791410),(937,8892371094353368219762),(938,945869731537051763),(939,1080992564033478686),(941,8486340029205837258813),(942,927847083804196911),(943,71032435475475663296454746),(946,531460493513318425),(947,98414411391014),(948,8486340030308973068315),(951,15704383535),(952,15704899695),(955,66526292262937),(956,1040445877024596103),(958,136352328261805),(959,7084382987553988771984),(961,1085496718316085297),(965,4058765613814977445902),(966,15435423783),(967,2231216100804283317140165992005638),(968,531455544905687065),(969,1117021363334103097),(971,73753072219680453824766066),(973,531460492707962902),(974,98414209990678),(976,1058472920589369458),(977,136349642924089),(978,119854687215726),(980,132505379938511),(984,8892393606303452627088),(986,7600923336362504347663),(987,66524815949856),(988,132506923581610),(989,981886981603074105),(990,71333559882538869542633522),(992,986403230916870298),(993,569517103203547645478492061760),(994,63225878478886),(998,508932599234945041),(999,56628070440974),(1002,531487981908197398),(1003,83021047201830),(1006,136354877882478),(1009,1053968770467315830),(1011,1035933475599663168),(1012,1058466323049865370),(1013,1080969471873433647),(1014,136352327991353),(1021,16174235758),(1023,118211594494102),(1024,8486470663288824971398),(1025,9150670557827942711496),(1027,132505178595344),(1028,16107036719),(1031,517972787999858735),(1032,1085496718383448252),(1033,1040449725651321031),(1034,75264155635160452833616006),(1035,941366125936386095),(1036,136354006147224),(1037,936862535235526801),(1039,1116954834357313568),(1042,8523413693780991524998),(1044,1058470171944542378),(1046,128650780237934),(1047,67078129066031),(1049,1058466322915647686),(1050,1302574),(1051,136354073264247),(1052,277330306866150151540777033775),(1054,127007620407462),(1056,544971293066723360),(1057,1531950),(1060,9150666051479267647654),(1061,1121528813870252208),(1065,1040449725517127830),(1067,1121528813870317781),(1068,129207784661197),(1069,129207784562893),(1070,136901680873582),(1071,1794261),(1073,72846488431799445993488416),(1075,136355549880457),(1079,120409409437729),(1081,549489187821674527),(1086,15705260155),(1088,1121530463808970968),(1089,4501415413990170116127),(1091,8671005660219488985293),(1092,1974391),(1095,544983388030124063),(1096,1058466323049701515),(1097,1044962122311016622),(1101,1121528814205984976),(1102,8523413693780991525032),(1103,1121515068162900152),(1104,136902889349273),(1106,70730683825120790760251596),(1107,8634058125577939419334),(1110,1117019161626337327),(1111,508942495779250208),(1112,127006882013353),(1114,136902956515442),(1116,119861197521010),(1119,118211594018951),(1122,1638557),(1126,1085494518957662409),(1129,132506990485703),(1141,101710664450079),(1144,127008761258150),(1146,8634098664021563957402),(1149,1085496717242679497),(1150,132506923507913),(1153,1085487371528036553),(1155,14698479773),(1157,1044962122310992040),(1159,1085496717980852429),(1161,136903762043084),(1162,1121523315976560841),(1163,1581086),(1168,7084346957107501006992),(1170,136903896277207),(1172,136904835915995),(1177,1044962122311327951),(1178,8486479672687237652682),(1179,136903896277145),(1180,1058470171474780360),(1183,8892389103803269775531),(1188,1058466322848104590),(1194,35365286590329650881658929),(1199,1058460275534569670),(1201,132506923507916),(1204,614091105900292572029304602831),(1207,132506923376816),(1209,1040445326933483655),(1213,1040449725315375251),(1215,1121523315305160857),(1225,136905574121681),(1227,83021047201842),(1229,132505849700559),(1231,8375353294700285845542),(1237,4058639506978097152031),(1238,508942496047685664),(1242,981904030141407378),(1243,1044962122311000233),(1249,517967839324987451),(1250,1040451924674601159),(1251,9150666051479267508390),(1253,1017933926738837618),(1254,8707921672960638042284),(1257,1044962121573064870),(1259,119861130453138),(1264,128107534688406),(1266,129207784399021),(1268,1040455772025503878),(1269,129207784300717),(1270,132506923630768),(1272,968387732693991562),(1278,7969961829221736317074),(1286,1121528814205984944),(1288,136905036882101),(1291,134156593750204),(1292,36876591447815424607707186),(1295,9187460452737296728210),(1298,129206509478058),(1305,129206643695786),(1306,4501298320399858393117),(1310,119311374590104),(1320,136903225057464),(1321,1058466323519627465),(1322,1035941169227751463),(1324,12953559208),(1327,128658296397871),(1329,9187564043226314031272),(1330,4058499894839288782865),(1334,128655343706227),(1337,63225878478870),(1340,1117019159478525991),(1345,47832514215967),(1352,113252852031503),(1353,355810761995763743),(1355,8892389092256384262289),(1356,128656685785135),(1360,1058466323519627468),(1362,896281202871910422),(1363,8523413693231168536719),(1365,1058466322915647623),(1367,1085496716705767594),(1369,1085496717511073962),(1372,213857092165642),(1373,1085496718316142761),(1376,4538430500427643944982),(1377,136903761567897),(1381,132506923524272),(1382,1121531013564604623),(1384,1085497268071874717),(1385,116010960453811),(1386,132506923434160),(1388,8670987648569691291822),(1390,1085497268072161425),(1394,1085497268071800977),(1396,1085494517682217105),(1397,98412129615903),(1399,13825335343),(1401,517961789863297055),(1404,1121530461996646552),(1406,136903694655641),(1409,517963990832963615),(1410,12685107368),(1414,131955220668463),(1417,1085496718316085393),(1420,1121528813870317752),(1433,1121530463137374361),(1438,3948013091778883608607),(1439,864793391291850816),(1445,1117021365079072888),(1450,1085496718316282025),(1453,8892389113697733558444),(1458,1058470170803527819),(1463,355810761995796494),(1464,15436726383),(1465,1053968769125048378),(1469,1035947773545898086),(1472,16108011631),(1476,15704481851),(1477,15704998011),(1487,1080983769819603056),(1489,136354139668508),(1490,120410953367702),(1491,1053968769527701568),(1492,9150670554528199868616),(1494,8892389113697934983342),(1495,132506923524303),(1498,1085496717980950683),(1501,1085496716705276043),(1511,8671010166567827783815),(1515,118761685377159),(1520,1035941176878686272),(1521,1581102),(1526,15705161839)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc8c0c482590045 0x34c05c870d005e 0x2c37284f70232 0xfc004804f00b6) (w 0x5640b186c30e1e 0xbfc01a80290032 0x6d40474009806a 0x8e17c80828033)) (q (w 0x27c2014c2f70dfd 0x10420d841f07c6 0xc64948724805f 0x177c143824b0199) (w 0x81c0334035831e 0x10e1d18384807f 0x19a022c8af0d91 0x2042023c2930296))) (q (q (w 0x1b7c352404991fa 0x1b0428086c6809b 0x1abc14885ee809f 0x17fc03340578c7a) (w 0x16e1db864480b3 0x3a034c2730d39 0xc2f6400f8b9a 0x10c016400388f6)) (q (w 0x614120402d8736 0x1d3c50b8ae50a9e 0x62203ac4e50aee 0xbc4179830d0f06) (w 0x20da041c0750596 0xc941d2408f8736 0x23c095802c812b 0x140c0bb8672805b)))) (q (q (q (w 0x144a047c6690cf2 0x1a7431f88c50862 0xe2c12982cf0c52 0x16bc1cd8385055a) (w 0x1a041cd8bed0222 0x23e016808f0d72 0xf4408880cf0739 0x23c004869d0cde)) (q (w 0x23e01685af0b56 0xb4047804317d9 0x90c34e402d8736 0x1aba047c0c3019e) (w 0xb4352409782ee 0x19ec0bb869a805b 0x2ce2c68872813f 0x6cc03a820b15a1))) (q (q (w 0x2334462407589ca 0x1aec34e80750892 0x94415686d70596 0x51c33582d704ea) (w 0x5dc33c4075805a 0x2ca05cc669016f 0x8ac34e80b907a2 0x83428640b380ea)) (q (w 0x4da05dc44901da 0xf4408886c704a2 0x944148863a817b 0x2f43408147017f) (w 0x2cc33780bb0d3a 0x1d6095858d00ea 0x1a342a940b39172 0x2ce016866b0166))))) (q (q (q (q (w 0x148a05dc73300cd 0x231410a84ab107a 0xa1431c818b061e 0x22e434e80cf0bde) (w 0x19ac05985af04ea 0x1d603a802d0cf6 0x23143d48903048d 0x159445340b388ca)) (q (w 0x1d405985ca817b 0x1a3c059805680eb 0x1d433f866d005a 0xb40a3805e805b) (w 0x15e2718684805b 0x4ec33582c30ce9 0x1ad427e855280eb 0x163401680750d22))) (q (q (w 0xde403340758276 0x1634016813b00ea 0x2ce01686b480eb 0x31e09d85530cdd) (w 0x33614882250c25 0x34e39080c30fa9 0xa4406980bf0d39 0x19bc35c80cd00fa)) (q (w 0x2cc06384ff0cc2 0x1a9409d8075028e 0x19bc39e8af280eb 0x1a0403a80090d3a) (w 0x1bfc04781e080eb 0x19e430182c3017f 0x1d1427e855300ea 0x19a063c6910166)))) (q (q (q (w 0xde43578291017e 0x1d40168745018e 0x31e16980ec817f 0x1b5c0c5824b03a1) (w 0x1a741d1808f050a 0xe8c35c80c70e76 0x1d1405f8075005a 0x1d14016805880eb)) (q (w 0x154a016c0750dfe 0x1d1405986b309f2 0x1a04352802d00ea 0x23c41d58264805b) (w 0x1663d083a30e92 0x1d635a84470d65 0x2ce2728add0e6d 0x5dc30c854b1745))) (q (q (w 0x1ec410a80b7017f 0x31e016845f09ca 0x31a066c5c30bb1 0x1622059c02d0166) (w 0x118c38c40c789fa 0x118c37d40d3828e 0xb0c01680d3055a 0x19bc2c780b30276)) (q (w 0x35e2c7882e81a7 0x88411182cd001d 0x9d4128830f0992 0x1a5c34d869901ae) (w 0x19bc059848501a6 0x23c0f080c6801f 0x2cc35a87450e7a 0x3e348800f0d72)))))) (q (q (q (q (q (w 0x1cf415b8af30d39 0xb400783770cde 0xf9c31987e88167 0xe8c56c81970016) (w 0xb400780410166 0x2ce138867a801f 0x132a007c00f0d01 0xf041d640d38746)) (q (w 0x36e48380d78666 0x3c0a3886f0059 0x3760a3886e801f 0xcdc2d28753002d) (w 0x265a071c73708b6 0x39609182130496 0x5a073c0e90d39 0x53a00bc333077e))) (q (q (w 0x1cf4337802d0bde 0x111c343402d8d02 0x1afc3f140f18d0a 0x2fa07bc58b005a) (w 0x1b5456582150462 0x2dc0168481070a 0x3e635f882c817f 0x220a05fc0bf01ed)) (q (w 0xddc2c687b9037e 0x3de12884810e4e 0x1c9c1bb80b9012e 0x25e05f802d0902) (w 0xb433c8b7300c9 0x7142a94065812e 0x25c01686bf0d4a 0x13c03340b980ca)))) (q (q (q (w 0x13e2c5802d0d7e 0xba07cc02d01f1 0xa0c31680c30dca 0x944579869d0716) (w 0x118c3ad402f8522 0x1da207dc501055a 0xbc28080fb08c6 0xb435f814701f2)) (q (w 0x19405c804f08be 0x19a017c0bf012e 0xb435f804f8d9e 0xbe017802d1702) (w 0xbc0168b3f0721 0xddc07b867e80cb 0x1945f08ba70e4e 0xbc334802d0902))) (q (q (w 0x1942ed806680cb 0xb40178b3f0d7e 0x1961b383a4805f 0x25e06180cf01cd) (w 0x2e623f84cf12d1 0x139438f83551005 0x39e01687dc817f 0xfd41668955173d)) (q (w 0x120c2648177091e 0x16a418782150ebe 0x1eec2ca82070dfe 0x19bc073802d16f6) (w 0x2b0418540f7805e 0x23ec40140f98b52 0x183c5d440fb89ca 0x3f61c3800b08f2))))) (q (q (q (q (w 0x3ea07fc73d01f1 0x33c34e41018796 0x19ba088c0c303d6 0xa440f580c301f2) (w 0x3fc33740f98d72 0x39c07c869d019e 0x2e92017c02f01ee 0x47c18740e78186)) (q (w 0x5dc0e240f78616 0x2e0207cc02d005e 0x1ae407c802f005a 0x3e61958100805f) (w 0x1cdc4cd88d302d9 0x3fe1bb827b09ca 0x206a017c02f0d01 0x1f404e8077068e))) (q (q (w 0x2dc433082310786 0x5d203bc5091702 0xbc0f7802d0012 0x58c387807700fb) (w 0x56401681470d62 0x53a03bc02f0012 0x1de017807702be 0x1f603e80dd005d)) (q (w 0x2f8428480250e1d 0x1dc341807d0bb6 0x960a3802d005e 0x1c7c4c985550789) (w 0x8f41188a62805f 0x10ac42b40779096 0x12a403b83c504aa 0x1f6081864e80ef)))) (q (q (q (w 0x2761a5829b0b05 0x9405885690b11 0x406111830e81bb 0x40e05888b900d1) (w 0x40a080c28d0201 0xc206ec02501ba 0x10bc3754113924a 0x1d3a08ac31d063e)) (q (w 0x2eb43dc8b5b03c6 0x11d44928454822f 0x24941ea411d8656 0x1da08fc32b08ea) (w 0x1de254802f0892 0x7940308103106d 0x40e2b4804e80c3 0x106c20f83d71025))) (q (q (w 0x19843a28270824b 0x1a74081821305f2 0x84c05d80c3019e 0x40c06180cf0d3a) (w 0x19843a282da8177 0xacc143412785f2 0x4c62d4812b840a 0x127c19180050551)) (q (w 0x2b4098818b11e2 0x19845c583a301a6 0xbe4330806f0cde 0x2ec0308103024e) (w 0x49e0ca81888177 0x1a7205dc0bb0d21 0x2c4033856f0226 0x18608180bb00c2))))))) (q (q (q (q (q (q (w 0x2ee076842b09d1 0x2e2a098c2f904ad 0x18417c806704ae 0x2ac09bc7450206) (w 0x14e2055c66f0e0e 0x3b401482350ab2 0x4dc05580670676 0xa63a280610206)) (q (w 0x2ae01480b104e5 0x2ec42988bf0545 0x454079832b0866 0x51c055869d01da) (w 0x2ae014810300c2 0x45601480b100d1 0x198459e827f0f15 0x4d209bc6b305f2))) (q (q (w 0x4dc352413b85f2 0x3cc200806310ba 0x45409d80ab0676 0x19bc03081030052) (w 0x4241e787e88053 0x7f423b82bb0a6e 0x16bc2d5866115b2 0x2ae17c877080c3)) (q (w 0xb442e441158052 0x46c2ea82ad0c7e 0x4422c81910212 0x33c205840d079e) (w 0x94436b83b50346 0x11dc11d84588023 0x16ac29a8533079e 0x42084c3770b5e)))) (q (q (q (w 0x10435c800b0ae6 0x42412886d704d6 0xed403081f712e6 0xddc12885af090a) (w 0x4634e8029022a 0xa400881310155 0xbe444e40118cde 0x11242d88933035e)) (q (w 0x28cc55040618022 0x19843e686b48213 0x6344b982270c26 0x25ec08481bf0016) (w 0x294c1ff88330f82 0xcec020806106ee 0x2aa030c01101da 0x4403080ad0746))) (q (q (w 0x13f435a40118052 0x2bbc5f140618d22 0x4600880ab8052 0x1e82056c6e50249) (w 0x29643de41098872 0x2024330411588ee 0x1b52092c0290237 0x16ac2728b55022a)) (q (w 0x49412887710b5e 0xa208ac66f0052 0x92c2f941258ee2 0x243c00b83230a1e) (w 0x23c107804d0cde 0x45408d81250746 0xa42d785ab0cc2 0x4605582f90022))))) (q (q (q (q (w 0x166401482f90235 0x2403440118022 0x13623181728053 0x2e2c00887030111) (w 0xbe4331808880d3 0x9ec40040898022 0xcac3ff8907025a 0x30c0088147012e)) (q (w 0x163c0f780cf0d3a 0xa047c0690112 0x122c036806b049e 0x1e3436c812b050e) (w 0x163c2d486b10d6a 0x198403484c3011e 0x2c400882f90cc6 0xfcc01140038112))) (q (q (w 0x4aa011c0110d62 0x19843c685710222 0x51c0f780ff05f2 0x163c2d485ab0022) (w 0x19bc00180231716 0xe3c3284003922e 0x4607980ed124a 0x2ea011c3e30705)) (q (w 0x2b4c388406981c2 0x97c1b540898ab6 0x21e0fb8086811f 0x902055c1f70db9) (w 0x7dc18140bb83ee 0x446108866081c3 0x198208ac1f70cc5 0x7dc33240818102)))) (q (q (q (w 0x4960fb819a8237 0x242a095c1f70efd 0x7dc4f4412d83ee 0x4de0fb88248263) (w 0x273209dc1f714c5 0x7dc36a413d83ee 0x5060fb8ad8827f 0x198208bc1f7022d)) (q (w 0x7dc49041438326 0x52e4f58660828b 0x4e20a7c9b70cc1 0x7dc44e413983ee) (w 0x5560fb889282a7 0xf2209ac1f70269 0x7dc2fd415783ee 0x57e116866082bb))) (q (q (w 0x1a72041c1f70105 0x267c0a041618012 0x5ae417865a82d3 0x19520b6c4af113d) (w 0x20d20b7c003004a 0x7b20a0c4810282 0x5042c6816f07e6 0xfcc027414182de)) (q (w 0x20d2027c1410c16 0x5bc0278481027e 0x4fe41a816e809f 0x7ba0a0c0030d01) (w 0x1e3436c806702d2 0x4fc08a86b10d6a 0x22bc09f416987e6 0x118c37d84c882df)))))) (q (q (q (q (q (w 0xc0b78675173e 0x4fc0a083270522 0x1a4436c848c82df 0x5bc0b086b10d6a) (w 0x5a635c813f02d2 0x3e419583c501f5 0x5be2ef869c81f3 0x1a4207cc45b01f1)) (q (w 0x5a20b8c6b10bbe 0xfa0b9c14102ee 0x3e40b7403f81fe 0xfc34d82a7040e) (w 0xfcc0b986c10a12 0x4fc08b8477009e 0x2fc1d9403f82d2 0x1ac42848036817f))) (q (q (w 0x13c1f9800301fe 0x11dc0b88169027e 0x5840b4813f022e 0x22bc5cf4037807e) (w 0x13e0a68188807f 0x3fe37486b70e85 0x5361f9885d006d 0x221a08fc11f1171)) (q (w 0x2e040a64169871e 0x1c603886b082df 0x33207fcac301fd 0x340ee81c70142) (w 0x1f1414082850076 0xad40c787cf0a2a 0x1cc344400d843a 0xde1cd803702de)))) (q (q (q (w 0xde01b8b710299 0x3c01dc8350ca9 0x1972039c003006e 0x33632680a182ee) (w 0x19e433486f90ce9 0x19bc404838c829b 0x1d320b7c0730e8a 0xdb20b8c003167e)) (q (w 0x19a408b8477175e 0x1d74115869d0006 0xdc0b7807302e2 0xe3405b41718006) (w 0x2de0b8816f0e8a 0x2ebc34e89c30d5d 0x11dc0bb869b0456 0x142c3378171022e))) (q (q (w 0xdc039816f016e 0x5c62c7874c816f 0x1a445d782530d49 0x1cc08b81710a16) (w 0x5bc05b866f02c2 0xc0a640b7806e 0x2dc1d18073022e 0xac4420414d806e)) (q (w 0x23c40c580670bc2 0x1d1406988590646 0x53401b80b70746 0x19a069c1410522) (w 0x50414880d3007e 0x1cc1d181170e8a 0x202435c8037016e 0x2dc03983a3022e))))) (q (q (q (q (w 0x6b4096403f806e 0x34e1d188670e92 0x9dc3be81ab0311 0x62c3eb812d820a) (w 0xfc0ac80030e8a 0x1cc1d1811701a6 0x23a0a6c037016e 0x41409e80d10bd6)) (q (w 0x271c42481850306 0xc0078655029a 0x45c069803f02b2 0xdc05b80730746) (w 0x19c23181ee801f 0x1d14148800f02ce 0xe8c08b88090006 0xfc004810900e6))) (q (q (w 0x1ae40a080b7006e 0x155424884cc801f 0xfe21987390e46 0x216c2118b0306f1) (w 0x1ce00788a115fa 0x23e2b4885d001d 0x2de21a816d0b0d 0xccc1f681110939)) (q (w 0x31c3488737095e 0xdc07085690162 0x1ad40018681001e 0x1a740398066818f) (w 0x50c0a5818900a2 0x18a401b800f0162 0x94400186810eca 0x182028c5690cde)))) (q (q (q (w 0xdc047843301da 0x1a043b28629001e 0x15a433782510006 0x18450c869c80c3) (w 0x31c352805108ee 0x2c4337865504a2 0xc00780e10ad2 0x6242ab899280a3)) (q (w 0x12a4060815f0e3e 0x3c00180e100a2 0xc3f54051806e 0x14441a85690162) (w 0xfc0dd4061801e 0x57422f80050686 0x22c437789630092 0x15545668b1914a2))) (q (q (w 0xbc4c9812b0176 0x30427289ed0e3e 0x20d403084a9022e 0xdc007800300a2) (w 0x1e00385ac800b 0x10d458c897f0731 0xfe27081a6805f 0x1401b85e3001d)) (q (w 0x3e2198022800b 0xde0028a6d042d 0x29b42b4800301e1 0x20d43ab4049800a) (w 0x40c01b8003005a 0x231402d402d800a 0x24545368757146a 0x94401684490d2a)))))))) (q (q (q (q (q (q (q (w 0xdc02481030bfe 0x19a016c835000a 0x29b401680378236 0x11aa016c0050ad2) (w 0x142ad808904de 0x10040794049805a 0xc842a640518676 0xeba02dc0f301da)) (q (w 0xc0128745000a 0x1d140028037106a 0x9633780051712 0x1435984f910b9) (w 0xf943cb4037804a 0x204088800b13a6 0xcec07680850802 0x99c08980dd01e6))) (q (q (w 0xdc2d7856f0d3a 0xb423a80030282 0x94002804908fe 0x38201bc6b50076) (w 0x18601b8003028e 0x16c34e856f0381 0xb4058800301c2 0x46c012804908fe)) (q (w 0xe7a02dc005006e 0x99c018870502a2 0x2c403387350146 0x46c024847f08ea) (w 0x18402d8655000a 0xc0168025006e 0x1a7401888b880e7 0x1ad2040c56f0146)))) (q (q (q (w 0x1954039808101aa 0xb4058806100b6 0xdc012804908fe 0x140dc4025800a) (w 0xb609f80251112 0x9bc45a80ef0351 0xde2ad808904da 0x6ac05b89130699)) (q (w 0x4ec0aa84ef0392 0x12625484990272 0x3d402dc11d1171 0x2c43fd802480c3) (w 0x10cc3164073805a 0x29cc36b80c50d3a 0x141c0ce8b7304a2 0x11fc3588501006e))) (q (q (w 0xec012802d000a 0xea040c00514be 0x1a7422f86a91606 0xa3c3168433086a) (w 0x67421180370102 0x297c35885070a02 0x14001847f174e 0xde039802d004a)) (q (w 0x155c44083530c9d 0x12424b814f0312 0x12a406080050892 0x1f201dc025005a) (w 0xa243928a830316 0x18434e84a90b42 0xec41a865500fb 0x2060168025006e))))) (q (q (q (q (w 0x168414481fb061d 0x12d41cc40858952 0xa04064824b0c5a 0x21414480c1050a) (w 0x1a7404085050d0a 0x12a401d85a100c2 0xc03985af006e 0x1860168025000a)) (q (w 0x193a01dc03b006d 0x20d40b14073863a 0x1cc01780290ede 0xdc254803b0e4a) (w 0x30401680b100c2 0xe01280050006 0x1a22002c04b0411 0x138c32c4025843e))) (q (q (w 0xb626889348053 0x1cdc1f680d7010d 0x2aa017c04106ee 0x1a41b78a25102a) (w 0x9201bc02f01e6 0x275c38840258736 0x18615780028077 0xa034c2f70005)) (q (w 0x96c001407384b2 0x21616f80028103 0xa044c2dd0005 0x74c001408f839a) (w 0x2ae1f080028147 0xa058c1210005 0xb2400140c78232 0x34642180028193)))) (q (q (q (w 0xa06bc2ff0005 0xb1c00140dd858a 0x3be15e800281c3 0xa078c2bf0005) (w 0xb8c001410384ba 0x44e2a180028223 0xa08bca110005 0x168c00141199122)) (q (w 0x4862dd8002823b 0xa09cca970005 0x2c14001413b96ca 0x4fe4f28002827b) (w 0xa0a0c46d0005 0xd2400141438b26 0x52e0bc8002828f 0xa030c06103e1))) (q (q (w 0x14c00141298252 0xe01e800280a7 0x1c201ec0850311 0x1a720a6c5690b1a) (w 0x2a0a7c129115a 0x1a020a8c5ad0da2 0x5440aac7ed07ee 0x4a605180d10252)) (q (w 0xc9445781db0c99 0x1bcc04988330512 0x24e06889491542 0x14c20a8c7c30d39) (w 0x53c04981510ae2 0x1a742d680a9015e 0x116402683cf0252 0x116c2be832309aa)))))) (q (q (q (q (q (w 0x3c422f81bf01a2 0xcf2049c6b500d2 0x532054c0d10ad2 0xd8c32d40938126) (w 0x4a62b48308815f 0x344049814d8b16 0x2f5c003409380d2 0x3444a481a1010e)) (q (w 0x1c1dc83b0800f 0x454240857d09aa 0x28c06880930c0e 0x1e03480f108be) (w 0x185c34383d302c9 0x1a406880070cb6 0x162c2b480710126 0x1e2b480710b1a))) (q (q (w 0x1794100851506b9 0x1a43404071843a 0x24e37c80d0810f 0x24c53c8a930d35) (w 0x34410e84811052 0x1c03481290b1a 0x21c2a480d1010e 0x53435a80d100d2)) (q (w 0xdfa003c06901a2 0x128c14383650a56 0x1a0c34580cf031e 0x15a406881150c9a) (w 0x1ac439e800c8147 0x584051856901a2 0x1ac436c880e801b 0x584057800d01a2)))) (q (q (q (w 0x1e03480d1000e 0x163406883711291 0x1ed4102400d8b16 0x63c08a81bf001a) (w 0x3606880690d06 0xc8c08880330311 0x3c42f841b0006 0x33c310869d086a)) (q (w 0x163422f80c3018a 0x544088804e8007 0xa1c125852d0192 0x20a400182850512) (w 0x1934341818f001a 0x1a42b4848101a2 0x162c2c6845f000e 0x34410e85148007))) (q (q (w 0x1cdc019862a801b 0x1c42c6875503e6 0x6fc0478189001a 0x8742c58007022a) (w 0x3606880a90006 0x874548820301a1 0x34414878d01a2 0x162c2c681150902)) (q (w 0x3606880a90006 0x2a4001821d0a31 0x3e068800d0cae 0x10d426c85970b09) (w 0x22bc144828f0c3a 0x182019c0d108be 0xca027c1df0b9e 0x162c001800d001e))))) (q (q (q (q (w 0x1c24080a90b1a 0xa2c14040038d6a 0x21bc2c64007849a 0xe03480030152) (w 0x34418a85090d61 0x86455c8284801b 0x1ed413a80070f6e 0x15f2007c06b00de)) (q (w 0x12043dc84e501e2 0x8545b740338b16 0x1a2439b81bf12de 0x22c2c680d10f72) (w 0x1bc34440618b16 0x22c068803300c2 0x3432a84810b16 0x12840a040038006))) (q (q (w 0x45a019c2370c56 0x186054800309ca 0x186c0a283c710c5 0x2143dc84e50e9e) (w 0x1a0c03086c10522 0xc0c2848101a2 0x1fa030c0690152 0xa9c030406b8196)) (q (w 0x3442da856901a2 0x26ac34940618ad2 0x3443dc8baf037e 0x7cc019407f8cae) (w 0x1a408b868309c2 0x1a0a019c6bd01a2 0xcc36080690df2 0x195c03f86bd01a2)))) (q (q (q (w 0x87403486828067 0xcc10a874f0d7a 0x80a019c0d1010a 0x1fe068818f0b56) (w 0x18c03789490d21 0x3442c5858d00fe 0x16342c580330caa 0x120400180610b56)) (q (w 0x162c042874e8067 0x21c10e86b480ff 0xc030807f01a2 0x17c001c033042a) (w 0x34026858c8067 0xd420740038006 0x120407087b8801b 0xc2b480d1067a))) (q (q (w 0x16340708828806b 0xfc26c404d8902 0x6fc049828b05aa 0x1c445789ad043a) (w 0x34435e86830c82 0x103c10e85dc807f 0xa1c101852d02a2 0x15a4068803f031e)) (q (w 0x1a402680b10b56 0x120401a858d176a 0x186001869d019e 0x404003806b0f1d) (w 0x1ed452a89ad043a 0x184037806d0b8e 0x1342d5856901a2 0xd42c68bb500d2))))))) (q (q (q (q (q (q (w 0x1062003c4810006 0x3444898691012a 0x30c372841c80c3 0xf4c37382850c5e) (w 0x874340406b8d0e 0x1ab41d2832500d6 0x137c1b3845700c2 0x63c1018205037e)) (q (w 0x21640038015007e 0x2c42d5856901a2 0x16345da8069009a 0x19542408003006a) (w 0xe068856907b6 0x1a6c00781f90f6d 0x1e03785690cf6 0x1d2007c375026d))) (q (q (w 0x17200ac5690b16 0x33c316869d001e 0x1a143c98359018a 0x1a408785051532) (w 0xc06880150092 0x15a401485690892 0xba007c58b01a2 0xb6c04f4015979e)) (q (w 0xa606880690ad2 0x2aec56a803d0e2d 0xd410a82b8806b 0x163427280c101a2) (w 0x195400180290b56 0x75c4314029801e 0x2c4c0c4403589ca 0x9d456e8035010a)))) (q (q (q (w 0x1bc3da84dd0d36 0xc03480d10052 0x3c27280c10caa 0xc8c0788a328053) (w 0x4ac2aa84a514a2 0x12a403b89930176 0xa40248a0d1136 0x1a406880c109ca)) (q (w 0x2b2014c003001e 0x4cc068403588be 0x163401a862e807b 0x34406180c5115e) (w 0x11f41a78838806b 0x874294824d05b2 0x121401a830f0506 0x34402280d10ad2))) (q (q (w 0x77402781a6806b 0x2c100830d0072 0x17d437286fd0046 0xa3414587a3043a) (w 0x121401a83d30522 0x34458680690986 0xa42b4803d0b1a 0x8e001800f0caa)) (q (w 0x11f424784271071 0x22bc294824d0d92 0xd62b486d7061e 0xf4011869d0e76) (w 0x19542b48003090a 0x1a434080d10052 0x34432a8069000e 0xa2405b8628800f))))) (q (q (q (q (w 0x17d435a88af065a 0x3440148b0d062a 0x1a434080070006 0xdc22f86da800f) (w 0x8e068805101e6 0x2aac00e883d0e6d 0x3442c6802f002a 0xa608680d0803b)) (q (w 0x8c012801d0ad2 0x760038003001e 0x20cc39e8817061d 0x163408640238676) (w 0x8ac04385690046 0xc007806901a2 0x412011c01d000e 0x1e400981a102fe))) (q (q (w 0xa243d184630036 0xd4017801508be 0x7400384850b1a 0x8c34e8655010e) (w 0x344001800f00d2 0x4e2b480d1021a 0x20c1e8844b0c8d 0x163403481770d5e)) (q (w 0x1a740438013175e 0x1954003801d0046 0xe001800f01a2 0x16c449981af02a5) (w 0x1a143c98358800f 0x3e06780670a0a 0x11aa009c16b01a1 0xdec09d4015810a)))) (q (q (q (w 0x7643780028037 0x8e001806910dd 0x342017c3050039 0x16340b085670166) (w 0xbc03480030046 0x344348850b0f4a 0xbe00181610ace 0x4c201ac9070d85)) (q (w 0xccc1e087790892 0x34406d8377006a 0xc361870f005e 0x5842b38028806b) (w 0x8e011858d0006 0x1cc0648091127d 0x2ba40c4808900a6 0xeb41d980c70272))) (q (q (w 0x2c55281590786 0x33c0f2876f1776 0xf0c3bc856701a2 0xbc38786c302c6) (w 0x8c01a86a507a2 0x1e92014c00302c2 0x5842b380330162 0xa435885090d86)) (q (w 0x1a406880230006 0x7600e858c8047 0xc0b085670025 0xc02f8023003a) (w 0x1cf4457400380d2 0x29543cd86228027 0x36194800c803b 0x2be2001c0d70005)))))) (q (q (q (q (q (w 0x11d435a88af0512 0x47c0b1868101a2 0x322011c0030bc6 0x20408e84d309e6) (w 0x189c09e82a50b3e 0xa616084750ba2 0xa40118a3d12c5 0x8e00185e3023e)) (q (w 0x552017c8af0d01 0xce06881630046 0xd600180f91171 0x58c01980f70d01) (w 0x188a011c0230fda 0x7840594033851e 0xde00180d10d16 0xc3c10e81e10d91))) (q (q (w 0xac00180d105b6 0xae32a80d1006e 0x3a403d80e11565 0x3431540378656) (w 0x1fb2006c0d1051e 0x15fc14189fd124a 0x50c43e814b0496 0xe606882db0246)) (q (w 0x1ad410e81f30c51 0xf6068800300b6 0xf43f680e500cd 0xfe00180d11532) (w 0x23ac022c47515f1 0x92c075869d0006 0x1a7406882db0002 0x1a04011803f0d22)))) (q (q (q (w 0x1ad413e80d0807f 0x12606886b50b82 0xc024805b0e89 0x1242b7869c8093) (w 0xfe3408163007e 0x30c220832b0925 0x11fc2678a990072 0x3440018023007e)) (q (w 0x1e4201cc681007a 0xe43118a550066 0xce01f868101a2 0x1a04019803d0e11) (w 0x1e740004033807e 0x34416d800d0073 0x7434f86250d3a 0xfc01986250d3e))) (q (q (w 0x1954340802301a2 0x257c50f400d81ae 0xf94104865f0822 0x9ec06881350096) (w 0x26c14a401d8006 0xc00e810b01de 0x37c32f86ca803b 0x40c227815b13fa)) (q (w 0x55406840238006 0x76006801d0067 0x1a7c31285f90d39 0x197c016403d8846) (w 0xf408580ef0af2 0xc2f182c10052 0x4c2014c01d001a 0x24e419988f1024e))))) (q (q (q (q (w 0xe8c2bd850f027e 0x1dda016c00301a2 0xf631786c90e7e 0x92201fc69d115e) (w 0x4fc0558189067e 0xe8c01681210036 0x1fb401f401b8006 0x6c06886810052)) (q (w 0x1a2a00ec01d001a 0x22bc31086830712 0x2aba014c69d0fda 0x139404c857901e2) (w 0x12c4f0402d8006 0x1394401871f01f6 0x186c07786d2807f 0xb401f83bf0f52))) (q (q (w 0x7ca016c01b0006 0xfe4038ad5042a 0x18c430083c310c5 0x1a0405086a1007e) (w 0xb401287ed09ca 0x7600680d1003a 0x3401980030021 0x9607788b48023)) (q (w 0x21f43f383f301a9 0x34408d84750aea 0x74008847f0d6a 0xbc06840118006) (w 0x4635a80110fda 0x15403380ab0245 0x10406886a10c26 0x8c091402d8006)))) (q (q (q (w 0x1c016865d0b72 0x30c1ac80f501a2 0xc068832b10a6 0x206434088a50e8a) (w 0x197c07a87ed003a 0x1e006801101da 0x1c4449284110179 0x133c3d4839b025e)) (q (w 0x22fc05540238006 0x10419589cb01fa 0x51c3d480230172 0x44003847f099e) (w 0x1e00e800d0006 0x6ac31381490911 0x540068045054a 0x4600e80070006))) (q (q (w 0x8e31080470d15 0x34408d80390b11 0x46c312869d0046 0x1c1c3f6801d01a2) (w 0x55a008c0070022 0xa940db802700f2 0x1cdc19a81a9024a 0x275c02080ab08be)) (q (w 0x542ad87110206 0x7423f808d01a2 0x1c001800d0022 0x9c014803c804f) (w 0x1c34e80d10022 0x1954001807c8023 0x141401140278022 0x189400e80d10d0a))))))))) (q (q (q (q (q (q (w 0x8e01380070e0e 0x3441ac887d0b11 0x10f400b80230e6e 0x1fb40088625003a) (w 0x3400380270e0e 0xa943d48306802f 0x4bc089853b008a 0x1c001800d0736)) (q (w 0x7400b847f0022 0x193418d86828047 0x12dc00f40278fda 0x40a181890156) (w 0x10400180c10b12 0x116c3d48ba9004e 0x34452f80110d3a 0x3400b869f003a))) (q (q (w 0x360118007087a 0x42e987671695 0x1a040688a5f0b12 0x1a7c00e869d001a) (w 0x58c0118007002e 0x29e4143400181ae 0xa1a003c70901a2 0x1a4000400d8496)) (q (w 0x4600185e28003 0x272c01081190155 0x5e00183a30656 0x33c383873d0055) (w 0x5c34e86550036 0x5c001817a802f 0x13b42bc40178022 0x1adc3138743027a)))) (q (q (q (w 0x24dc00ec0010006 0x183435a401f8002 0x454340878d0ae2 0x8e00b802181a2) (w 0x2a0a013c00304f5 0x1a74068878d0e7a 0x8c05a80270053 0x8e00f801701a2)) (q (w 0x157406c842d006d 0xcac05381190016 0x8c01480010006 0x8c0668017003e) (w 0x2e0118baf003e 0x10cc21a81690041 0x207c0088001003a 0x4635a80d10d02))) (q (q (w 0x7409e865f0e25 0x5e27280030af2 0x76001801b0085 0x33c153832902f9) (w 0x34436086af0d36 0x5c01a869d0e12 0x186200fc177003a 0x8610a821b068a)) (q (w 0x186403183c3017d 0x14240108a650406 0x5dc27286c114f2 0x740688681003e) (w 0x33400880170016 0x29e2005c011002e 0xc07f40118522 0x6402c40178002))))) (q (q (q (q (w 0xe8c0008749154e 0x29408340198006 0x640ca81ab025a 0x34c09f81210312) (w 0x3441d1801b0212 0x1c3c00481590002 0x2c361805f002e 0x1a0414883fd0006)) (q (w 0x1ae40b0856f019e 0x34400586c3002e 0x24dc01840098caa 0xfa2005c0010006) (w 0x92c000802511d6 0x1a7423f80030ab6 0x11fc00184750aea 0x1a72005c0090016))) (q (q (w 0xfe41cf810b15d6 0xa24257832309ae 0xe5421a80b70e4a 0x2ccc0c481110af2) (w 0xc000801508ea 0x2ccc0c440158012 0x12a404e84750182 0x5600a80010006)) (q (w 0xec21980051171 0xc2ad87110206 0x2c00a847f0002 0x10cc4da40058012) (w 0x156c38887430206 0xc08980010182 0x2400a847f000a 0x1ad2000c6550016)))) (q (q (q (w 0x434080d10026 0x2e00180e2800b 0x1264192806511e9 0x92c143818b093a) (w 0x5613a86d68027 0x544e287a90301 0x116c256869d0026 0x3740c4800b012e)) (q (w 0x16a409181430496 0x304001800901a2 0x1a74383800e8027 0x344009800b001f) (w 0x2e00280010012 0x2c00280030ea1 0x344005887d001e 0x342002c0010012))) (q (q (w 0x39c143400b80ae 0x63c12580030656 0xa0a007c0d10d06 0x34438482870022) (w 0x11fc00189cb0496 0xc19580e70012 0x11fc00189cb001e 0x1400480010e12)) (q (w 0x63c00681228007 0x33c06886830016 0x92c06780068017 0x48c125888f0246) (w 0x1c240688a5f00ce 0x24001869d0016 0xe00080050e12 0x240688a5f0925)))))) (q (q (w 0xc00080050e12 0x118c35240018caa 0x2435986c30b22 0x3443b781c10002) (w 0x40b0856f0012 0x6901ae 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h48 h91 h95 h97 h110 h112 h114 h126 h143
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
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
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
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
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u27 := (R (R (R Z4041 u48 48) u91 91) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1153 u31 31) u151 151),(R u98 Z2157 98),Z3895⟩,⟨Z342,(R (R (R u27 Z1363 27) u31 31) u155 155),(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z4070 u48 48) u112 112)⟩,⟨Z614,(R u127 (R u95 Z1599 95) 127),(R u63 Z2817 63),Z614⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1900 u97 97),(R (R Z3118 u123 123) u128 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨(R u65 Z128 65),Z1197,(R (R Z2222 u111 111) u123 123),Z3925⟩,⟨(R u1 Z420 1),Z1439,Z2647,Z4119⟩,⟨Z654,(R u98 Z1739 98),(R (R Z2909 u119 119) u128 128),Z654⟩,⟨(R u18 Z971 18),(R Z1982 u167 167),(R u63 Z3232 63),(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1229,(R Z2275 u112 112),Z3955⟩,⟨(R Z510 u66 66),Z1478,(R Z2699 u114 114),Z4156⟩,⟨(R u110 Z716 110),Z1792,(R (R Z2960 u123 123) u125 125),(R u110 Z716 110)⟩,⟨Z1032,Z2044,Z3324,Z1032⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1283 u81 81) u91 91),(R u110 Z2364 110),(R (R Z4025 u48 48) u112 112)⟩,⟨(R Z561 u91 91),Z1534,Z2753,(R Z561 u91 91)⟩,⟨Z782,(R u98 Z1840 98),(R u63 Z3024 63),Z782⟩,⟨(R u18 Z1087 18),Z2102,Z3613,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1158,(R Z2191 u171 171),Z3902⟩,⟨Z349,Z1394,(R Z2615 u179 179),Z4076⟩,⟨Z618,(R (R Z1628 u31 31) u160 160),(R u63 Z2824 63),Z618⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1932 98),(R Z3123 u128 128),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨Z172,Z1212,Z2233,(R (R Z3931 u48 48) u112 112)⟩,⟨(R u65 Z441 65),(R Z1443 u91 91),Z2678,Z4128⟩,⟨Z663,Z1763,Z2919,Z663⟩,⟨(R u82 Z997 82),Z1988,(R u63 Z3237 63),(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1233,(R (R Z2298 u46 46) u173 173),Z3963⟩,⟨(R u27 Z522 27),(R Z1498 u125 125),(R Z2721 u181 181),Z4163⟩,⟨(R u95 Z753 95),Z1799,(R (R Z2990 u50 50) u62 62),(R u95 Z753 95)⟩,⟨Z1053,(R Z2058 u112 112),Z3488,Z1053⟩⟩,⟨⟨Z310,(R u18 Z1297 18),(R (R u110 Z2377 110) u112 112),Z4050⟩,⟨Z565,(R u126 Z1539 126),Z2783,Z565⟩,⟨Z791,Z1854,(R u63 (R u27 Z3031 27) 63),Z791⟩,⟨(R u82 Z1113 82),(R Z2111 u97 97),Z3649,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u95 Z1172 95),Z2198,Z3908⟩,⟨Z382,(R u27 Z1401 27),Z2623,(R (R Z4105 u48 48) u112 112)⟩,⟨Z634,(R u95 Z1633 95),(R Z2883 u184 184),Z634⟩,⟨(R Z940 u17 17),(R u98 Z1943 98),(R u63 Z3138 63),(R Z940 u17 17)⟩⟩,⟨⟨Z185,Z1218,Z2258,Z3938⟩,⟨(R u65 Z449 65),Z1454,Z2682,(R (R Z4135 u48 48) u112 112)⟩,⟨Z669,Z1777,(R Z2933 u185 185),Z669⟩,⟨(R u82 Z1007 82),(R (R Z2008 u111 111) u119 119),(R u63 Z3242 63),(R u82 Z1007 82)⟩⟩,⟨⟨Z276,(R u27 Z1248 27),(R u110 Z2307 110),Z3970⟩,⟨Z539,Z1508,Z2732,Z539⟩,⟨(R u95 Z762 95),(R u98 Z1826 98),(R u126 Z2997 126),(R u95 Z762 95)⟩,⟨Z1065,Z2076,Z3496,Z1065⟩⟩,⟨⟨Z328,(R u82 Z1322 82),(R u63 Z2399 63),Z4059⟩,⟨Z599,(R u126 Z1545 126),(R u126 Z2794 126),Z599⟩,⟨Z808,Z1882,Z3071,Z808⟩,⟨(R u82 Z1120 82),(R Z2116 u97 97),Z3800,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1187,(R (R Z2217 u111 111) u123 123),Z3916⟩,⟨Z402,Z1433,(R (R Z2642 u119 119) u123 123),Z4111⟩,⟨Z650,(R Z1658 u128 128),Z2901,Z650⟩,⟨(R (R Z964 u81 81) u91 91),(R u98 Z1950 98),(R u126 Z3221 126),(R (R Z964 u81 81) u91 91)⟩⟩,⟨⟨Z194,Z1225,(R Z2270 u112 112),Z3949⟩,⟨Z486,(R (R Z1471 u31 31) u157 157),Z2693,(R (R Z4139 u48 48) u112 112)⟩,⟨(R u110 Z704 110),Z1781,Z2946,(R u110 Z704 110)⟩,⟨(R u82 Z1011 82),Z2021,(R u63 Z3271 63),(R u82 Z1011 82)⟩⟩,⟨⟨Z287,Z1267,(R (R Z2328 u111 111) u125 125),Z3976⟩,⟨Z547,Z1529,(R (R Z2748 u119 119) u125 125),Z547⟩,⟨Z777,(R u98 Z1836 98),Z3007,Z777⟩,⟨(R Z1072 u81 81),Z2093,Z3524,(R Z1072 u81 81)⟩⟩,⟨⟨Z333,(R u82 Z1329 82),Z2499,Z4063⟩,⟨Z607,(R u127 (R u95 Z1588 95) 127),(R u63 Z2808 63),Z607⟩,⟨Z817,Z1893,(R Z3094 u188 188),Z817⟩,⟨Z1135,(R u110 (R u98 Z2148 98) 110),Z3848,Z1135⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1154 u31 31) u151 151),(R u110 (R u98 Z2160 98) 110),Z3896⟩,⟨Z344,(R (R (R u27 Z1364 27) u31 31) u155 155),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4073⟩,⟨Z615,(R u95 (R Z1600 u91 91) 95),(R u63 Z2820 63),Z615⟩,⟨(R u82 Z906 82),(R Z1903 u97 97),(R (R Z3119 u123 123) u128 128),(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1200,Z2223,Z3928⟩,⟨(R u1 Z426 1),Z1440,Z2652,Z4122⟩,⟨Z657,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2910 u119 119) u128 128),Z657⟩,⟨(R u18 Z972 18),(R Z1983 u167 167),(R u63 Z3233 63),(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1230,Z2276,Z3956⟩,⟨Z512,(R u95 Z1484 95),Z2700,Z4158⟩,⟨(R u110 Z717 110),(R Z1794 u97 97),(R (R Z2961 u123 123) u125 125),(R u110 Z717 110)⟩,⟨Z1038,Z2047,Z3325,Z1038⟩⟩,⟨⟨Z300,(R (R Z1285 u81 81) u91 91),(R u126 (R u110 Z2365 110) 126),Z4028⟩,⟨(R Z562 u91 91),(R u126 Z1535 126),(R (R Z2779 u50 50) u62 62),(R Z562 u91 91)⟩,⟨Z783,(R u98 Z1841 98),(R u63 (R u27 Z3025 27) 63),Z783⟩,⟨(R u82 Z1103 82),Z2103,Z3633,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u95 Z1160 95),(R Z2193 u171 171),Z3903⟩,⟨Z350,(R u27 Z1395 27),(R Z2616 u179 179),Z4077⟩,⟨Z621,(R (R Z1629 u31 31) u160 160),(R u63 Z2826 63),Z621⟩,⟨Z917,(R u110 (R u98 Z1936 98) 110),(R u63 Z3135 63),Z917⟩⟩,⟨⟨Z174,Z1213,Z2252,Z3934⟩,⟨(R u65 Z443 65),(R Z1444 u91 91),Z2679,Z4129⟩,⟨Z664,Z1765,Z2921,Z664⟩,⟨(R u82 Z998 82),Z1991,(R u63 Z3238 63),(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1235,(R (R Z2299 u46 46) u173 173),Z3965⟩,⟨(R u27 Z524 27),Z1500,(R Z2722 u181 181),Z4165⟩,⟨(R u95 Z756 95),(R u34 Z1802 34),(R u126 Z2992 126),(R u95 Z756 95)⟩,⟨Z1057,(R Z2059 u112 112),Z3489,Z1057⟩⟩,⟨⟨Z314,(R u18 Z1303 18),(R u63 Z2394 63),Z4053⟩,⟨Z594,Z1540,(R u126 Z2787 126),Z594⟩,⟨Z794,Z1866,(R u63 Z3035 63),Z794⟩,⟨(R u82 Z1114 82),(R Z2112 u97 97),Z3756,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1178 u119 119),Z2200,(R (R Z3909 u48 48) u112 112)⟩,⟨Z384,(R u27 Z1404 27),Z2624,Z4108⟩,⟨Z645,(R u95 Z1634 95),(R Z2884 u184 184),Z645⟩,⟨Z950,(R u98 Z1944 98),(R u63 Z3139 63),Z950⟩⟩,⟨⟨Z187,Z1222,Z2259,Z3940⟩,⟨(R u65 Z450 65),Z1465,Z2690,(R (R Z4136 u48 48) u112 112)⟩,⟨Z670,Z1778,(R Z2934 u185 185),Z670⟩,⟨(R u82 Z1008 82),(R (R Z2009 u111 111) u119 119),(R u63 Z3244 63),(R u82 Z1008 82)⟩⟩,⟨⟨Z277,(R u27 Z1251 27),(R u110 Z2309 110),Z3971⟩,⟨Z542,Z1512,Z2733,Z542⟩,⟨(R u95 Z764 95),(R u98 Z1827 98),(R u126 Z2998 126),(R u95 Z764 95)⟩,⟨Z1069,Z2077,Z3498,Z1069⟩⟩,⟨⟨Z330,(R u82 Z1323 82),(R u63 Z2401 63),Z4060⟩,⟨Z600,(R u126 Z1546 126),Z2795,Z600⟩,⟨Z809,Z1886,Z3087,Z809⟩,⟨(R u82 Z1121 82),(R u34 Z2125 34),Z3810,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1190,(R (R Z2219 u111 111) u123 123),Z3918⟩,⟨Z403,Z1436,(R Z2643 u119 119),Z4112⟩,⟨Z651,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2904,Z651⟩,⟨(R (R Z965 u81 81) u91 91),Z1958,(R u126 (R u110 Z3222 110) 126),(R (R Z965 u81 81) u91 91)⟩⟩,⟨⟨(R u1 Z206 1),Z1226,(R Z2271 u112 112),Z3950⟩,⟨Z489,(R (R Z1473 u31 31) u157 157),(R Z2694 u114 114),Z4153⟩,⟨(R u110 Z706 110),Z1789,Z2947,(R u110 Z706 110)⟩,⟨(R u82 Z1012 82),Z2040,(R u63 Z3273 63),(R u82 Z1012 82)⟩⟩,⟨⟨Z288,Z1268,(R u126 (R u110 Z2361 110) 126),Z3977⟩,⟨Z551,(R u126 Z1530 126),(R (R Z2750 u119 119) u125 125),Z551⟩,⟨Z778,(R u98 Z1837 98),(R Z3015 u114 114),Z778⟩,⟨(R Z1074 u81 81),Z2094,Z3553,(R Z1074 u81 81)⟩⟩,⟨⟨Z335,(R u82 Z1331 82),(R (R (R Z2513 u17 17) u33 33) u50 50),Z4067⟩,⟨Z611,(R u127 (R u95 Z1589 95) 127),(R u63 Z2811 63),Z611⟩,⟨Z820,Z1894,(R Z3096 u188 188),Z820⟩,⟨Z1136,(R u98 Z2151 98),Z3849,Z1136⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1155 u31 31) u151 151),(R u110 (R u98 Z2161 98) 110),Z3897⟩,⟨Z345,(R (R (R u27 Z1366 27) u31 31) u155 155),Z2594,Z4074⟩,⟨Z616,Z1606,(R u63 Z2821 63),Z616⟩,⟨(R u82 Z907 82),Z1905,(R (R Z3120 u123 123) u128 128),(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1202,Z2226,Z3929⟩,⟨(R u65 Z434 65),(R Z1441 u91 91),(R Z2670 u50 50),(R (R Z4124 u48 48) u112 112)⟩,⟨Z659,Z1746,(R Z2911 u128 128),Z659⟩,⟨(R u18 Z983 18),(R Z1984 u167 167),(R u63 Z3234 63),(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1231,Z2293,Z3957⟩,⟨(R u27 Z518 27),(R u95 Z1485 95),Z2716,Z4159⟩,⟨Z718,(R Z1795 u97 97),(R (R Z2964 u123 123) u125 125),Z718⟩,⟨Z1043,Z2053,Z3327,Z1043⟩⟩,⟨⟨Z308,(R (R Z1287 u81 81) u91 91),(R u126 (R u110 Z2374 110) 126),Z4029⟩,⟨(R Z563 u91 91),(R u126 Z1536 126),(R u126 Z2781 126),(R Z563 u91 91)⟩,⟨Z785,Z1850,(R u63 Z3029 63),Z785⟩,⟨(R u82 Z1107 82),Z2106,Z3639,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1161,(R Z2195 u171 171),Z3906⟩,⟨Z351,(R u27 Z1399 27),(R Z2619 u179 179),Z4103⟩,⟨Z622,(R (R Z1630 u31 31) u160 160),Z2859,Z622⟩,⟨(R u27 Z922 27),(R u98 Z1937 98),(R u63 Z3136 63),(R u27 Z922 27)⟩⟩,⟨⟨Z176,Z1215,Z2253,Z3935⟩,⟨(R u65 Z446 65),(R Z1445 u91 91),Z2680,Z4130⟩,⟨Z665,(R Z1768 u33 33),Z2931,Z665⟩,⟨(R u82 Z999 82),(R (R Z2005 u111 111) u119 119),(R u63 Z3239 63),(R u82 Z999 82)⟩⟩,⟨⟨Z244,(R u27 Z1239 27),(R (R Z2300 u46 46) u173 173),Z3966⟩,⟨(R u27 Z529 27),Z1501,(R Z2724 u181 181),(R u27 Z529 27)⟩,⟨(R u95 Z758 95),(R u34 Z1811 34),Z2994,(R u95 Z758 95)⟩,⟨Z1058,(R Z2063 u112 112),Z3493,Z1058⟩⟩,⟨⟨Z317,(R u82 Z1316 82),(R u63 Z2396 63),Z4055⟩,⟨Z595,(R u126 Z1541 126),(R u126 Z2788 126),Z595⟩,⟨Z804,Z1880,(R u63 (R u27 Z3036 27) 63),Z804⟩,⟨(R u82 Z1115 82),(R Z2114 u97 97),Z3774,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1182,Z2205,Z3913⟩,⟨Z400,Z1413,Z2630,Z4109⟩,⟨Z646,(R u95 Z1635 95),Z2897,Z646⟩,⟨Z953,(R u110 (R u98 Z1948 98) 110),(R u63 Z3140 63),Z953⟩⟩,⟨⟨(R Z190 u66 66),Z1223,Z2265,Z3945⟩,⟨(R u65 Z452 65),(R (R Z1469 u31 31) u157 157),Z2691,(R (R Z4137 u48 48) u112 112)⟩,⟨Z671,Z1779,(R Z2935 u185 185),Z671⟩,⟨(R u82 Z1009 82),(R (R Z2010 u111 111) u119 119),(R (R u63 (R Z3247 u31 31) 63) u191 191),(R u82 Z1009 82)⟩⟩,⟨⟨Z281,Z1254,(R u110 Z2311 110),(R (R Z3972 u48 48) u112 112)⟩,⟨Z543,Z1514,Z2736,Z543⟩,⟨(R u95 Z767 95),(R u98 Z1828 98),(R u126 Z3003 126),(R u95 Z767 95)⟩,⟨(R Z1070 u81 81),Z2083,Z3500,(R Z1070 u81 81)⟩⟩,⟨⟨Z331,(R u82 Z1325 82),(R u63 Z2402 63),Z4061⟩,⟨Z601,Z1547,(R u126 Z2799 126),Z601⟩,⟨Z814,Z1887,(R Z3092 u188 188),Z814⟩,⟨Z1126,(R u34 Z2131 34),Z3823,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1191,(R Z2220 u123 123),Z3919⟩,⟨Z404,Z1437,(R (R Z2645 u119 119) u123 123),(R (R Z4115 u48 48) u112 112)⟩,⟨Z652,(R u98 Z1735 98),(R (R Z2906 u119 119) u128 128),Z652⟩,⟨(R (R Z967 u81 81) u91 91),Z1970,(R u126 (R u110 Z3223 110) 126),(R (R Z967 u81 81) u91 91)⟩⟩,⟨⟨(R u65 Z226 65),Z1227,(R Z2272 u112 112),Z3951⟩,⟨Z497,(R u95 Z1474 95),(R Z2696 u114 114),Z4154⟩,⟨(R u110 Z713 110),Z1790,Z2958,(R u110 Z713 110)⟩,⟨Z1021,Z2041,Z3317,Z1021⟩⟩,⟨⟨Z289,Z1280,(R u110 Z2362 110),Z3979⟩,⟨Z556,Z1532,(R Z2751 u125 125),Z556⟩,⟨Z779,(R u98 Z1838 98),(R u63 Z3019 63),Z779⟩,⟨(R u18 Z1081 18),Z2096,Z3559,(R u18 Z1081 18)⟩⟩,⟨⟨Z336,(R u27 Z1350 27),Z2525,Z4068⟩,⟨Z612,(R u127 (R u95 Z1594 95) 127),(R u63 Z2814 63),Z612⟩,⟨(R Z826 u112 112),Z1898,Z3111,(R Z826 u112 112)⟩,⟨Z1142,(R u98 Z2152 98),Z3866,Z1142⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u95 Z1157 95),Z2170,Z3900⟩,⟨Z347,(R (R (R u27 Z1367 27) u31 31) u155 155),Z2604,Z4075⟩,⟨Z617,(R (R Z1627 u31 31) u160 160),(R u63 Z2823 63),Z617⟩,⟨(R u82 Z910 82),(R u34 Z1911 34),(R (R Z3122 u123 123) u128 128),(R u82 Z910 82)⟩⟩,⟨⟨Z139,Z1210,Z2231,Z3930⟩,⟨(R u65 Z437 65),(R Z1442 u91 91),(R Z2671 u50 50),Z4127⟩,⟨Z660,Z1752,Z2912,Z660⟩,⟨(R u18 Z985 18),Z1985,(R u63 Z3235 63),(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1232,(R (R Z2297 u46 46) u173 173),Z3959⟩,⟨Z519,(R u95 Z1487 95),Z2719,Z4160⟩,⟨Z724,(R Z1796 u97 97),Z2965,Z724⟩,⟨(R Z1048 u17 17),Z2056,Z3328,(R Z1048 u17 17)⟩⟩,⟨⟨Z309,(R u18 Z1293 18),(R u126 (R u110 Z2375 110) 126),Z4030⟩,⟨(R Z564 u91 91),Z1538,Z2782,(R Z564 u91 91)⟩,⟨Z789,Z1852,(R u63 Z3030 63),Z789⟩,⟨(R u82 Z1109 82),Z2109,Z3644,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u95 Z1163 95),(R Z2196 u171 171),Z3907⟩,⟨Z352,(R u27 Z1400 27),(R Z2620 u179 179),Z4104⟩,⟨Z628,(R (R Z1631 u31 31) u160 160),(R Z2881 u184 184),Z628⟩,⟨(R u27 Z935 27),(R u110 (R u98 Z1942 98) 110),(R u63 Z3137 63),(R u27 Z935 27)⟩⟩,⟨⟨Z184,Z1216,Z2257,Z3936⟩,⟨(R u65 Z447 65),Z1447,Z2681,Z4131⟩,⟨Z666,(R Z1769 u33 33),Z2932,Z666⟩,⟨(R u82 Z1000 82),(R Z2006 u111 111),(R u63 Z3241 63),(R u82 Z1000 82)⟩⟩,⟨⟨Z275,(R u27 Z1247 27),(R Z2302 u173 173),Z3969⟩,⟨(R u27 Z531 27),Z1503,(R Z2726 u181 181),(R u27 Z531 27)⟩,⟨Z761,(R u34 Z1813 34),Z2995,Z761⟩,⟨Z1063,Z2064,Z3495,Z1063⟩⟩,⟨⟨Z320,(R u82 Z1319 82),(R u63 Z2398 63),(R (R Z4056 u48 48) u112 112)⟩,⟨Z597,(R u126 Z1542 126),(R u126 Z2793 126),Z597⟩,⟨Z805,Z1881,(R u63 (R u27 Z3037 27) 63),Z805⟩,⟨(R u82 Z1119 82),(R Z2115 u97 97),Z3794,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1184,Z2211,Z3914⟩,⟨Z401,Z1432,(R (R Z2641 u119 119) u123 123),Z4110⟩,⟨Z648,(R u95 Z1637 95),Z2898,Z648⟩,⟨Z962,(R u110 (R u98 Z1949 98) 110),(R u126 (R u110 Z3220 110) 126),Z962⟩⟩,⟨⟨(R Z191 u66 66),Z1224,Z2269,Z3946⟩,⟨Z455,(R (R Z1470 u31 31) u157 157),Z2692,(R (R Z4138 u48 48) u112 112)⟩,⟨(R u110 Z701 110),Z1780,(R Z2938 u185 185),(R u110 Z701 110)⟩,⟨(R u82 Z1010 82),Z2011,(R u63 Z3269 63),(R u82 Z1010 82)⟩⟩,⟨⟨Z282,(R Z1260 u17 17),Z2320,Z3975⟩,⟨Z545,(R Z1525 u62 62),(R (R Z2747 u119 119) u125 125),Z545⟩,⟨(R Z772 u111 111),(R u98 Z1829 98),(R u126 Z3004 126),(R Z772 u111 111)⟩,⟨(R Z1071 u81 81),Z2091,Z3517,(R Z1071 u81 81)⟩⟩,⟨⟨Z332,(R u82 Z1328 82),Z2488,Z4062⟩,⟨Z605,(R u127 (R u95 Z1583 95) 127),(R Z2802 u114 114),Z605⟩,⟨Z815,Z1892,(R Z3093 u188 188),Z815⟩,⟨Z1129,(R u98 Z2145 98),Z3847,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1192,(R (R Z2221 u111 111) u123 123),Z3924⟩,⟨Z405,Z1438,(R (R Z2646 u119 119) u123 123),Z4118⟩,⟨Z653,(R u98 Z1736 98),(R (R Z2907 u119 119) u128 128),Z653⟩,⟨(R (R Z969 u81 81) u91 91),(R Z1979 u167 167),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R (R Z969 u81 81) u91 91)⟩⟩,⟨⟨(R u65 Z227 65),Z1228,(R Z2274 u112 112),(R (R Z3952 u48 48) u112 112)⟩,⟨Z498,(R u95 Z1475 95),(R Z2697 u114 114),Z4155⟩,⟨(R u110 Z715 110),Z1791,(R (R Z2959 u123 123) u125 125),(R u110 Z715 110)⟩,⟨Z1023,Z2043,Z3318,Z1023⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1282 u81 81) u91 91),(R u126 (R u110 Z2363 110) 126),Z4019⟩,⟨(R Z559 u91 91),(R u126 Z1533 126),(R (R Z2752 u119 119) u125 125),(R Z559 u91 91)⟩,⟨Z780,(R u98 Z1839 98),(R u63 Z3023 63),Z780⟩,⟨(R u18 Z1083 18),Z2097,Z3602,(R u18 Z1083 18)⟩⟩,⟨⟨Z341,(R u27 Z1356 27),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4069⟩,⟨Z613,(R u127 (R u95 Z1595 95) 127),(R u63 Z2815 63),Z613⟩,⟨(R Z827 u112 112),(R Z1899 u97 97),Z3112,(R Z827 u112 112)⟩,⟨(R (R Z1151 u31 31) u151 151),(R u110 (R u98 Z2154 98) 110),Z3868,(R (R Z1151 u31 31) u151 151)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
