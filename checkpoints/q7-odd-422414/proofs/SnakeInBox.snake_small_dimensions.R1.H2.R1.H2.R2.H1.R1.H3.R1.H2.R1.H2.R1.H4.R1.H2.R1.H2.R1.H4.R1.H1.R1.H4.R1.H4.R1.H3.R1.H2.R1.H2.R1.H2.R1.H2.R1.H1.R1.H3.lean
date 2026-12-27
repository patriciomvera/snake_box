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
private def s2574519 : Store4 := (node (node (node (node (node (lf 155655) (lf 1466419) (lf 127008761233574) (lf 131957099724906)) (node (lf 97316510998665) (lf 12685058205) (lf 16443662517) (lf 97316510998665)) (node (lf 120407194820755) (lf 129207314768011) (lf 86871619387416) (lf 120407194820755)) (node (lf 3288670247) (lf 2007253) (lf 128654538260526) (lf 3288670247))) (node (node (lf 13355901063) (lf 16443187381) (lf 1925227) (lf 13355901063)) (node (lf 99516339626131) (lf 12953526449) (lf 136905641238713) (lf 99516339626131)) (node (lf 10671579287) (lf 43985767317518) (lf 95667980976156) (lf 10671579287)) (node (lf 102815948431499) (lf 8120901657) (lf 12482797626) (lf 102815948431499))) (node (node (lf 13624369291) (lf 136902151184553) (lf 15906726061) (lf 13624369291)) (node (lf 963853893275631750) (lf 113812943986823) (lf 3326245) (lf 963853893275631750)) (node (lf 4362346513) (lf 101553901283135817486237712) (lf 10603749406) (lf 4362346513)) (node (lf 1433647) (lf 50033282596890) (lf 133053792796736) (lf 1433647))) (node (node (lf 113809185431691) (lf 1548349) (lf 132506990739632) (lf 113809185431691)) (node (lf 7969822190145161576584) (lf 13490512009) (lf 85771570872336) (lf 7969822190145161576584)) (node (lf 1859747) (lf 118211795902611) (lf 14362632278) (lf 1859747)) (node (lf 62126769446953) (lf 5906235424) (lf 119861129461846) (lf 62126769446953)))) (node (node (node (lf 1204363) (lf 133602810945683) (lf 136905372803303) (lf 136355548954736)) (node (lf 7674638247921714299016) (lf 1581231) (lf 991335) (lf 7674638247921714299016)) (node (lf 120409073868939) (lf 1053962173263995018) (lf 102264782405656) (lf 120409073868939)) (node (lf 12416524455) (lf 119311441748167) (lf 12482723894) (lf 12416524455))) (node (node (lf 110511187370119) (lf 252231819058266134) (lf 58830449360938) (lf 110511187370119)) (node (lf 954862087519248530) (lf 581699) (lf 1121530463204868280) (lf 954862087519248530)) (node (lf 1318945) (lf 114363102478534) (lf 113260167282716) (lf 1318945)) (node (lf 6862972516324592599178) (lf 136903762043081) (lf 126456320278586) (lf 6862972516324592599178))) (node (node (lf 112709673787531) (lf 1116998273120764072) (lf 15906480301) (lf 112709673787531)) (node (lf 119307280507029) (lf 118211393151111) (lf 3178821) (lf 119307280507029)) (node (lf 88521223381137) (lf 114912858284177) (lf 126454441230366) (lf 88521223381137)) (node (lf 25841342136334) (lf 1794261) (lf 14630469699) (lf 25841342136334))) (node (node (lf 113811198713999) (lf 106115557187741) (lf 1990771) (lf 113811198713999)) (node (lf 50029859676187) (lf 15638143177) (lf 9664118800) (lf 50029859676187)) (node (lf 1482915) (lf 133605092909203) (lf 16107462768) (lf 1482915)) (node (lf 132503030849705) (lf 133606435250403) (lf 131955757547606) (lf 132503030849705)))) (node (node (node (lf 9597689991) (lf 4094107701) (lf 136904835915945) (lf 9597689991)) (node (lf 10403111059) (lf 1433759) (lf 942167) (lf 10403111059)) (node (lf 270233571774644236) (lf 1679563) (lf 117657945423896) (lf 270233571774644236)) (node (lf 15637815465) (lf 118761685926086) (lf 14362001462) (lf 15637815465))) (node (node (lf 900812294652502150) (lf 66524816023607) (lf 129758144315562) (lf 900812294652502150)) (node (lf 87421443301523) (lf 11953940565911115726914) (lf 16443613373) (lf 87421443301523)) (node (lf 35736342749201) (lf 113813011087502) (lf 131951865233436) (lf 35736342749201)) (node (lf 3288702989) (lf 136903761928345) (lf 136351925076026) (lf 3288702989))) (node (node (lf 112710479126669) (lf 32989308600346) (lf 62129655578672) (lf 112710479126669)) (node (lf 119309428007063) (lf 1035941177416278150) (lf 3211601) (lf 119309428007063)) (node (lf 864779649745649816) (lf 1080978823360118984) (lf 136350046027806) (lf 864779649745649816)) (node (lf 97318524477583) (lf 1794205) (lf 16643981379) (lf 97318524477583))) (node (node (lf 113811198697607) (lf 103916399599773) (lf 134156727894226) (lf 113811198697607)) (node (lf 87421711769747) (lf 1663051) (lf 113259361976336) (lf 87421711769747)) (node (lf 98967590600866) (lf 1089990970819895442) (lf 11677384750) (lf 98967590600866)) (node (lf 132503030833297) (lf 827491) (lf 131956025983066) (lf 132503030833297)))) (node (node (node (lf 10134610055) (lf 12148170901) (lf 1117024664621465768) (lf 10134610055)) (node (lf 14161240211) (lf 35738154893344) (lf 712759) (lf 14161240211)) (node (lf 10537312397) (lf 1941709) (lf 133051108442136) (lf 10537312397)) (node (lf 1400875) (lf 118211594469526) (lf 16107044918) (lf 1400875))) (node (node (lf 10403045515) (lf 106115288703129) (lf 16175177963) (lf 10403045515)) (node (lf 118207768879239) (lf 14228750536) (lf 3350935) (lf 118207768879239)) (node (lf 2214830097) (lf 7583965263) (lf 95668115193886) (lf 2214830097)) (node (lf 12685025453) (lf 1794139) (lf 119859653066816) (lf 12685025453))) (node (node (lf 43432789811215) (lf 103916399648939) (lf 132507057856689) (lf 43432789811215)) (node (lf 6789122479188201341064) (lf 7047159881) (lf 3342697) (lf 6789122479188201341064)) (node (lf 417827) (lf 63228026200147) (lf 12483584058) (lf 417827)) (node (lf 62126769446959) (lf 720976) (lf 128656685744206) (lf 62126769446959))) (node (node (lf 7600842271574581174410) (lf 12953559221) (lf 16712114419) (lf 7600842271574581174410)) (node (lf 120407060603027) (lf 113813212455051) (lf 131951059927056) (lf 120407060603027)) (node (lf 127005338443943) (lf 1745107) (lf 113261375242286) (lf 127005338443943)) (node (lf 132504104607889) (lf 128108608643271) (lf 128658296356966) (lf 132504104607889))))) (node (node (node (node (lf 1138823) (lf 63225878470707) (lf 1908841) (lf 133056611369066)) (node (lf 114910844559497) (lf 12684992669) (lf 16712114389) (lf 114910844559497)) (node (lf 120407194820747) (lf 1053962173398221003) (lf 10939990040) (lf 120407194820747)) (node (lf 3825606697) (lf 1761367) (lf 131953073193006) (lf 3825606697))) (node (node (lf 13356032135) (lf 16443220149) (lf 59380809351242) (lf 13356032135)) (node (lf 117108525670547) (lf 12953526433) (lf 136905574121688) (lf 117108525670547)) (node (lf 10671579279) (lf 43985767284750) (lf 10469425180) (lf 10671579279)) (node (lf 129205167038635) (lf 103972048106303450790821912) (lf 113262180548666) (lf 129205167038635))) (node (node (lf 13624500363) (lf 136902151184537) (lf 16175177933) (lf 13624500363)) (node (lf 963857191810515078) (lf 127008023060679) (lf 3211559) (lf 963857191810515078)) (node (lf 88521357631641) (lf 132505178595533) (lf 113260301500446) (lf 88521357631641)) (node (lf 26391433527334) (lf 14698569931) (lf 136352327729216) (lf 26391433527334))) (node (node (lf 87420906365063) (lf 35738222026805) (lf 132506990543024) (lf 87420906365063)) (node (lf 7969822190145161560200) (lf 14564335817) (lf 86871082516496) (lf 7969822190145161560200)) (node (lf 10773348927599370633250) (lf 133605361361107) (lf 14631067738) (lf 10773348927599370633250)) (node (lf 62126769446929) (lf 5906235424) (lf 14362124374) (lf 62126769446929)))) (node (node (node (lf 1335435) (lf 133603213598867) (lf 132506789404873) (lf 136355683172466)) (node (lf 7674638256168252850316) (lf 1581215) (lf 991319) (lf 7674638256168252850316)) (node (lf 6862900449933387776138) (lf 5436448843) (lf 105563317338136) (lf 6862900449933387776138)) (node (lf 15637749927) (lf 119311441748119) (lf 12885426230) (lf 15637749927))) (node (node (lf 92919001391241) (lf 1515577) (lf 130307900334251) (lf 92919001391241)) (node (lf 30238650343447) (lf 614467) (lf 136904768684216) (lf 30238650343447)) (node (lf 2214846493) (lf 936862535504150670) (lf 117658213859356) (lf 2214846493)) (node (lf 8633859947400709554314) (lf 119311441666201) (lf 128655343566906) (lf 8633859947400709554314))) (node (node (lf 95118293049483) (lf 1531963) (lf 1080994218401956012) (lf 95118293049483)) (node (lf 101715631349911) (lf 127007486173319) (lf 3195205) (lf 101715631349911)) (node (lf 106113677893785) (lf 132505178595473) (lf 128653464518686) (lf 106113677893785)) (node (lf 11879702699) (lf 14698586269) (lf 15435874371) (lf 11879702699))) (node (node (lf 113810124955787) (lf 12953559227) (lf 134706483716307) (lf 113810124955787)) (node (lf 50031738724379) (lf 14564270217) (lf 102264245534736) (lf 50031738724379)) (node (lf 1417385) (lf 133605361344659) (lf 16241680498) (lf 1417385)) (node (lf 132503030849681) (lf 128658297348258) (lf 133055269191766) (lf 132503030849681)))) (node (node (node (lf 10134560903) (lf 3825639445) (lf 136905372803273) (lf 10134560903)) (node (lf 12013723795) (lf 105565599940766) (lf 942135) (lf 12013723795)) (node (lf 10805813403) (lf 15906480331) (lf 119856968712216) (lf 10805813403)) (node (lf 12416524425) (lf 118761685926038) (lf 14630469686) (lf 12416524425))) (node (node (lf 5033517067) (lf 66524279136281) (lf 1062978719843958954) (lf 5033517067)) (node (lf 118207768879251) (lf 1679561) (lf 2007229) (lf 118207768879251)) (node (lf 2214846481) (lf 1712209) (lf 133051376877596) (lf 2214846481)) (node (lf 11879686315) (lf 1117012018962530504) (lf 12885450816) (lf 11879686315))) (node (node (lf 918828892453707914) (lf 32438948806682) (lf 62129655382064) (lf 918828892453707914)) (node (lf 101715094446217) (lf 1035945575462789254) (lf 3162451) (lf 101715094446217)) (node (lf 864779649745649808) (lf 941365585509941392) (lf 11678277678) (lf 864779649745649808)) (node (lf 11745419407) (lf 1745053) (lf 117661569302606) (lf 11745419407))) (node (node (lf 113811198828687) (lf 12685107373) (lf 134156727894194) (lf 113811198828687)) (node (lf 87421711769739) (lf 58829979639883) (lf 117657408552976) (lf 87421711769739)) (node (lf 1368103) (lf 5973385299) (lf 102266258800686) (lf 1368103)) (node (lf 106114751733905) (lf 860261) (lf 133055537627226) (lf 106114751733905)))) (node (node (node (lf 11208351879) (lf 16443154611) (lf 1080992019110232232) (lf 11208351879)) (node (lf 14161436819) (lf 35738154827808) (lf 2039929) (lf 14161436819)) (node (lf 6936696433977169445004) (lf 1679501) (lf 136349643374616) (lf 6936696433977169445004)) (node (lf 58827026571307) (lf 1777753) (lf 16241279030) (lf 58827026571307))) (node (node (lf 11476787339) (lf 136902151184565) (lf 132507057873101) (lf 11476787339)) (node (lf 118208171532435) (lf 1630279) (lf 3178789) (lf 118208171532435)) (node (lf 4362346525) (lf 5436465169) (lf 10603642910) (lf 4362346525)) (node (lf 15906250925) (lf 6107578442) (lf 126456722931776) (lf 15906250925))) (node (node (lf 43433863553039) (lf 12550824107) (lf 132507057660081) (lf 43433863553039)) (node (lf 7969714099905612644488) (lf 14027399367) (lf 3187075) (lf 7969714099905612644488)) (node (lf 1368227) (lf 102158438002440724053245970) (lf 12886237248) (lf 1368227)) (node (lf 62125695688721) (lf 5906235424) (lf 131955220676686) (lf 62125695688721))) (node (node (lf 7600842271574581174406) (lf 106115557073053) (lf 136905641320661) (lf 7600842271574581174406)) (node (lf 102814874558603) (lf 129207314800843) (lf 133050571571216) (lf 102814874558603)) (node (lf 127004935774343) (lf 16443416787) (lf 117659421818926) (lf 127004935774343)) (node (lf 7084346957107568115856) (lf 127558852821190) (lf 131956831289446) (lf 7084346957107568115856))))) (node (node (node (node (lf 1204359) (lf 92487031301390908245950482) (lf 66528037642343) (lf 136355146301546)) (node (lf 6493974569610265067656) (lf 7084401006900703232156) (lf 16712114357) (lf 6493974569610265067656)) (node (lf 120409073901723) (lf 981897982156300426) (lf 95667712540696) (lf 120409073901723)) (node (lf 7046897705) (lf 5973401683) (lf 133052584837166) (lf 7046897705))) (node (node (lf 7305658333200028598407) (lf 3825655859) (lf 59380809351210) (lf 7305658333200028598407)) (node (lf 99516339658901) (lf 12953460897) (lf 136905574121656) (lf 99516339658901)) (node (lf 10671546511) (lf 43435675926542) (lf 102265050841116) (lf 10671546511)) (node (lf 129204361715851) (lf 136903762043093) (lf 117660227125306) (lf 129204361715851))) (node (node (lf 7453250302387237781643) (lf 136901614182553) (lf 16175177901) (lf 7453250302387237781643)) (node (lf 1253401) (lf 118210990497927) (lf 3309867) (lf 1253401)) (node (lf 88521357631633) (lf 114912858316945) (lf 117658348077086) (lf 88521357631633)) (node (lf 26391433527310) (lf 14698569883) (lf 13825065027) (lf 26391433527310))) (node (node (lf 113809185431687) (lf 35738222026797) (lf 132506722107568) (lf 113809185431687)) (node (lf 1269787) (lf 15638077641) (lf 10939924496) (lf 1269787)) (node (lf 1384611) (lf 133605361377491) (lf 15436374118) (lf 1384611)) (node (lf 106114751783085) (lf 1859683) (lf 126458199326806) (lf 106114751783085)))) (node (node (node (lf 1335443) (lf 837768498751226002) (lf 132506789404841) (lf 1335443)) (node (lf 7674638256168252833928) (lf 1532079) (lf 991287) (lf 7674638256168252833928)) (node (lf 8043618172539877081226) (lf 5436448781) (lf 10201096216) (lf 8043618172539877081226)) (node (lf 12416589993) (lf 119311441649815) (lf 548918) (lf 12416589993))) (node (node (lf 110511187435657) (lf 35737953558569) (lf 129758144512202) (lf 110511187435657)) (node (lf 47830836387863) (lf 680003) (lf 1121530463204868280) (lf 47830836387863)) (node (lf 35736342749209) (lf 114363102478478) (lf 119857237147676) (lf 35736342749209)) (node (lf 4094009387) (lf 136903762043033) (lf 131953878499386) (lf 4094009387))) (node (node (lf 112710479093899) (lf 32989308665898) (lf 1974385) (lf 112710479093899)) (node (lf 101715094462601) (lf 127008023044231) (lf 3293509) (lf 101715094462601)) (node (lf 106113677893777) (lf 132505178579089) (lf 131951999451166) (lf 106113677893777)) (node (lf 97318524510351) (lf 1794253) (lf 15704342595) (lf 97318524510351))) (node (node (lf 113811198697611) (lf 103916399665309) (lf 134706483716275) (lf 113811198697611)) (node (lf 50029859659795) (lf 15638012041) (lf 105562780467216) (lf 50029859659795)) (node (lf 1482921) (lf 981902380739747986) (lf 16643981347) (lf 1482921)) (node (lf 106114751766673) (lf 133056343859362) (lf 136353804124246) (lf 106114751766673)))) (node (node (node (lf 11208302727) (lf 12416622771) (lf 136905372803241) (lf 11208302727)) (node (lf 14161207443) (lf 1581121) (lf 843863) (lf 14161207443)) (node (lf 10537361557) (lf 1712333) (lf 126454038577176) (lf 10537361557)) (node (lf 15637881001) (lf 972895731106496662) (lf 15435874358) (lf 15637881001))) (node (node (lf 11476770955) (lf 35737953542169) (lf 129207784521898) (lf 11476770955)) (node (lf 87421443301511) (lf 1745097) (lf 1941693) (lf 87421443301511)) (node (lf 4362346527) (lf 5436465229) (lf 136349911810076) (lf 4362346527)) (node (lf 12684992683) (lf 977398781112287384) (lf 113262583201856) (lf 12684992683))) (node (node (lf 1171471) (lf 12685107379) (lf 62129386946608) (lf 1171471)) (node (lf 119309428007061) (lf 1646665) (lf 3293529) (lf 119309428007061)) (node (lf 319523) (lf 1080978823225868432) (lf 442403) (lf 319523)) (node (lf 1450033) (lf 1679517) (lf 119860592590926) (lf 1450033))) (node (node (lf 6420178585566483398790) (lf 12685107357) (lf 134156727763122) (lf 6420178585566483398790)) (node (lf 120407194837147) (lf 120410416455883) (lf 126453501706256) (lf 120407194837147)) (node (lf 56628540203047) (lf 5973385237) (lf 105564793733166) (lf 56628540203047)) (node (lf 132504104607913) (lf 893029) (lf 136354072559706) (lf 132504104607913)))) (node (node (node (lf 13355835527) (lf 12685090997) (lf 1117020816129196200) (lf 13355835527)) (node (lf 7748434236364146507923) (lf 35737886392352) (lf 66527500640313) (lf 7748434236364146507923)) (node (lf 1302559) (lf 1695823) (lf 86871887822876) (lf 1302559)) (node (lf 58827831894059) (lf 8120901719) (lf 16643981366) (lf 58827831894059))) (node (node (lf 13624270987) (lf 136901614280857) (lf 132507057873069) (lf 13624270987)) (node (lf 118208171532423) (lf 118211393167559) (lf 3195173) (lf 118208171532423)) (node (lf 2214797329) (lf 62127843434513) (lf 102265185058846) (lf 2214797329)) (node (lf 15906349229) (lf 6107578394) (lf 128655746220096) (lf 15906349229))) (node (node (lf 43433863667727) (lf 12550824091) (lf 132506789224625) (lf 43433863667727)) (node (lf 7969822190145161576596) (lf 14564270279) (lf 3219847) (lf 7969822190145161576596)) (node (lf 1400995) (lf 120410953392339) (lf 13825761358) (lf 1400995)) (node (lf 62126769446957) (lf 720928) (lf 133054732320846) (lf 62126769446957))) (node (node (lf 7600842271574514024582) (lf 12953559213) (lf 136905641320629) (lf 7600842271574514024582)) (node (lf 120407060603019) (lf 120410416439435) (lf 136349106503696) (lf 120407060603019)) (node (lf 783718705347707014) (lf 1777877) (lf 119858445107246) (lf 783718705347707014)) (node (lf 8855301943827497320616) (lf 127558852821158) (lf 133056342933606) (lf 8855301943827497320616))))) (node (node (node (node (lf 1335431) (lf 133603213615283) (lf 108807751456828358694338600) (lf 133057014022256)) (node (lf 7674566190327676371080) (lf 1581243) (lf 991347) (lf 7674566190327676371080)) (node (lf 120409073868947) (lf 1053955576194228362) (lf 10200989720) (lf 120409073868947)) (node (lf 11879653543) (lf 5973401671) (lf 136351119769646) (lf 11879653543))) (node (node (lf 84122371432583) (lf 3825655847) (lf 59380809154602) (lf 84122371432583)) (node (lf 117108525703317) (lf 869298094524989600) (lf 136905573990584) (lf 117108525703317)) (node (lf 720663361889681550) (lf 114912858300559) (lf 105563585773596) (lf 720663361889681550)) (node (lf 129205167022219) (lf 119311441764505) (lf 119859250413626) (lf 129205167022219))) (node (node (lf 86321394720907) (lf 864792845361676440) (lf 132507057627309) (lf 86321394720907)) (node (lf 101715094462613) (lf 127008023109831) (lf 3162419) (lf 101715094462613)) (node (lf 88521357598865) (lf 132505178595529) (lf 119857371365406) (lf 88521357598865)) (node (lf 26391433494542) (lf 120410617757850) (lf 14362001475) (lf 26391433494542))) (node (node (lf 113810124972175) (lf 35738222026781) (lf 1085497268139327664) (lf 113810124972175)) (node (lf 32437673631771) (lf 14027399305) (lf 95667175669776) (lf 32437673631771)) (node (lf 1417379) (lf 120410953375891) (lf 15704809578) (lf 1417379)) (node (lf 132503030849709) (lf 63229100089443) (lf 128657222615126) (lf 132503030849709)))) (node (node (node (lf 89070240874630) (lf 4094074931) (lf 136904835915977) (lf 89070240874630)) (node (lf 12013707411) (lf 1532063) (lf 942183) (lf 12013707411)) (node (lf 270233571774644244) (lf 14027432139) (lf 113259898847256) (lf 270233571774644244)) (node (lf 11879653513) (lf 118211661586583) (lf 13825065014) (lf 11879653513))) (node (node (lf 900812294115631238) (lf 35737953558553) (lf 129758144512170) (lf 900812294115631238)) (node (lf 47832447049751) (lf 811075) (lf 2007277) (lf 47832447049751)) (node (lf 2214846489) (lf 114363102445710) (lf 126454307012636) (lf 2214846489)) (node (lf 4094042157) (lf 136903762026649) (lf 133053390143546) (lf 4094042157))) (node (node (lf 95118293082253) (lf 32989308665882) (lf 62129655578704) (lf 95118293082253)) (node (lf 119307280507017) (lf 963883583378350214) (lf 3342661) (lf 119307280507017)) (node (lf 106113677861009) (lf 132505178546321) (lf 133051511095326) (lf 106113677861009)) (node (lf 11879702695) (lf 14698520733) (lf 16107044931) (lf 11879702695))) (node (node (lf 113810124955783) (lf 12685107381) (lf 133605898215603) (lf 113810124955783)) (node (lf 50031738740763) (lf 8560262142083443769480) (lf 9664225296) (lf 50031738740763)) (node (lf 1482925) (lf 1089988771796639890) (lf 16644333688) (lf 1482925)) (node (lf 132504104607917) (lf 133056612294818) (lf 126458467762266) (lf 132504104607917)))) (node (node (node (lf 13355786375) (lf 12685058227) (lf 136904835670185) (lf 13355786375)) (node (lf 12013756563) (lf 35738154893360) (lf 843831) (lf 12013756563)) (node (lf 10537361549) (lf 15906513101) (lf 131951596797976) (lf 10537361549)) (node (lf 15637749897) (lf 118761685827734) (lf 15704342582) (lf 15637749897))) (node (node (lf 13624254603) (lf 66524816023577) (lf 1941613) (lf 13624254603)) (node (lf 118208171548823) (lf 1745101) (lf 16376496316) (lf 118208171548823)) (node (lf 2214830105) (lf 5436465225) (lf 10940039198) (lf 2214830105)) (node (lf 15906218155) (lf 1117012018828214424) (lf 117660629778496) (lf 15906218155))) (node (node (lf 25840603766799) (lf 12685107371) (lf 132507057856721) (lf 25840603766799)) (node (lf 119309428007049) (lf 5973352521) (lf 3318163) (lf 119309428007049)) (node (lf 352291) (lf 1728595) (lf 1335350) (lf 352291)) (node (lf 35737416622097) (lf 119860996178076) (lf 126457662455886) (lf 35737416622097))) (node (node (lf 7600842263877932630150) (lf 106115557138589) (lf 133605831098546) (lf 7600842263877932630150)) (node (lf 102814874558611) (lf 129206509478091) (lf 128652524994576) (lf 102814874558611)) (node (lf 88859811120682653817520134) (lf 14564368595) (lf 11677491246) (lf 88859811120682653817520134)) (node (lf 132503030800529) (lf 1892455) (lf 16643981413) (lf 132503030800529)))) (node (node (node (lf 11208417415) (lf 12416622741) (lf 1117024664621220008) (lf 11208417415)) (node (lf 86321931657363) (lf 12953559217) (lf 136905641238745) (lf 86321931657363)) (node (lf 10805829783) (lf 43985767317574) (lf 10940022812) (lf 10805829783)) (node (lf 90068884478223274941366282) (lf 5973401625) (lf 105565599039546) (lf 90068884478223274941366282))) (node (node (lf 11476885643) (lf 106115288604825) (lf 15906726093) (lf 11476885643)) (node (lf 711652314142883974) (lf 127007486189767) (lf 3309861) (lf 711652314142883974)) (node (lf 4362346521) (lf 7583965201) (lf 105563719991326) (lf 4362346521)) (node (lf 15906218125) (lf 6107512858) (lf 131954281152576) (lf 15906218125))) (node (node (lf 87420906365067) (lf 846779546229620890) (lf 132506990739664) (lf 87420906365067)) (node (lf 7969822186296669536392) (lf 15638012103) (lf 83572547584016) (lf 7969822186296669536392)) (node (lf 1466531) (lf 133605092925651) (lf 14362001443) (lf 1466531)) (node (lf 35737416572945) (lf 655392) (lf 136353267253326) (lf 35737416572945))) (node (node (lf 97316511015049) (lf 12953559197) (lf 16443662549) (lf 97316511015049)) (node (lf 120409073885339) (lf 129206509461643) (lf 85772107743256) (lf 120409073885339)) (node (lf 1035923583082487970) (lf 16443449557) (lf 126455514972206) (lf 1035923583082487970)) (node (lf 8855234388183685070992) (lf 127558852591782) (lf 136354877866086) (lf 8855234388183685070992))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15d2306c3650721 0x13b2307c1db03c6 0x183e30784e703b2 0xae218fc339063d) (w 0xb6c196461185c6 0x15c0e246138662 0x185e0eb829c8c2b 0x1d230cc2670535)) (q (w 0x78c14e461b8076 0x187e1f483fa8c3b 0x107a310c3ab0571 0x6419746238316) (w 0x189e18786108c4b 0xd2415c4629865e 0xbe415c462b868a 0x18be0ec829c8c5b))) (q (q (w 0x18c619f813d07c1 0x1672319c0b9072d 0x164231ac48b0932 0x18de31a85ed091a) (w 0x1652314c6290661 0x17fa31cc489091a 0x17fe31c859d092e 0x115231cc19d0389)) (q (w 0x127614e83e1093a 0x18ee0af820b001d 0x81425d84db098d 0xb8c1cb420582c6) (w 0x85410644bb85b6 0x6d40db84b6898f 0x18fe21c845e8c7b 0x11d2313c3770c4d)))) (q (q (q (w 0x104c251464188f2 0xa2c14485388c87 0x158e2b1800e8a73 0x3a2adc55b001d) (w 0x12e426745598ab2 0xca2322c4c10562 0xe9c3104647858e 0x177c246858e8c43)) (q (w 0x192e04880c28c93 0x19362db84990b15 0x193e29d84990a89 0x17b22abc557001d) (w 0x17b62db85910462 0x1672328c3cd0571 0x129a329c591073a 0x15840b84655875a))) (q (q (w 0x14ec24685508ac3 0x58c25c84c08caf 0xac410984cf0973 0x130623c84a68427) (w 0x117a32cc06b0ab5 0x19642da465b8886 0x162c24685c28cb3 0x197e23c84728cbb)) (q (w 0x128a330c3e9085d 0x10242f2466388f2 0x110c23146658bd2 0xca401e80748ccf) (w 0xc4415c4669865e 0x14cc13385ae8cd7 0x19be2a9800e8cdb 0x2a22aec55d001d))))) (q (q (q (q (w 0xd841c940a98432 0x62c2324219874e 0xba42324671830e 0x6f4218467385c6) (w 0xb2c1974675836a 0xd401d80848cef 0x19e60c681fa806b 0xbba0bfc18902fd)) (q (w 0x1fc06c467b832a 0x19f6010832e80ff 0xa7233fc2610531 0x8c428d468183aa) (w 0x6742c34683845e 0xd1c15c46858b62 0xfb60b083ec8d0f 0x1a2601d803d0869))) (q (q (w 0x1152345c2310539 0x10e4217468d83b6 0x1a4613382988d1f 0x71a328c3c90ca1) (w 0xd1c197469382ea 0x116e22d844a8d2b 0xf8a34bc40b08bd 0x98414d43e3867e)) (q (w 0x132426d84d28d33 0x134e17d83c68993 0x136e2c181d709f1 0x136a34dc1c103b2) (w 0x8cc2e144db8c1e 0x1a7615f832e8467 0xf1a34fc3790571 0xb1c19846a186ca)))) (q (q (q (w 0x1a9601c832c8d47 0xe62353c2bd0571 0xae2354c01f0046 0x12ec1c986ab86fa) (w 0xaf419446ad862a 0x16d403786588d5f 0x1ac616e83928cb3 0x1072313c627072d)) (q (w 0x107622f84630322 0x1aaa359c2c90731 0x1ad61cc839305ba 0x12aa35bc05b0389) (w 0x114235cc22b0806 0x8541234451880a 0x129c0ca841a8d77 0xde41c846bd8946))) (q (q (w 0x140e281800e8d7f 0x1b06025827b0235 0x58a0b2c165001d 0xd941c946458c8a) (w 0x18ce31086328d87 0xd8c362c38108e1 0x1b2617d83288d8f 0x128a365c39f07b9)) (q (w 0x129a20bc4170752 0xe620cac4a3032a 0x15c27446b18d62 0x95c25b46cd8ae2) (w 0x1b4618883c68d9f 0x1b4e17282db07fd 0xc236ac3390641 0x119200bc01705c2)))))) (q (q (q (q (q (w 0x3bc1df46d78812 0xbcc07483be8db3 0x1b7617984288db7 0x23404580110061) (w 0x1b7e16383988023 0xcba352c0410d49 0xcec19046e180ce 0xe841ee46e380b2)) (q (w 0x133e26782b08dcb 0x1b12373c02701b1 0x4fc14c46e987d2 0x14e629c85748dd7) (w 0x1bb62bf84970ae1 0xf72377c33307bd 0x115c25146f1825e 0x15ec24a857e8de7))) (q (q (w 0x1bde075824e8deb 0x1be61c880210725 0xca237dc13f07b9 0xf6237ec32d003a) (w 0x12242c346ff8666 0x1c0e09d83dc8e03 0xe42374c6e90dd9 0xb4a382c6f905a2)) (q (w 0x114a169c3290dfa 0xe6c1ec47078672 0x1c2e1cd83dc8e13 0x1ba6374843f0571) (w 0xf7a386c0ef0779 0xc6415c470f8256 0x1c4e17883ba8e23 0x1ba6374843f0d3d)))) (q (q (q (w 0x15e438ac33907b1 0xff40c484aa8e2f 0x12642b847198822 0xff401182ce8e37) (w 0x188c20042cf87f6 0x1024251462387f6 0x1c7e19c87088e3b 0x10c401d83150659)) (q (w 0x18f40d4472185ee 0x154c39084790d9e 0x14e2367c2f70862 0x1b3a390c1330282) (w 0x4dc1ee46cf8dd2 0x14141ea85210e47 0x1b3c382839b075a 0x4ac38546cf8572))) (q (q (w 0x1c9e07782528e4b 0xb4a394c027010d 0xb4c38b472b85ee 0x1af418883150736) (w 0x160c36782b908f2 0x133626682b08d9f 0x1b3e2bf86cf0e01 0x14e6097813f0a71)) (q (w 0xeb4282870187ba 0x117c20a81708e2f 0xc4418a82170cea 0x1cb623c8475096e) (w 0x154c39683150839 0x154e36782b90dd2 0x15ca264c4c90561 0x98412a85210dee))))) (q (q (q (q (w 0xf1a2b9c4b707a6 0x3ac1df46cf8212 0x1cb623f85528def 0x8042a986e90ae5) (w 0x15f22b9c72d08ea 0x154e2a985730792 0x10bc21680430609 0x10b4362866a860b)) (q (w 0x154e374855307d2 0x117a2b9c2c70721 0x8bc14e466b8812 0x23e04780a88e5b) (w 0x5f2054c16107d5 0x5841f7417d82b6 0x6a60ae81a887d7 0x8320d5c15d0355))) (q (q (w 0x57c263420d82be 0x131e14a84da87df 0x67a0bfc15b02fd 0xfcc203415782ae) (w 0xd6e156835a833f 0x8620aac15502ed 0x56410241778166 0x86625e8162840b)) (q (w 0xac20b1c4bf02c5 0x137410c42b18996 0xac626e82b08433 0x1332203c4d709a9) (w 0x56c00744bd89ae 0x5a60b4800e82b7 0x3a0b0c161001d 0x57c007415d82ba)))) (q (q (q (w 0x59e0b3800e82bf 0x3a25fc537001d 0x15ac00744cb8aca 0x13562b4800e899b) (w 0x3a26bc51f001d 0x159c00744db8ade 0x3e272800e89bb 0x5c2003c00702e1)) (q (w 0x340b8400b8016 0x5c618b845a801b 0x19ba22dc3110859 0x1a7a272c32d0076) (w 0x1c0af451f8622 0xbcc1dd45378016 0xdb404d84728acb 0x15a6221841c8acf))) (q (q (w 0xf022b5c0ef049d 0xbd4169456f85e6 0x1cc623c84708e5f 0x11da362c3790d89) (w 0xc22399c47306f6 0xcbc1948735807a 0x1ce623d871c8e6f 0xdb239dc35f0ae5)) (q (w 0xec0d5473d812a 0x1d0634084628e7f 0x2c00680070cdd 0x1d16204865a8e87) (w 0x1d1e11d82410e85 0x113a3a4c0eb0779 0x6c0ad444f886e 0x1d3621c83048e97))))))) (q (q (q (q (q (q (w 0xa723a7c03d0cdd 0x1d4e25387518456 0x15c23aac01d0731 0x1c4c2164757891a) (w 0x9e438185748e27 0x148420681b90e86 0xc541ea845f08c6 0xd6a3acc443096e)) (q (w 0x1c542c1435b8992 0x1ba422d83048993 0x1d6e05b839288b7 0x1d761e983d50571) (w 0x1c4a3afc3570775 0x1c4e2a983e906ae 0x141222dc3e908b5 0x2541b84761827e))) (q (q (w 0xb0c3b1c3970722 0xb0c20583fa8ecb 0x1da609483de8ecf 0xfea3b5c3570779) (w 0xb0c1cb476d8586 0xb7c16d845e8edf 0x118c17284608ee3 0x1dd605b83968ee7)) (q (w 0xae23bbc1f908c9 0xfa421647798886 0x11fc1af84708ef7 0x1dfe24084728efb) (w 0x136213bc2770015 0xb0c1c844d98972 0x1e0e09a82988f03 0x19423c2c18702f9)))) (q (q (q (w 0x3f435047878586 0x1e2e3ab85868f13 0x1e3620082df07f9 0xc123c7c33907c1) (w 0xc161f4877b0622 0xe423c8c2cd072d 0xba431f47718ee2 0x10e43b8879385c6)) (q (w 0x120410384728ee3 0xad416d87628f2b 0x1d9615a87648f2f 0x1e661e783cb0571) (w 0xf7a3cdc0bd0f21 0x124c2b8479d8672 0x8c0be479f8b0a 0xe5a011c3fd07f6))) (q (q (w 0x8a3d0c2c30752 0x104c15c47a38e32 0xea41d282b88f4b 0x1ea620783fa8f4f) (w 0xb3a3b6c40f0ed9 0xae23d5c3fb05ba 0x18423d6c3b1075e 0x1d0a308c37d062a)) (q (w 0x90c25547af831a 0x1ece20487a28f63 0x1054230818d0955 0x1d842ba47b58872) (w 0xa0414187428ec3 0x132620484c88f6f 0x1c4e37686e90e25 0xb743d583890aa5))))) (q (q (q (q (w 0xe423dcc61f07d2 0xd942a987bb85be 0x1efe1b584768f7b 0x1bb2389c2e90e25) (w 0x1c4e18e87130f72 0x128c376840f08b5 0x11e418e83b90e26 0xea430f86f488b7)) (q (w 0x1bd2389c2dd05d2 0x1c4c25187bd081e 0x11e422d857d0ca2 0x15fa22dc78b0f3e) (w 0x1d7c23844c98992 0x1ddc37d85748deb 0xce419d858309ce 0x1bd2389c3d90666))) (q (q (w 0xbcc1fb86f58152 0x1324389475f8b02 0xe6c1d685050ebe 0x13263cf878b08f2) (w 0x1324389c71b0af5 0x4ec2ba44c988b6 0x1edc3a1852104fa 0x113c25b4521843a)) (q (w 0x129c19c83df0a42 0x11e42518403032a 0x1bd2227c78b0f3e 0xbcc22785830812) (w 0x1e7c23c84a30b02 0x113e22d84c90f16 0x85404b825d0419 0x13261e687a688b7)))) (q (q (q (w 0x113c2be87130f16 0x16061cd83e08aeb 0x194237ac3150571 0x19423afc3650f76) (w 0x12542bf87b7881e 0x11e4251875f0af6 0x1e7c227857d0aea 0x81c23a444f8f16)) (q (w 0xe6c38b457588fa 0x1d1c11e87608afb 0x13c042457f8e86 0x119421e87ae8e2f) (w 0x9d41eb474788be 0x12da3afc479096e 0x15fc2908761888a 0x159e2b384708f17))) (q (q (w 0xb4a3d7c2c707f5 0x1942169c32905ba 0xbdc15c47b98762 0x19160c086448f77) (w 0x18961648625072d 0x1ef615a84830d79 0x19ba3e0c37b0571 0x12da3e1c06500c2)) (q (w 0x15fc29087c58882 0x1c061cf87008f8f 0xcba3e4c4af0945 0xb1c32386250e9e) (w 0x1d3c04a83968e9f 0x1d8a3a7c573058e 0xcb23e5c2b5057a 0x6c0be47cd8076)))))) (q (q (q (q (q (w 0x1f4615a83d68f9f 0x7760ee81e10971 0x14120f0c2bd0aa5 0x12e629c874f075a) (w 0x1f1e25381950f8d 0x1f1c1d684990af5 0xf7429c85050ae2 0x1cec15c47c788f2)) (q (w 0x14141a28349075a 0x1c8429c84b909ce 0x1f0c0df80868e43 0x14841768369096e) (w 0x65435e84710afe 0xeb405484a70946 0xcfc28284b909ce 0xf6409485390666))) (q (q (w 0x160c227857907ba 0x1e7c2c387c708f2 0x139e18886aa8973 0x12e63ab84b90e25) (w 0x1d3c199872107bd 0x14e617f832c8a43 0xe422bfc47b08e1 0x14842bc41e183c2)) (q (w 0x161c25c839b089e 0x1c6c2bd86ed0f3e 0xc4c22f44b98eae 0x14861a184090c8e) (w 0x1a1a2c1c2f70651 0x189427246878686 0x1ba415c84310686 0x13960f0836906be)))) (q (q (q (w 0xe4a357c3470d5d 0xacc39546e986d2 0x12ac23e87468ddb 0xbfc27247138946) (w 0x1894389866f0826 0xd7c34381e106d2 0x2a42b341e183c2 0xadc3ac86ed0e5e)) (q (w 0x1e4c35544e58566 0xec438085048cdf 0xe6c27286aa8e03 0x1c0437f84790afa) (w 0x15e41cd857d0af6 0xde42a944e5889e 0x154c05486c48aa7 0x104c38e83430572))) (q (q (w 0xf722a9c4790946 0x11e425381950f16 0x6e425b457d89ca 0x110c3a186ff88c6) (w 0x1df423982b9042a 0x65425381e10152 0x11e425184130e3a 0x111437f41e18aa6)) (q (w 0xe7c282823d0e86 0x154c2be81e10af6 0x11e427284a7032a 0x15e425c879f0b0e) (w 0x1cd419741e1889e 0x1cda227c2c70c8e 0x83225cc2b3057a 0x10e43b944e5842e))))) (q (q (q (q (w 0x7863ab81e08a0b 0x15ca2a9c40f0945 0x15f61638397012a 0x161e1fd82e90c45) (w 0x1bfe20882450955 0x1dd2380c2bf0f51 0x3c409347138c42 0x1c8615e83908e37)) (q (w 0x1f2422f472b86ca 0x1cd624284a68e5f 0xc5425b83810571 0x1d3e30884a28e8f) (w 0xae23abc481096d 0x19ac169465b8cb6 0x90425542d38632 0x7c04a815a8eb3))) (q (q (w 0x18dc16385fe8eeb 0xc341ba82128f17 0x44408781830362 0x4460788556821f) (w 0x12720c1c2370b39 0x76424e41b18672 0x8de1f484348427 0xc3619883450611)) (q (w 0xb241cb83770c51 0x3cc08843758d66 0x12761cf83e08223 0xa6a372c6e50a0d) (w 0x8d414c479f83b2 0x2c2ab423584c6 0x7443c247a9801a 0x1c3d441d18036)))) (q (q (q (w 0xdfc1bb84708f0b 0x1f0e148853a8f53 0xcc23e3c3e90f51 0xddc1b647c980da) (w 0x1f56039832e8fa7 0xc2239ec3770e79 0x63c00b47d7861e 0x4200bc0870116)) (q (w 0x46046819705da 0x1f6603280610aad 0x1efa3edc2e90571 0x11ca3dfc5570c76) (w 0x118a3eec20708fa 0xbcc1df47df8372 0x2443528556877f 0x8e411f87848fc3))) (q (q (w 0xf3415f82b88fc7 0x1f9e09c851c8fcb 0x10923f4c0750659 0x1941974425833a) (w 0x5cc0e347eb8592 0x1fbe1a383288fdb 0xe5a3f8c6110c8d 0x10a23f9c3910eea)) (q (w 0xc3c1a947f5833a 0xf1c1bc86f48fef 0x11c410d820c8ff3 0x1f5c19747fb88ee) (w 0x189e313832e8faf 0x11da168c2dd05a1 0x86c23b47fd86ca 0x11da10dc36508e2)))))))) (q (q (q (q (q (q (q (w 0x1ffe1b2821b041a 0x158a355c6d10d55 0x5f2400c0bd0176 0x200e1fd84010316) (w 0xe5a402c13f0a25 0x201e16486b306ee 0x1aaa404c2f10851 0xd9c405c3930d62)) (q (w 0x2036161880286cf 0x140a407c2e907fd 0x1002408c5110176 0xb6c3fc4813858e) (w 0xae240ac331065a 0xb1c40148178586 0x12dc18c83d69033 0x13ae0ed84ea9037))) (q (q (w 0xd5240ec1d90e59 0x189c36f481f862a 0xffa313c2c70d46 0xb7c1cb4821858e) (w 0x4041b3482385d2 0x20960ce824c86cf 0xe641c9801d05a1 0x6c00e840085a3)) (q (w 0xe4c16186aa904f 0xde41b746ab8732 0xc00480c086df 0x70e0b981c29053) (w 0xff234ac2c10d29 0x804126482b8812 0x20b615f880e849b 0x129a417c1d70535)))) (q (q (q (w 0x104c22f48318702 0x10bc22085369067 0x6541f7821504b6 0x1e9c2b34835894e) (w 0x11cc12d84350786 0x129241bc47908e2 0x20d441b83ef0fb6 0x11e423984710136)) (q (w 0x10cc12c820c8fb7 0x10fc25b8311042e 0x110413984b684b3 0x6541f782150a6e) (w 0x1ea43ed4433894e 0x11c404d82590866 0x10d212cc47908e6 0x138a189c42f0626))) (q (q (w 0x13c202dc05b00ba 0x15e02d854300ae 0x13b202dc0510119 0x1782219c53f0266) (w 0x12a23edc5930932 0x14fa254c2e305ca 0x133241ac5b500ba 0x156241bc00b000e)) (q (w 0x20e6006800b000e 0x20ee1e2837906e1 0x34003800b097d 0x2c006855a907b) (w 0xcec1ef483f800e 0x62410a82489083 0x210e1f484008493 0x10ba422c37906d9))))) (q (q (q (q (w 0xcfc2ed48478882 0xe8428948498676 0x10e4230484b8bea 0xf1c3688306909b) (w 0x214623c84b6909f 0x214e25b83190895 0x21561c986f9017d 0xc5c172845706a1)) (q (w 0x215e0c6846086a3 0x118242cc02d01b5 0x11143ef485b8812 0x217618a83528fbf) (w 0x217e242826f096d 0x2a43ee848f0a9d 0xf5c1be871d0a92 0x119420986510eba))) (q (q (w 0x217c21c8319090a 0x218e22b874e90c3 0x219628086fb0a7d 0x12941cd87ad0476) (w 0x218422c84850946 0x121442f831910c6 0x119e0c6846690c3 0x65425584af10ad)) (q (w 0x9144324863882a 0x117a432c39b0482 0x184443284a5095e 0x218e41e841510c6) (w 0x124c29d486190c2 0x11e4433c54f10cb 0x12142514869832a 0x1d74348851c90d7)))) (q (q (q (w 0x8f429f8501027e 0x129c209822b0476 0x21a441e848510d6 0x14fa348c8610a7a) (w 0x110c25b82790e06 0x1d741be851d0572 0x1054209849f107a 0x1bea24fc6910736)) (q (w 0x140411d853f0736 0x218c24284a5047a 0x71224fc49f0d22 0x904252469180ae) (w 0x218e1a782b890c3 0x962434c7a70fa5 0xb7430f486b87d2 0x21ac32b486d85d2))) (q (q (w 0x106020810c90df 0x107a438c2fb0659 0xb7c382487385ca 0x8ec41e48758722) (w 0x21bc2a748778482 0xacc184861290f3 0xe4416f84aa90f7 0x4d40a084e290fb)) (q (w 0x20431080e290ff 0xb74273488180a2 0x18d2441c32f065a 0x220407185910f5a) (w 0x192a040c0510102 0xbac06c80870032 0x1fc19640d98766 0x18843f583110fc2)))))) (q (q (q (q (q (w 0x18441be80d90c22 0xa2c15380810236 0x4c04187e08767 0x1fa009c0dd01c6) (w 0xc44086832d0122 0xecc35287ad079e 0x20408d80130c22 0x4e143828b054e)) (q (w 0x165c2ca83050b35 0x164c17984950922 0x1e6418c805d0daa 0x1e1405280130b1e) (w 0x7e40f681f30b32 0x15c414f82a1054a 0x1fe145853b0512 0xb4a041c13307b5))) (q (q (w 0xcec2cc858f09ce 0xec41cd8083067e 0x1e12041c7ad075a 0x13a2169c1f503de) (w 0xa2c29d807f0106 0xeb42c887ad0762 0x1fc392852280ff 0x163a03fc28b0a76)) (q (w 0x148a041c5990672 0x4bc38543b38eba 0x1fc283828b0a76 0xcfc22a407f8c22) (w 0x16640ea863589d2 0x1214169464b83da 0xa8403f87348dab 0x192e32587848e4b)))) (q (q (q (w 0x100c0c886d50e4a 0xa8403f84a70956 0x192e169864a80ff 0x75432581f30c69) (w 0x166a31ac2d30b32 0x10dc2cb8661090e 0x7142298199033a 0x15c436684e9067e)) (q (w 0x7b40f987848c97 0x192c20285948cc3 0xb4c2cc81d50c6a 0x167414385890cc2) (w 0xa24145853b00fe 0xc3c18b843085a7 0x18d6073824e880b 0x163a325c0a501c5))) (q (q (w 0x192c29146cd80ba 0xf7c097812b0a0e 0x148a173c33305ce 0x1844173875d0e1e) (w 0x14ec16982a10666 0x13a2173c2a50516 0x1e7419d859903f2 0x1e2c2c746d587be)) (q (w 0xef41ab83910daa 0x1c9603f83dd0ca6 0x1c2c39286510b25 0x19a404a87d88e4b) (w 0x18941978391072e 0xe6c329858f057a 0xa2c14483dd0daa 0x1c94329c2e700fe))))) (q (q (q (q (w 0x148c32987988dab 0x1b5407780e70b26 0xa2c29d82870b12 0x192c1d580d88ca7) (w 0x36605282b5005a 0x10d42cd83e90bfd 0xbcc01f8597090e 0x24436c8041021a)) (q (w 0x1e642c9871f01ba 0x2042c7811b01b2 0x7e405285990026 0x4ac27485070a46) (w 0xb9c3298133025e 0xa1c2c4829f0542 0x14ec169807f0b3a 0x1fa2009c2a50516))) (q (q (w 0x10614582890dfa 0x1fe133813b0535 0x20605880b50aad 0x1cf206cc1bb02e1) (w 0x26441d410d8716 0xa7e43f843282e3 0x20ca150c00d0a6d 0xb8c3cb42a5868e)) (q (w 0xb9e1d4887c85a7 0x1ea1adc2ad06b5 0x1f2a03cc0790006 0x643aa407b8752) (w 0xc002810a8867 0x194e09b85268a6f 0x107e1fe878d083d 0x10bc21680430351)))) (q (q (q (w 0x67e26c819e885f 0x12fa26cc2230949 0x136a36ac07100da 0x1c96003800b001a) (w 0x2fa213c2f3084d 0xbb4018473d8122 0x2c00681608eab 0x340ad4797800e)) (q (w 0x13ec19e85dc8f97 0x1fa61b28470867b 0x1b3a41dc3650df1 0x1e742a646cf8602) (w 0x120c1be84a690fb 0xb9417184aa90ff 0x22163b584749103 0x1e5a443c1db09c5))) (q (q (w 0x218625288610476 0x2042444c247094d 0x140a408c383017a 0x222e003800b001a) (w 0x34005800709b9 0x34003815c89bb 0x2c003855c911b 0x12c4230455d801a)) (q (w 0x184423244b1894a 0x7d420a888f8956 0x110c3a384629123 0xae2449c4830572) (w 0x224c25b844310fe 0x129243fc88f0826 0x223e43f84b708b2 0x8a1f3c3e70849))))))) (q (q (q (q (q (q (w 0x124c00948938812 0x11e4242800d106e 0x21fc0f78891111e 0x223e101882490ff) (w 0x223c3a1c2890e85 0x20e4130868f09ba 0x197c41b815d04d6 0x2c00387970542)) (q (w 0x21fc13c827d001a 0x21fc13c827d0f0a 0x223e23c84a484d7 0x9ac0fa84150961) (w 0xbcc36c426b90fe 0x10443b855d0963 0x90412180110516 0xc2402982a30476))) (q (q (w 0x20e4328875d0ac6 0x11642098457050e 0x1c21c84dd0886 0x904222800b001a) (w 0x1d0a020c26b0476 0x9ac120823b088a 0xf9c143883880a7 0x14c0e080230996)) (q (w 0x137432f84cd0082 0x2c150800d000e 0x10dc21c84450f2e 0x10613582410476) (w 0x1e14029c4970995 0x1c135823b0482 0x2c13582410476 0x34135823b0482)))) (q (q (q (w 0x224c13582410476 0x8ec12087970382 0x90411d874304d6 0x1a7c37c42a384d6) (w 0x118425087608613 0xa8c13e81ef04d6 0x125c2fe40418082 0x2bc055851084d7)) (q (w 0x16240ce85968157 0x4e409b84de815f 0x141c05685908547 0xe841ec40ab8156) (w 0x3400384ca815b 0x3441b43e78016 0x12860ce861488c3 0x202a26ec34b08c9))) (q (q (w 0xb8c30645fd86ca 0x68c423469f85b6 0x8bc09682988347 0x1d6620887588e87) (w 0xae2405c05d038d 0x12642f548378e02 0x183c2df48398926 0x5d42fc460f8d36)) (q (w 0x1a6e0e386390b2e 0xe4a0fec18d03f9 0xfa42f248478126 0x19da43bc4971072) (w 0x61c011467780ca 0x21fe17e87748047 0xa62448c4090949 0xbdc21848958bda))))) (q (q (q (q (w 0x93a44cc43b112f 0x1ccc1b6424f844a 0x214431b436d88ee 0x11e42f687829137) (w 0x1dce3b986508f07 0x1bae133822f0dd5 0x11d43b5c0ef0ed5 0x15141e884b30bc2)) (q (w 0xd5c3c18474913b 0x15142f080ef077a 0x12bc44d47838b6e 0xf442f080ef110a) (w 0x22162a285a5113a 0x129a44ac4791129 0xa6411585ed0762 0x16dc13387830ca2))) (q (q (w 0x22142958267112a 0x14423c1c5b70b4a 0x221429587830dd6 0x1bae2db85910b4a) (w 0x17aa3c1c2670c69 0x169410082030dd6 0x15ac2f042038b22 0x14aa2b5c54507a2)) (q (w 0x15ae2a2856b0c6a 0xef41ee83590745 0x58c20384c10bd6 0x17b4118822d0762) (w 0x16442af85e30456 0x16dc07782d5018a 0x77c1798340818b 0x58c0ee84d102ae)))) (q (q (q (w 0x12f426782b1098a 0xf7c01983730616 0x94c36c83bd07ba 0xb5407780c5053a) (w 0x14ac1e8875d0bc2 0x15ac132826704c6 0x7042af85e30b8e 0x1912019c5450b6e)) (q (w 0x8a41ee826506e6 0x8d414e830b077a 0x3bc36c83df0e86 0xf443ae85e105aa) (w 0x8bc2af85e30b8e 0x3143c1852a818b 0x80c01985110156 0x15142db85910b4a))) (q (q (w 0xa442db8545026a 0x2ae12782988067 0xcb2062c13f0d01 0x15820abc613103e) (w 0xa24019416384fa 0x776199866a8067 0x1c420efc4370849 0x1372101c4630ce6)) (q (w 0x1642114c5e90cca 0xddc3bc422d892e 0x17a438e885b0ce6 0x11d414b81d503b2) (w 0x80623c8201044a 0x8962c8887704b1 0x80411288250bcd 0xcc2bd85e50b22)))))) (q (q (q (q (q (w 0x120c34342018b4a 0x16441008838846b 0x8062db822d0c6e 0xf941f484250bcd) (w 0x10dc1e983d10ace 0x20e42f2847910a2 0x99c2958261092e 0x16942db82010c6e)) (q (w 0x806019857b0b22 0x21820b1c27902c5 0x58e13e81630822 0xf940b181df10a1) (w 0x11e42f2865f02c7 0x11e40b141df8bce 0x179c0ce824c82c7 0xcc2bd85a510d6))) (q (q (w 0x8b42f2886b03be 0x1694019857b0402 0x77e2c888390c6e 0x5bc126c09b0419) (w 0x58c225865f08e2 0x11e442885e70632 0xcc2bd85a510d6 0x80402081df04c2)) (q (w 0x20e411685e50c6e 0x10e423140338b22 0x77e1be820282c7 0x8060d981bb0861) (w 0x118c23284470f49 0x93e1a688628407 0xba43ae42038406 0x12da129c4c1111e)))) (q (q (q (w 0xd3c23242638d32 0x121442942658816 0x6c60ec81b08563 0x8a60ec822909e5) (w 0xef216ac40d09b9 0x1852185c3dd070a 0x1e742cc434183ae 0xd663ce8600869b)) (q (w 0x6f60de81b910b5 0xe162ca84090b31 0x13e2017c2ed005d 0xbb642484f10672) (w 0x16521d1c41107fd 0xed21dec499092a 0x129c252837d05d2 0x111e366853a880f))) (q (q (w 0x60e34181830a0d 0x8ce34182330a15 0x129a225c00b1119 0x225a24ac485047a) (w 0x1eec21644b7887e 0x7c40fb82a0897b 0x133e0ec8706898b 0x1662268c1d70d6d)) (q (w 0xc0421844f98362 0xc2e077830a8a57 0x157e291848d0a69 0x18122b5c4090955) (w 0x89c405457b8d0a 0x11922f0c29d0b4b 0xa0c42845e3881a 0x7dc16a42838882))))) (q (q (q (q (w 0x17ae023808685ab 0x17b609d814109c1 0x185611e847d094d 0x18d62c782310bbd) (w 0x8b61de822d0bc9 0x2c003800d09ad 0x91420884a4877b 0x154424485488bcb)) (q (w 0x1c00684d48c8b 0x4ec29446838016 0x11cc04d83ee8d0b 0x10fc25e409b88e2) (w 0x9cc15044bd8572 0x1ade23e84a48d33 0x1c9a366c12b0a4d 0x6cc22546d9833a))) (q (q (w 0x3424984cc8dd7 0x13363c280070016 0x1c1e249848f0b29 0x9ae383826b0b35) (w 0x1c9e13e82790f2d 0x164a3c1c48d0e49 0x13823d2c5f5091a 0x214a405c12b0266)) (q (w 0x153240fc16f04f2 0xa841b64825910e 0x16b40ce860086db 0x202c3f384e28c03) (w 0x13ae27585ac8fcf 0x202e2c4848d0b61 0x16fa250c4a109f9 0x142a424c517027e)))) (q (q (q (w 0x1402430c135025e 0x1822431c135027e 0x145243bc599091a 0xdb2442c507092e) (w 0x158a1b6c00d0f2e 0x158e006800b000e 0x221e097812b09fd 0x221c28081370a39)) (q (w 0x143c1d085de910f 0x13fc09e84e0911b 0x1e742f842a38546 0x4cc09e850089c3) (w 0x138c09784de912b 0x4dc2944895912a 0x4dc29848978a1e 0x7b4153489b8a2e))) (q (q (w 0xa8432f414d829a 0x227e1888044913b 0xe5a0a6c27b0299 0xadc1db48a18b0e) (w 0x9de13d82769147 0x9ee2ee833b09f5 0x191a450c2c71141 0x21cc2b9876510fe)) (q (w 0xb1c3d785870c46 0xdec3b14623883e 0xe5a439c2c70ae6 0x69c21a487f858e) (w 0x2c00387ca886b 0x1f1613e87c48f97 0xe4c1cc82dd076d 0x22961638628876f))))))))) (q (q (q (q (q (q (q (q (w 0xa9a453c1bb03fd 0x22a454c14b04ee 0x40c2fe407d80fa 0x22b624486049157) (w 0x1b523aac1970ea9 0x704307407380e6 0x1b5605b88108c1f 0x67a112c2250c6d)) (q (w 0x4c4417419f87e6 0x4c6098861687e7 0x13da0f8c1f10405 0x80e0ce860103b6) (w 0x73621881cd0659 0x204c450818b0c45 0x1e0415c44f78f5e 0x130c00081548c03))) (q (q (w 0x60ac8219040a 0x41f883f50849 0x7240d7820f0302 0x67431c86d904a2) (w 0xa84239400181de 0x20aac7c50f2e 0x218c29f400180ba 0x4f4276415990c2)) (q (w 0x167c09f85088303 0x8160308538835f 0x142a107c02d0eb9 0x1b3429f41818302) (w 0xfc61af84748433 0x14721fac1490235 0x86610c813b026a 0x10962da81350a85)))) (q (q (q (w 0x130e2dd81350a91 0x16f42dc856f0b69 0x156c09a84be8a3b 0x188e01680868a73) (w 0x1f32366c3d10a69 0x15a415c46d98086 0x12e634384b90ad3 0x9423b9c4b50ee5)) (q (w 0x1a1c194425184ce 0x25c04c84768f03 0x50409f84de8f9b 0x135e09d84d69023) (w 0x17b4293813909d9 0xbec3fc86c88273 0x201c1b886b28a4f 0x11fc1f845ed800a))) (q (q (w 0x1ace01e832e87e3 0x15f43f981611025 0x191c17f857d858e 0x540be48078c4a) (w 0xffc1778671039e 0x113a00ac40b08ca 0x6a2417c6470622 0x110c3a048a18db2)) (q (w 0x22c60358126915f 0x107a374c0bb0dd1 0xa7220fc15b02ca 0x205c30648b38306) (w 0x65435d8472902f 0x10243d548b5894e 0x22de14888188f57 0x16b245cc2db0721))))) (q (q (q (q (w 0x8cc2c548bb851e 0x22f634585b08467 0x22fe2c486930b51 0x7600e8019072d) (w 0x177e2ef84890bad 0x23062c584970b75 0xf7231ac6350531 0x13c4287888d027a)) (q (w 0x165c2468604827b 0x231609a85b89187 0x231e2da814109e1 0x23022a3c8c50a8d) (w 0x16e2462c885027e 0x6742684805900a 0x232623e871c89a3 0x199a2a5c5650a95))) (q (q (w 0xc441008667862a 0x233624b85929197 0x16ea3b5c76b0c01 0x230a467c5c30912) (w 0x832468c6570962 0xcdc1ad48d386d2 0x163a19ac373066a 0x165a19bc5d7092e)) (q (w 0xfba1adc5f9092e 0xfe423843738126 0x4bc3ce48d58946 0x11cc11d88d291af) (w 0x150a469c4a708e2 0x125c2cc48d98e1a 0x125c27448db8bf6 0x235646a839091bb)))) (q (q (q (w 0x1912394c01d0e51 0x23342f748df8e1a 0x233616180148bdf 0x195a46cc8d90ba9) (w 0x23443d248e18962 0x17e645685f891a3 0x157a319c2c50c65 0x157a30cc65d0c32)) (q (w 0x1864456c65d0276 0x2b230cc66703aa 0x119429a84ff0666 0xa7414c81d504ce) (w 0xfe432e88ad0306 0xde436283910eb6 0x2b62ff861907ae 0x2334389834f0279))) (q (q (w 0x4f61ea875d0586 0xf722b2c5651185 0x212e2b286199096 0x20440ce86dd0b71) (w 0xf941a7884b1186 0xb0c3b388cd0e26 0x18041ab813d0eba 0xf4c1ea829103c2)) (q (w 0x1bec28740ad815a 0x2b605685fe827b 0x22b4324879d10ed 0x4f2056c0ad0dbb) (w 0x1d741618713111a 0x159209ec3d50b6a 0xf541e9860106ae 0x201430c413d827a)))))) (q (q (q (q (q (w 0x1d7416187130acb 0x17fc05683d5027a 0x10941338634815b 0x2b446885b50a52) (w 0x1096466875c827b 0xe4c3fd809308ed 0x186637784248a53 0x12c632284b10bf1)) (q (w 0x2b409e86490c32 0x237c1ab85288bf3 0x1d741a784250152 0x2b414f813d0496) (w 0x152a2fcc7a50bf2 0x18041ab88d90e1a 0x177a2a5c3d507a6 0x4f4056854b0962))) (q (q (w 0x17c42a3879c827b 0x2b42fc813d0baa 0x4f60f58264815b 0x12c604f80b301b5) (w 0xa442a3c80d0571 0xfa43cd83190efa 0x1dac437454b860a 0xc141f483190efa)) (q (w 0xc643be83d68bbf 0x1f422f8c30507d2 0x17c42ff45f98566 0x17fa30cc0ad0c03) (w 0x175231ac0ad0a96 0x177c21c84e189c2 0x2b431a85ff060a 0x177e3ce86088bab)))) (q (q (q (w 0x192a0c0c8110301 0x62c12482a1005a 0x11cc14f81590c3e 0xb0c2008441095e) (w 0x4a418283e90a96 0x175430c875d0bfe 0x2dc12340ad815a 0xfe440d8397043a)) (q (w 0x13041f7865f07e2 0x1ba423c81950946 0x2a41f784728317 0x130423c86e90316) (w 0x92617683de8317 0xe5c06680cb011a 0x91c1f7865f07f2 0xc6c10e82850372))) (q (q (w 0xde41eb881b062a 0x65420488d506d2 0x2b423c84a30982 0xda41f742ed8496) (w 0x2a4382830588e6 0x17e423c84c105da 0x62c10c824b015a 0x21d20c5c0ad0496)) (q (w 0x1d7420780a9060a 0x128c260824b0316 0xa120c5c0ad08f2 0x206c28f821d0cea) (w 0x130423c824b0bf2 0x1e7419b42ed86f2 0x46c023818111b6 0x584140821f01e6))))) (q (q (q (q (w 0x2f408f8259048e 0x47e1b4886b0e26 0x1384386887d11b1 0x96414187968503) (w 0x47c1408159047a 0x1d7420982df1046 0x21d41ab82ed07aa 0x654260818b10d6)) (q (w 0x2b605684790946 0x47e46188e10c91 0x2b40c5c28b0f4a 0xe5c00f88028503) (w 0xbb61f482c30f1a 0x17fa182c6010501 0xf541e982b905da 0x2b41408289060a))) (q (q (w 0xc1636d86568503 0x103c1fc86bf0571 0x1f1442880a90632 0x234c11d87970e4e) (w 0x11e426084a3032a 0x2b612580ad0502 0xf72140c6850b69 0xfbe056839b115a)) (q (w 0xffa08fc291023d 0xba416e81d50386 0x674308875d03be 0x47c0f085ff1186) (w 0x159208fc3ef015a 0xf54337811f0c42 0x21da08fc0ad07de 0x2b41cd86490e2a)))) (q (q (q (w 0x180408fc18b023e 0x1d7443685fe8317 0x47e056811f0316 0x85c14281b903bd) (w 0x92c33580a90cbe 0xc6418a84791036 0x2b408f837d07ae 0xa0419c88488317)) (q (w 0x62c0cec3dd07b2 0x2b408f83ad0736 0x70e44b83dc8317 0xf741ec83391135) (w 0xe6c0c580410386 0x62e056811f075a 0x144c1cd87230a59 0x70e056811f075a))) (q (q (w 0x47c1d4875d0315 0x4a41ee418b815a 0x6a402f803f024e 0x1c3424f81cb03f6) (w 0x85c23a8357021a 0x10b421886750f2e 0x92c31f8163082a 0xe6c0ce84790736)) (q (w 0x221c1ee403f875a 0xeb41cd803f0516 0xc5418c83110386 0x11e41be881b07ae) (w 0x1d74056811f0316 0xfe056811f0752 0xf72056c84710a9 0x3b41dd8321066a))))))) (q (q (q (q (q (q (w 0x5e41d140ed877e 0x47e115862e821b 0x1c120bcc18907fd 0x16620c5c37906fa) (w 0x1e720bac5fb02ea 0x65444441c3827e 0xa061bc83810aea 0x14f2174c79d0b59)) (q (w 0x125c2d443358db6 0xcd619a85a28747 0xeee292813b0e15 0x4ec1dd871d05d1) (w 0xf6623c859f0a4a 0xf543ae87a70aa5 0x202c23c83a307b2 0xf6601f85890b46))) (q (q (w 0xcd21f7c03f1015 0x14942d385ab0516 0x154c1d14335807e 0xcd41ea875d0f4e) (w 0x16241ec83ef08f2 0x21b41764335807e 0xf66063811a85db 0x8ac21c867f10a1)) (q (w 0xeec09d84c10d7a 0x167c23c85f90a4a 0x104c0d782e88777 0x1e5c26084a3047a) (w 0x1d7414187a7082e 0x96423c83bb07aa 0x1c2435e41af90d6 0x16b419c84790bf2)))) (q (q (q (w 0x8ec0aa42e98082 0xba43ae841704a6 0xfbc23c886b035e 0xfe01f85a3066a) (w 0x157a0aac315115d 0xfc14788c3060a 0x1bbc23241af8c92 0x9843b08563081a)) (q (w 0x81c14e829903aa 0x5541eb838107e2 0x6bc2fa85b90462 0x1b7401f828f0432) (w 0xa3c36d853a82ab 0x163c2cb85930a46 0x18042ff803f02aa 0xbcc02e80ec82ab))) (q (q (w 0x17dc2fa86050aa2 0x11a41c1828f091a 0xfc14681e10c92 0x10941d586e481db) (w 0x13a42ce875d069e 0x163c2ce84f91082 0xfc14681e101da 0x17fa076c5ff02aa)) (q (w 0x1d74076828d05da 0x1542076c155007e 0x4d429d4155826a 0x6bc2468154835f) (w 0x1974076803f051e 0x1072076c03f050e 0xfa174c4390e8e 0xdf414042ed851a))))) (q (q (q (q (w 0xa8e15182488503 0x223a182c28f007d 0x197c150841508ce 0xa8a19ac66b0152) (w 0x223c0fe8193011a 0x222a0a8c1510822 0x20fc341855d0386 0x197a0e1c27304de)) (q (w 0x70c0a880a904aa 0xc5418d8305066a 0xf5c25a826f04e6 0x11e401f82811036) (w 0x206a0a8c2ed01da 0x2a40c5865f0d32 0x17e40768479007e 0xa063cb889c8387))) (q (q (w 0x23541bc881b04e6 0x13040ca823d0386 0x11e401f8151075a 0x105422f415181da) (w 0x6541cd83ad033a 0x9bc13983150f2e 0x62c40d83d7096a 0x17c423c803f0bf2)) (q (w 0xa1c076815104b2 0x3ec08d4151807e 0x18cc06380cb02be 0x197c45a820b1046) (w 0x94c42980a9037e 0x1e9c251840f0826 0x922065c47904ea 0x44c08b8011053e)))) (q (q (q (w 0x8f40fe825f051e 0x10ac3cb828d040e 0x105c06582590882 0x128c209835104a6) (w 0x1d7423c83d50f4e 0xf4c3af828704ea 0xfc076815107aa 0x1234249860a8023)) (q (w 0x166c243859c807f 0x80423140cb807e 0x1aec23a40ed887a 0x44e23d8379094e) (w 0x15f208bc28903c1 0xd1403081518f4e 0xc220c5c6a30c8e 0x64197830f0f4e))) (q (q (w 0x20e4163807b0bda 0x204a0cec03f04d6 0xbec3d383eb0fe6 0xc0ce82c705ea) (w 0x6761358839007e 0x200c034861d09f5 0x4fc117860707d6 0x229428c852105ee)) (q (w 0xfc1d283ad0f4e 0x6741358839058e 0x1ec28f8572837f 0x9ac41c81bf007e) (w 0x7f6148854e8387 0x6fc2be82fd0385 0x6fe0ce883904d6 0x70e1f582891005)))))) (q (q (q (q (q (w 0xb1c2be87a705ee 0x80417f81c28403 0xfc0ce81bf0b82 0x6761358839058e) (w 0xeb41b880bf0dbd 0x1c741aa41bf874a 0x6fc3b18873056e 0xc004806b00c2)) (q (w 0x6743518647058e 0x20e401f807b04d6 0x6fe00e857c80f7 0xd14303863109f5) (w 0xeb43d387810a32 0xb1c01f839b074a 0x20e4135819d0c8e 0x1b4c0ed87ec8387))) (q (q (w 0xfac3c085270c0e 0x13ec2c2881906ba 0x62c3e4803900f6 0x70c2b9801d037e) (w 0x67432386a300aa 0x9ac41c803f058e 0x7642d2862e803b 0x13ec19e868c80f7)) (q (w 0x9f4266419d803a 0x11540ea82a70446 0x17740ce814f0672 0x100c2538759003a) (w 0x90c2b586070f62 0xfc1358839075a 0x39c055419d822e 0xa342d785330cda)))) (q (q (q (w 0x7f40ce85c10157 0x76e14881e08387 0x5f20fec28d03c1 0x1d9431983d10156) (w 0xeb437f819d0b82 0x219c01f840f07fe 0x20e413582c30e26 0x1d740e140ab8566)) (q (w 0x1d242d741c38156 0xeb43ad8357051e 0x19442f98839007e 0x806055875d0a66) (w 0x1c3c301843903b9 0x3a403d83bf0c0e 0x70c2c2820110ce 0x19443ae85f30a66))) (q (q (w 0x742ee826b0156 0x2ae01f819d0b82 0x1d72074c2610f3d 0x4ec29983970586) (w 0x20e413583ad016e 0x6742e080ab007e 0x70c09a88668387 0x2ae0ce85c10156)) (q (w 0xae40cec4830e39 0x119418b81c38f4e 0x75413281dd90b6 0x181c14e84fb0812) (w 0x20e401f807b0262 0x8bc00e85dd04d6 0x8060558519025a 0x102409e81eb03b9))))) (q (q (q (q (w 0x8040f08839007e 0x16020eec26b10ce 0x88e0558519025a 0x1464303812d0f39) (w 0x77400e85dd0156 0x88412341dd90ce 0x1c742b5810d0493 0x181c19182230576)) (q (w 0x13ec13d80590c3a 0x4b410081e103ba 0x9ac01f8295045e 0x1464433801d0bba) (w 0x10401f40598156 0x7446b85dc83bb 0x77430380ab0a32 0x16643380590b82))) (q (q (w 0xa442e0881d0b09 0x16405585190516 0x4fc14585c083bb 0x164055851903ba) (w 0x806340884c83bb 0x1e9c111c44310b5 0xfac1fe8719030e 0x4fc11784090402)) (q (w 0xa2c2e080ab0a32 0x9ac02c81dd0c0e 0xfaa13dc03f1072 0x4fc13d88930402) (w 0xa2c14885c1045e 0x102402c80ab0a32 0x9ac01f81dd0c0e 0x166222866a807f)))) (q (q (q (w 0xae2055c061065d 0x104c3e041dd9062 0xc8a100c4ab094e 0x208c20d427b80ba) (w 0x6160c2819e8547 0x36a01fc03f0b35 0x9fc153419f8ce6 0xc1630880e285db)) (q (w 0xc2606d86110119 0xc9218dc0610bd5 0xb74364432580ba 0xf8c2df42e385c6) (w 0xcf63eb8330866b 0xf8219ac33509d9 0x2ec2ad434f8666 0x19ac3764351817a))) (q (q (w 0xa9615286870572 0xfb421881cb10b5 0x60c119435587d6 0x8ce43a84a28307) (w 0xc443a643838e3a 0x1ed41f543bb885a 0xfbe20a86630e32 0x15e2077c0ef0781)) (q (w 0x13c446381e70c2e 0x157422281f110b6 0x12141f7819d0b6a 0xf062b5822b0e3a) (w 0x19ac3cb8443106d 0x12141e0868700b2 0xf0638e819d07de 0xf9c32f848f08c1)))))))) (q (q (q (q (q (q (q (w 0x1114206c7970542 0x103220bc72f082a 0x9aa206c72f082a 0x105c20687df10a2) (w 0x105e34d88be881b 0x9ac089875d1035 0x1254253821d0ca2 0x104c20a840d090a)) (q (w 0x1bba089c3c10e5e 0x2142206c34b053e 0x44a20dc66308ae 0x874253440d881a) (w 0x105442b84ac884b 0x1e1424b83e6882b 0x12d42598415084a 0xc9c3b4812687cf))) (q (q (w 0x83404b83730862 0xde436284750152 0x5bc25a84c10d0e 0x12cc1f38273036a) (w 0x1d1a0dac26b0666 0x1bcc3a343278872 0x10341a381b5046a 0xcda089c3c10226)) (q (w 0x1cb20dac1130782 0xb6c1fd412d825a 0xd2c2314235859e 0xcc1478544859f) (w 0xa1c01943c1826a 0x165a1e0c3c10b6e 0xff21f3c5e70932 0x6340c384a508da)))) (q (q (q (w 0x178c308841a87f7 0x12921fdc56107f6 0x1a1c23683af048e 0xfec0b580591126) (w 0x17a4116825f040e 0x18dc2c884970cca 0xebe019828d050e 0x13ca10ec21d09b1)) (q (w 0x8742b082d507e6 0x19942f48261037a 0x128a10ec545092e 0xcc43e982d587f2) (w 0x1cfc0048043102a 0x15d423e87dd0356 0x11d21f9c28d02de 0x104423d84a306ee))) (q (q (w 0x68436c844b0c56 0x6dc428425b84b6 0x95c2c888390c6e 0xd0427941b78066) (w 0xfcc0db81ab04b6 0x20e431b822d0332 0x16dc14785450b22 0xcc14681e1050e)) (q (w 0x7540eb82288357 0x1c7423687b2836f 0x17a410e83af04be 0x164441c8637045a) (w 0x78414385b7051e 0x8760d58033051a 0x11e4114c3c10ea5 0xcc14385b70c6e))))) (q (q (q (q (w 0x18da12dc5911072 0xd062c8883908f2 0x1c041a086510acd 0x20e412d822d0f52) (w 0x16dc14681e1036e 0x164424b8033050e 0x91c20343418c6e 0x214c224816b0f5a)) (q (w 0x96c1a0846d10a2 0x6dc41c825f040e 0xa1c2db828d03c2 0x18dc2c884970066) (w 0x3a410e844d0356 0xa340f083c1043a 0x3a601982870b6e 0x5ae2c882251071))) (q (q (w 0x2641e287d30451 0x3a412e847908ea 0x125c31b81b702d6 0xa1c2db85911072) (w 0x3a6019828d03c2 0xccc12785810e71 0x7540eb86d709e6 0x1ec2f485e10782)) (q (w 0x16dc0f080e90ba6 0xa3c143828d0a8a 0x18dc11683c10066 0xf7a074c5911072) (w 0x8ec35b416b867e 0x128c12484aa8357 0x81e3d684c0836f 0xac210ec6130ca1)))) (q (q (q (w 0xdf41da422582de 0x92611882988453 0x77a0e8c1d1065d 0xc4419441df8c22) (w 0x1b4c1b5874a84b7 0x18aa158c7f9078e 0x25c03a84750702 0xf1440181610202)) (q (w 0x25e19483310562 0x14dc1c0825d08e9 0x6c36987990572 0xac41e2809700de) (w 0x6e19483150662 0x25e143860f038d 0x71c0e4820309d5 0xd1c3698173012e))) (q (q (w 0xe411b87f903c2 0xca400d803b00c2 0xc8200dc33100aa 0xefc2cb409785e6) (w 0x80e1b2826a8393 0x173211bc66f0369 0x97615582af0846 0xf72135c43b0549)) (q (w 0xafc3f742a5873a 0x37e01480de8563 0x18fa190c14910b1 0x18ca1a0c1630322) (w 0x141419343818566 0x18ac34e416382c6 0xebe1cd878e873b 0x14521dfc14f0119)))))) (q (q (q (q (q (w 0x137a1e2c549025e 0x124401f43f3873e 0x1a8c17f83ea87f7 0xe1c19144159026) (w 0xdfc33983b48647 0xcba1bfc8910ad6 0xcc21c3c331061e 0xbd603882c905ea)) (q (w 0x44e18e87a70225 0x19a21dac7870151 0xf4410c441b8156 0x7cc11f82a68847) (w 0x76249801c884b 0x10920dac0410369 0x10411b414f829e 0xe7615a839c846f))) (q (q (w 0x1b2a20dc0030835 0x9bc3cb4425825e 0xc64428442b84e6 0x10f62598474885b) (w 0xe6408082cd02c1 0x11261b288ab0bfa 0x1fca225c62b0fd5 0x209c1638003114a)) (q (w 0x78222bc8191026 0xc3c181445f8fda 0xc3e1b984748607 0xb34200801f0729) (w 0xe5646e84f486e7 0x10061b4820b08ed 0x16220aac1550b85 0x52425843a38746)))) (q (q (q (w 0x119e21b84ce88c3 0x11b62c7881d0a1d 0xf1a239c0b30139 0x184432d436f86de) (w 0x734450448f86fa 0x12b60548730893f 0xec424a82450501 0x16fc19c85b4848b)) (q (w 0x12c61808788895f 0x17e410382830489 0xb5c08742458566 0x1a1c35986ae821f) (w 0x87c06d42d7857a 0x634006421f81c2 0x13362228696896b 0x7820cac4790329))) (q (q (w 0xaec13d44cf903a 0x13860ca828089b3 0x191c197803d0af9 0xaf43dd44eb8c4a) (w 0x201c197832d0f7a 0xf72276c31d036a 0xa6c14c83df021e 0xadc135410f84ce)) (q (w 0x11d422d84a684d7 0x1fe423d836306fa 0xbee17d83470d0e 0x116e1af83a70725) (w 0x205c00a83470021 0x13c63ae82b30586 0x1d7427880c50ce5 0x170c133853507a6))))) (q (q (q (q (w 0xc443238010818b 0x113c00844f1879a 0xd94354817c89e7 0xffc33881cf09e6) (w 0x19bc161840b0ce6 0x102e30884f10572 0x142a04dc09b094d 0x10ca278c4ff0276)) (q (w 0x10e41dd44f986ca 0x216c0c388928777 0x81c20341879056 0x65c017420788f2) (w 0xb1c17f87c8805f 0x21b415c41978afa 0xc9c31f44fb8f8e 0x13fe34f885c864f))) (q (q (w 0x2dc28583a107c1 0x2d409343a18b86 0xc4437e43e180c6 0x6433e4505862a) (w 0xbfc36c84308a2b 0x25404884d28a33 0xdec17c87808a4b 0x1121bdc3910402)) (q (w 0x1a9417c80490db2 0x2ec26d404980c2 0x4143ff4527817a 0x4162fe84490202) (w 0x11261b2828f0ff5 0x21da21ec4e50879 0x3a414c881d018a 0x17fc249803f0932)))) (q (q (q (w 0x10a2062c48d0b86 0xf9414782910af6 0xbc418086050892 0x2ec2938103078e) (w 0x12640748365020a 0x12342ff8493007e 0x3cc02f81268533 0x3a414c80108893)) (q (w 0x149e249803f0932 0x149c296c0670c4d 0x146c05b814109fa 0x17fc24c80e9027e) (w 0x149e246828b0b86 0x124c01f852d0021 0xa6424c80e9016e 0x189c00845338bfe))) (q (q (w 0xfc24c80e90246 0xa6614c85ff0926 0x12342d886390c09 0x1da29bc1e103ae) (w 0xfa43448457104e 0xa6409380550a6e 0xa3c2ff853309fa 0x123414585c30522)) (q (w 0x2dc249803f08b6 0x1fa14cc49901d2 0x50c27e855f03ae 0xa3c2d88299028e) (w 0xa2c2e1829103c2 0x60c0624143891a 0x78429381430a36 0xa3c148828b0b62))))))) (q (q (q (q (q (q (w 0x12342a880c5891a 0x10241d4848e8287 0x31424c80e9028f 0xa6420486628533) (w 0xa66249803f018a 0x102411187a70cc5 0x1f2c3cb882a8447 0x79c0f782928a4f)) (q (w 0x15ac464818d0a4e 0x92c14c8223028e 0x12640748493007e 0x8e01183fc828f) (w 0xa240fc84a103c1 0x1e1c279422383aa 0xc6422c80d907fe 0xa7c392848104c6))) (q (q (w 0x7ac0f481e7039e 0x3a411185c30526 0xa642a8824b0932 0xfc1f4860503aa) (w 0x36624681470926 0x20641af837d06e5 0xfc328801108ae 0x3a406c87670926)) (q (w 0x11740e842238932 0x4416387af1026 0x7a40f387250436 0x126407480d90446) (w 0x12340a38493007e 0x7461c382b881b3 0x13ac417886d09cd 0x88e00882c70652)))) (q (q (q (w 0x88c34386110e75 0x3640ef42638022 0x14a41fc846486e7 0x36412583730c1a) (w 0x1264074826306ca 0xdce3778493007e 0x14d427e82650f31 0x98c1b9812b0266)) (q (w 0xa640a3855101b2 0xfc24c80e9091a 0xeb43ad40d98926 0x4ac09b8549110a) (w 0x17fc24c80e9092e 0x132c0dd84b4826f 0x2a4258883308ca 0x128c110883b0a52))) (q (q (w 0x1e6420982e70752 0xe4085414786ca 0x21c42698525024a 0x14a405487710e0a) (w 0x1c2c0a383650d86 0x92c0a3852f026e 0xd9406c85ff092e 0x124c01f849901d2)) (q (w 0x1c1417d80a88217 0x42c308869f0a52 0xfc24c80e906ca 0x3642ff824b0926) (w 0x4de18784a68217 0x1844356868708f6 0x4418e81b4828f 0xfc06c85ff0216))))) (q (q (q (q (w 0x6ee24c80e90926 0x17fc24984ad007d 0x232c24f429981b2 0x77c18c82991132) (w 0x6ec1d487a709ce 0x3642ff824b028e 0x1264074810b0022 0x18920a3c493007e)) (q (w 0x15220ddc5050f4e 0x147c196806b0e1a 0x1a1c0dd84cb05ae 0x51c1ab836906be) (w 0x3a408585ef0022 0x125c249803f0932 0xe4a06cc0d90bfe 0x42e1af847b026e))) (q (q (w 0x7340d441378572 0xbdc21d80ed08c6 0x2312076c3431132 0x1c120a3c3c50516) (w 0x1c7c2eb41a99172 0x6ee06c88db092e 0x17fc0dd88750cc5 0xfc24c80e906ca)) (q (w 0x1a9426541bb8926 0xae42698525062a 0x20ec294872b0152 0x6ec26483650d86) (w 0x126407485ff0496 0x6ee24b8493007e 0x3640dd83a50f79 0x6ee24c80e90bfe)))) (q (q (q (w 0x17fc1d68497028d 0x3a20a3c49901d2 0x124c01f84990022 0x1522173c1bb0533) (w 0x13b41ab870d024a 0x208c17280a90722 0x198c35e809b05be 0x92c24c80e90e16)) (q (w 0x6ec2f7849701b2 0x124c01f847905ce 0x4941e242df8bfe 0xb9405484ed048a) (w 0x198c35e809b1046 0x126407482df028e 0x6ec24b80d90496 0x124c01f847905ce))) (q (q (w 0x2ec36f409b8bfe 0x1bc035816106d2 0x40c0b04147914a 0x41436880bd0176) (w 0x51c3d3829906ca 0x26c08e8143074a 0x12640748493007e 0x6ee0a28448820b)) (q (w 0x1ffc08080bb0d55 0x115c008424586ca 0x26c12283a50522 0x92c08e8143020a) (w 0x12640748493007e 0x74616381d0820b 0xe42122c57306be 0x24c1cc424b85aa)))))) (q (q (q (q (q (w 0xa66238847507f2 0x77a16ac2f10dc5 0x102411a41df83aa 0x183c31c42df80b2) (w 0xb5e15a82d685cf 0x137217dc2c709d5 0x210c01f430f83d6 0xdce216803e865b)) (q (w 0x1444008c011007d 0xee428384990926 0x1e9c12243b9863a 0x1a8c36a839d05f2) (w 0x221406285110c4e 0x19c2838499003a 0x4de3d38136803b 0x18ac15c82bd0dc1))) (q (q (w 0x96612c803e873b 0x218c1dc801d0a1d 0xf44289401d9022 0xa5614a84f1003a) (w 0xf3c1e587a7102d 0xf163fe803e8773 0x142c14583d1110d 0xf8c27443f9852a)) (q (w 0x154409984fc885b 0x11de23b803e88b3 0x207a23dc28b0a75 0x190401f44818902) (w 0x12863d38734893f 0x142a256c28910c1 0x5040074295852a 0xd9401f44b58ab6)))) (q (q (q (w 0x826104803e86cb 0xfa23ec47d007d 0x11d401f447188e2 0xfa61f4803e88eb) (w 0xfaa26ec63b007d 0x11bc01f43eb88d2 0x11ae235803e88df 0xfa1b8c46906e1)) (q (w 0x11fc01f447988f2 0xd7e1af803e88ff 0xfa1b1c363007d 0xda401f436b86d6) (w 0x82e105803e86d3 0xfb2278c6a1007d 0x1b1c01f43ed88d2 0x1416234876289e7))) (q (q (w 0xfa287c739007d 0x1b1401f45118efa 0x1496399803e8a27 0x1d92294c77b007d) (w 0x183401f452f88d2 0xb4e23482d28a67 0xfa29ac7a9007d 0x1f1c01f45378e56)) (q (w 0x152e3ff803e8a8b 0xfa10dc21b007d 0x1efc01f454f8fba 0x5c623481708aa7) (w 0xfa2aec65f007d 0x1fa401f45619076 0x1596428803e8ac7 0xfa2b3c77f007d))))) (q (q (q (q (w 0x1a7c01f4575911e 0x15ee2fe803e8af3 0xfa2bec795007d 0x94c01f44c18982) (w 0x1616435803e84a7 0xfa27bc46909ed 0x1f3401f43f187e2 0x32e23480ca8b23)) (q (w 0xfa141c283007d 0x1ba401f459b902e 0xd5623483548b4b 0xfa1b6c36d007d) (w 0x198c01f45a78e62 0x6ae0d5803e8b5f 0xfea00dc01b007d 0x11a420a43fb88d2))) (q (q (w 0x15fe2bf803e882b 0xfa1b7c46906dd 0x138401f42818502 0x6560ca803e88d3) (w 0xfa258c4b1007d 0x98c01f44018802 0x102e205803e84c7 0xfa103c207007d)) (q (w 0xa6401f42238446 0x138627d803e8533 0xfa0a3c147007d 0x91401f443d887a) (w 0x42e085803e848b 0xfa27dc6c3007d 0x13fc01f445b88b6 0x13e627c803e89ff)))) (q (q (q (w 0xfa09bc137007d 0x1d5c01f43b98772 0x1206240803e8b6f 0x54201fc615007d) (w 0x213a0a8c009000a 0x109c2c745c186ca 0x3ac12844278b2e 0x7609f801c84a3)) (q (w 0x11ea2e9c2b31145 0x175e1ee85d58256 0x177629d828b0b15 0x175e291839b0bad) (w 0xe6c2eb87030b15 0x4c15345d78a46 0x17861fd80e88027 0x141c2c582430025))) (q (q (w 0x148a2f3c12f026a 0x4fc2ee407f80fe 0x162a2f6c507025e 0x177209dc13b0baa) (w 0x155a2eac1330282 0xeac23084490702 0x155a1d5c02d016e 0x11262248321013e)) (q (w 0x128c44084b307b1 0x21c172848b0b3a 0x1124040805f008e 0xeac074802d0222) (w 0x45419040818eba 0x1d7404083e1016a 0xec4245859c8103 0x1d741d580e90102)))))))))) (q (q (q (w 0x1b4c24485948103 0x13c38b83bf0f9e 0x167411c87e30cc2 0x179c144814f0026) (w 0x14ec0d7858b04fe 0x1754274802d0102 0x17b409d85230eba 0x1f0c2b840818252)) (q (w 0x4460658010816b 0x9840b141158c6e 0x58e0c681b68277 0x17fa0d7c0d91015) (w 0x1264074849304c6 0x98c13985a88757 0x124c22283ab0aca 0x126407480d9092e))) (q (q (w 0x15940dc87728757 0x15e426641b9888a 0xeac0dc85ff0ca2 0x6e6249849901d2) (w 0xeae11c823f0015 0x202099c133001d 0x103c2d743bf8926 0x26c0a1864f0f4e)) (w 0xae4040853d077e 0xf6614383d307aa 0x203a1f0c0030a8d 0x2dd85ba))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2312459644815663563120083932143647),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,119861197521010),(9,869298094524858422),(10,8892371093803142553798),(11,62871485144761566481203340),(13,69823546689005306451968114),(14,83568991150113),(17,1044962122311016622),(23,128102769434758),(25,14362820694),(26,6494024117452704669832),(31,1121515066619011186),(32,16712081601),(36,936862535705043083),(41,1035908187906162743),(43,927828394320977935),(44,1121528813870252205),(45,62871706577752443885592712),(57,932341339932188702),(60,927837191354318991),(61,34155069282441135797829663),(62,34564106502593652944883161886815764614),(63,702597279957565488),(64,442401),(65,131955220422710),(71,116560246309013),(75,481935193277063182),(77,15435522103),(84,15705358563),(85,936862535235281035),(86,7969961829223145652376),(87,1053944571010342955),(90,3624255518),(98,16644300855),(101,2031731),(108,16173719607),(111,65289410679054060817121415),(116,1753174),(118,8892389103253648261258),(119,409872651033993247),(130,119307682406455),(133,9187451444438664429682),(134,1121523314097250473),(135,247607957531442157015309459482),(136,136354073338062),(137,9187564034428946186432),(138,16644784334),(139,1581102),(143,833228057832972320),(150,292764215570325529),(152,292764765259030545),(153,5387097863744825597983),(155,9187446934790850691186),(156,105563586428961),(157,132506923171901),(158,1085494517279613073),(161,16643448862),(163,571996912696964135681015406706),(166,869295894763380881),(167,869298093518168209),(168,9187518998432672481427),(170,1116998271308333089),(171,1080977723579564174),(172,105563720712225),(173,91819019944070),(174,94018043199622),(175,98416089710726),(176,124804368777350),(177,75264192533143952402292888),(178,92918531571846),(179,95117554827398),(180,99515601338502),(181,7583563793),(184,14161240179),(186,1080990361922691111),(187,118211795427475),(188,1044962120432033961),(190,95668787273862),(191,126456253759655),(192,105563317993505),(193,136352327991353),(194,297137347494716231541116469282),(195,9187564045975429071022),(197,75264155635160452833616006),(202,136903694557298),(203,71032915271017248731816070),(206,1121528813870317781),(207,596747853951963501626255376520),(209,129207784399021),(212,8486475169637500330190),(213,1121523863517569138),(215,136355616604215),(216,4464621016030676115488),(218,136905372663886),(219,9187523502581048737944),(220,16174653495),(221,716158662482206859),(222,1121528813870096557),(223,8523368657784717566090),(225,9187564043225576079560),(228,1053892345885802522),(230,71335294263840300300902575),(232,8523364152535823220878),(237,1302574),(238,1121515068162900152),(239,16175013937),(240,1425454),(248,1121528812594897041),(254,1531950),(256,9187564034978970435768),(257,126458535796947),(258,1058460275534078091),(259,1121513968651141234),(260,99517816004722),(261,102816350888050),(262,102266662445202),(263,86321931624585),(265,4464621016580431929376),(268,105563720744993),(269,1017933926738862194),(270,120410416431246),(271,7969808679346279465096),(273,1040451375120121970),(274,1121528264315601077),(276,119311374549144),(278,1884374),(281,75264635318065312367788238),(282,8560329705974331482318),(283,1121528814138654798),(290,69823436044572410126647410),(292,544971293066715168),(293,75264635322574959376261330),(294,116010960453811),(295,132505379938449),(296,409863304178384925),(297,136901546975346),(300,136904970092658),(301,114363102503110),(302,15704358979),(305,1085494518420791410),(306,1085494517279621265),(309,9187564045424532250829),(315,869298643206905995),(317,360331405596942367),(320,1121495274805854322),(321,1121525511442636914),(330,105563317084184),(332,73753072219680453824766066),(335,105563720646689),(336,98968060395688),(337,8855486620552029077654),(338,8120885280),(344,1085494517682487497),(359,1085497266461343889),(360,8486470663288824971407),(361,981902930294153331),(362,111605732073489),(363,1085485721589457035),(366,127008157278374),(367,75264524642109967228846253),(369,1058466323519627465),(371,72542633375179229123436558),(372,9150670557278186832060),(374,869295894964732061),(378,8080642292017880490119),(381,1040450275608494287),(385,1053962173599563979),(386,7711567773113227837576),(388,435803256506617749804300730504),(389,409875398806208543),(390,579421832554398342737652990090),(391,1085495067438080145),(393,129207784546474),(397,62871780292669494613074056),(399,62127709175878),(400,65289410557456870878118033),(401,400868200961138702),(402,355825057190502431),(403,1085496718383448252),(406,1058472919313989746),(410,8855301925679783215136),(411,15436726350),(414,8634058125027579117706),(416,132506923434153),(422,131946697375776),(423,14026473504),(424,7932964730244871307328),(426,75264524664628514315952243),(428,1080992560543555616),(429,15705358442),(431,118211795902578),(433,120410819158130),(434,120410953375858),(435,986406526565662867),(436,118211661160562),(437,120410684416114),(438,8043744285425212391538),(439,8080637785666051260531),(440,981901281160478835),(441,136902956515442),(442,968387729405624455),(445,5050926654774266365506549070626955),(447,75264524642103368145567896),(448,118210990121095),(449,75264635367604908268863694),(450,1121524407836917814),(451,113813212414094),(458,15436218384),(462,7933054828629254725777),(464,614083246332618782331822932000),(465,15436562490),(469,869296444452053131),(471,119304595562528),(473,13422215196),(474,1053967122073051335),(475,9150553451042148909206),(476,9187519000632232222834),(477,1085496717980942542),(478,810742502202245148),(479,942113),(480,14362001441),(482,1017933926738837618),(492,869281600037462046),(496,69823804979456633365446795),(497,62128312811537),(499,15705227370),(500,129208120270962),(501,15705333875),(502,15436898419),(503,1121528813870317737),(504,118211795632242),(505,684626314170916880),(506,56825306493165181198278796),(508,120406724059160),(509,942167),(512,1017931725836279922),(514,129206643695786),(515,1121530461996646552),(517,8892371094353368219762),(518,75264524574545525981036622),(522,69823399115032921807872115),(523,8634112156668168364046),(525,7674777888649368551563),(526,9150670557827942711496),(527,74962256293718157952106630),(529,120409409437729),(530,5838725145),(531,8634004027399043727402),(533,124807254859944),(534,648580474654343200),(535,8707921672960638042284),(537,118211594018951),(538,1058470170803527819),(542,945859838080073842),(547,927828388281180175),(549,968390482009923719),(551,70730683825120790760251596),(552,544997684567400496),(555,8523413693781327339694),(556,1116979578671136801),(557,968391028141899890),(559,95668719190030),(563,1067415239395909679),(564,1121515066552057970),(565,134705409843314),(566,62265288029301453409869856),(567,124808731189362),(568,134155586912370),(569,64987511238522682488291475),(570,134154512908402),(571,124258908258418),(572,16712114290),(573,12952453150),(574,136905640812658),(575,16443416690),(576,1080992566382862450),(583,132506722181320),(586,136903694655641),(590,47834124779545),(591,136903291977842),(592,1121514518406955189),(596,1121530461661241528),(598,96217468248095),(599,1080977173152145472),(600,8670956121169920614514),(602,7084207329024163233825),(603,129206509478058),(604,614091105900292572029304602831),(605,118211527385238),(606,1058470171474780360),(607,711649014735487006),(608,136903694680178),(609,1035933478015516705),(610,1085466478256726161),(611,1080959577744744497),(612,136903896277207),(613,1035908187906162790),(615,6419975880146635980825),(616,3947959051882494025745),(617,1058466323049865370),(618,1080944184179867760),(619,5756041752418271633441),(620,896260311613825055),(621,1116972981198831736),(622,842271545871089778),(624,1058472920589369458),(626,103916332540050),(627,14564286664),(629,8523368657784785199302),(630,75264303213621040587071630),(632,986406529451376754),(633,124259512524914),(635,74962256293718162583183475),(636,986406525491798130),(637,986407080079573106),(639,8080642293117458972786),(641,684627416971264024),(642,8043753311868605218931),(647,9187564043225643262066),(648,124259244089458),(649,15168348274),(650,114363102060679),(652,1062978718636040331),(654,70730204155719025942855706),(655,14161633480),(656,9187564043225576104141),(658,124259109585010),(659,9187564043223227007144),(660,1062978720179503218),(661,1062978719373934731),(662,8523364149783822516369),(663,8523377665534265466995),(665,986407080079966322),(666,124259378307186),(667,8080646800015688802418),(668,7084261373319203307553),(674,1058472920589443186),(677,8338914727845094899826),(679,1121520564580032626),(681,68312389324379838768627766),(683,80273610948662),(684,837749804301860922),(685,864771402066083904),(686,136904365719666),(687,16644276252),(688,986407080079450226),(689,1099002568590942322),(690,136905036890226),(691,124256962101362),(692,9150670554528199868616),(693,1121528813870317752),(695,481935193411280922),(697,1040450275608510671),(698,136904768422002),(700,986406529921523826),(701,986406526230118514),(702,124257364779122),(703,1121520566325100658),(704,14563278880),(705,1058460275534569670),(706,136904970133618),(707,9150666051479267909830),(712,124255217016946),(717,69823546729544850863652978),(722,972895727683526770),(723,136904365981810),(727,136904768684146),(731,129754990026866),(736,70730241089747271422132338),(745,136354006147224),(747,14563901494),(751,1117024657036927008),(752,1753203),(753,1085494517749383337),(754,1121530463137374361),(757,62870046285209169762017416),(759,15436824666),(767,2031846),(775,1080969473349263407),(776,1777873),(779,292764765259038737),(781,6420237140058287759494),(784,119311441690777),(785,62871558931738411075223692),(786,972895730972352647),(787,1040449725315334286),(788,977397681265098894),(789,116562259992721),(790,954876934080757899),(791,508942495779250208),(792,62128312754193),(795,2031830),(796,481917598943272974),(798,16375980203),(799,132506923630800),(801,1121530463808848073),(803,1040449725382910154),(804,16644685902),(806,14362869824),(807,14362591262),(808,1794248),(809,864776894657339417),(810,1121530462063755417),(811,16644292638),(812,7084265876919165763648),(814,16644571200),(819,16174915760),(820,62871780463815627174445190),(821,1121528814205984976),(824,132505111175335),(827,1040445877024596103),(828,7084382987553988771984),(829,65289669010057027776749704),(835,132505379938511),(836,129207784038539),(837,544971292731113504),(839,132506923581610),(840,7600770206277518614570),(841,463901001410535438),(842,1085481323139809415),(849,1040449725315760270),(851,968390482010407111),(856,118211594494102),(858,118211594518678),(860,136903694032953),(864,58337054090517623562469515),(868,1058466322915647686),(869,5838733337),(870,136354139668508),(871,1058466323049701515),(872,120410617782426),(873,127007620407462),(874,968361341193633816),(875,1121528813870252208),(879,1040449725517127830),(880,936862535235395729),(883,55616491349509745386070151),(885,98967926169768),(887,1712160),(888,5905834009),(890,14228791496),(891,50032745603101),(892,118761685926023),(895,1121523315305160857),(899,1884275),(901,1777696),(902,50033282474015),(904,15906537672),(909,5903674262249538740366),(910,1121530463808970968),(912,972895731106570441),(915,124807523311784),(916,534855084408654759800486330503),(923,8634058125577939419334),(926,711653963477475462),(928,8892393607393635139616),(929,292766964819157017),(930,1121528813870252237),(935,136905574121681),(936,101709188038688),(938,128103306305670),(942,1638557),(950,1121523315976626377),(951,1040450275608436886),(952,1085496717242679497),(954,116009685147786),(955,1085495067505336465),(956,132507057684680),(960,1085484072322023622),(961,1116991675178483767),(965,16644694215),(966,127008761258150),(967,62128313196576),(968,1040450275608019079),(969,132506923507913),(972,14698479773),(973,1040450275608092807),(974,7583948832),(975,508942496047685664),(976,1121523315238314134),(977,9187523510829668040878),(978,16644784218),(979,136903762043084),(981,75264524642109967430238414),(982,136903761952921),(983,1044962122311327951),(984,1121523865061171353),(986,1121528814138753193),(987,136904835915995),(988,136903896277145),(996,932356186829086859),(997,98967590600871),(1001,981904030141407378),(1002,936862535235526815),(1003,70730204160228680669446282),(1004,932325396946477110),(1005,14631485530),(1008,7674777865008324853814),(1010,1040451924674601159),(1011,86871888756769),(1013,968388282986668167),(1016,1040450825364299978),(1017,972895730300936330),(1018,481939041164943407),(1019,941365585442832528),(1024,8043748777478558138458),(1025,1040455772025503878),(1028,111607611670570),(1029,16644522042),(1033,1040455773166624934),(1034,986402131404865678),(1036,8523413693780991524998),(1037,1098998170074448028),(1040,1044962121573064870),(1041,128107534688406),(1042,8855148803289835233310),(1043,127008760782983),(1044,117657945956491),(1046,1040450824827379878),(1050,7600923336362504347663),(1054,810742502202261534),(1058,119861130453138),(1062,132506923630768),(1069,1121528814205984944),(1071,136905036882101),(1074,10604142622),(1076,9187460452737296728210),(1082,8597218685024632193230),(1083,16644964464),(1084,1058472916629209118),(1085,8634058125027780444298),(1087,1040450275608486038),(1088,136903225057464),(1089,119310971953294),(1090,15436283928),(1091,86871888822305),(1093,810742502202212376),(1096,1121530463808970936),(1097,9187564043226314031272),(1098,86871620321313),(1100,1085496716705767594),(1103,7563930766829495091339),(1106,8523373161384681005198),(1107,8855504605810728960144),(1108,58337459990950886725853323),(1112,7637672709877644050571),(1113,1116976274834063392),(1115,8523413693780991402118),(1117,131952066560058),(1118,74960263297668294092652576),(1120,15436611648),(1127,136354878455872),(1133,16108011632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21c00b82eb0721 0xa5409f8652802f 0xf7604083dc888b 0xf142c880930af5) (w 0x1e9c2ff44498a96 0x222230c3650da2 0xcec2cc84e9098a 0xdc04083df0672)) (q (w 0x155c170858f007a 0x11842b085330a6e 0x13c436882b90af2 0x82c10d836509e6) (w 0x2260548449078a 0x154c10dc70b0ac1 0xb8622480810212 0x15841eec39b07b9))) (q (q (w 0x1b3c1f0808888c3 0x1b442308557051a 0x11241e2820b06ca 0x1f82044c2e10a26) (w 0x15cc05484d30dde 0x158404483650102 0xd32170c3dd09f6 0x21d42c780810c7e)) (q (w 0xb8404483e90352 0x2220d4c36507ba 0x6a41ee8533076a 0x3a404082a48113) (w 0x190a0d4c59d0112 0xb8632884790f26 0x124406587a701d1 0xed622b8706869b)))) (q (q (q (w 0xd361a683d50bad 0x149a1eec4d70ab5 0x79c2b5871d0442 0xfbc0db41e783d2) (w 0xa7c030853883d3 0x12ce04a884488c3 0xb5e16b862d0f01 0xcae030862b0655)) (q (w 0x912201c40308a9 0xcc220ac4150da6 0x30c00c80210786 0xa1c14f44cd812a) (w 0x254266884489a7 0x1a3c1408418899b 0x5a415c802d05de 0x5740b2816102ce))) (q (q (w 0xbec0558583017e 0xe2c04a862b0896 0x2ae266835f071e 0x1540e3845302e9) (w 0x65c1f4880282bb 0xe3c05c85ff02eb 0x23020cbc4cd0716 0x90c14f860f053a)) (q (w 0xc5c15c84a90456 0x1a2416b843108d6 0x1d4334861b05fe 0x1d60ba835f03c2) (w 0x1b40b281670501 0xe2c04a819700ea 0x133405c80ab071e 0xeac454881a80eb))))) (q (q (q (q (w 0x183c0ae41658e4e 0x784199843702ca 0xca4218846b114e 0x1a2416b806d0076) (w 0x5b40b7816905fe 0x2ac1af809500ea 0xe2c1c780b902ea 0x14c2ab4075899a)) (q (w 0x1d419882ff00a7 0xe2c04a80b902ea 0x17fa03ac4cd071e 0xb9400f832d0b5e) (w 0xe3c00c83870572 0x1d405f862506be 0x1d6266838b012a 0x1412055c133097d))) (q (q (w 0xe3c03a813386f2 0xf7a03ac4cd0716 0x1b2419983d10fce 0x1d41ae86c90c56) (w 0x1c1a03ac4cd071e 0xfac0aec7751026 0x596266807506ca 0xe3c0b287c90769)) (q (w 0x13341b283eb06ba 0xbf40ae416580ea 0xd9403a83eb02ca 0x125c2a4415d899a) (w 0x1b4c0e841658a76 0xe2c2758775037e 0x128c0a14167871e 0x74417287af08d6)))) (q (q (q (w 0x100c1ff416d86be 0x1cc0f0882508be 0x18ac2a6816d00aa 0x14ec04a835f0d0e) (w 0xe3c1c584eb0666 0x1ce43284cd02ca 0x13341c5838f0265 0x188c28f413382ba)) (q (w 0x18419580470292 0x11bc12f41498c56 0x17fc35183e10086 0xb9413a828d0b5e) (w 0xd7c19783150572 0x1b4c37a404381f6 0x5ac46d416589d6 0x71c0b98165072a))) (q (q (w 0x1b40f082870c1e 0xb5c0a4804300aa 0xc54194404386be 0xe2c02183d705f2) (w 0xe3c099835f02ba 0x25400180bf099a 0xe8c38685ee8087 0x1c343d2414986ae)) (q (w 0xae417285af1016 0xd5c0a484eb062a 0x1cc099804306be 0x13341c5838f02ba) (w 0xdc31182b88087 0x18ac030832b05f2 0x18604d83a2806f 0x11ac03082891031)))))) (q (q (q (q (q (w 0x123422c8243094e 0x20401b829f09a6 0xc05f80430252 0xd7c1c7838b012a) (w 0x1452021c4cd0266 0x6419e40738d0e 0x5741c7809500a6 0xd7c021816700ea)) (q (w 0xf6a021c4cd0266 0xccc1a5818107e6 0x1d61e1884480a7 0x78401e8617001d) (w 0x3e3ea832f0dc2 0x3c343849306bd 0x10c04a80bd071e 0x4ce30b81da801f))) (q (q (w 0x3a4060851500a6 0x3e0218095001e 0xcbc1a5813309d1 0x2f41c7855700d6) (w 0x1452029c043012a 0x3a4060839f069e 0x254007850700a6 0xe1c1bb8200801f)) (q (w 0x304037802100e6 0x140a029c043012a 0x129c1bd8557045e 0x14c05e838b071e) (w 0x254007822b0306 0x6d41d0400f8086 0xe2c1c7832f0666 0x10c04a831d0cb2)))) (q (q (q (w 0x12640744053801e 0x3c2c5805300e7 0xa442678556801f 0x25426a83510daa) (w 0x1672029c043017a 0x21dc32e80c18426 0x5f40c484a90286 0x914148833303c2)) (q (w 0x105445b83eb08d6 0x4ce035811d05f6 0x1c1c2ff82e50b5d 0x1c1c1af82b9065e) (w 0x1ac17f82f90266 0x2f41c5838f00a6 0x25403a800f0086 0x1d2007c0430516))) (q (q (w 0x254021800f016e 0x4840928814801f 0x80c11640538086 0x4ce00780528243) (w 0x4cc04a838f1089 0x4cc09283308267 0x115a007c043001e 0x125c1e084cb06be)) (q (w 0xa440b084930932 0x3c0408043012a 0x2f403a8330824b 0x254092806f0042) (w 0xd2428f40218086 0xcc4197828b0302 0x1ac0078829071e 0x12ca007c0430042))))) (q (q (q (q (w 0x3e021800f016e 0x8400782fd00a5 0xe341d38628801f 0x1d7400787208043) (w 0x10f2021c0030186 0xc1413486470e0e 0x13417c814b0236 0x14c01c802080a7)) (q (w 0x32406880cf0c42 0x2fc061800f0086 0x3f408840438006 0x9fc08d4053875a) (w 0x14c310804d0296 0xc05f80c30192 0x63c17640538086 0xc05f80cd0296))) (q (q (w 0x2561b8801080eb 0x12c023828903fd 0x1d445482770236 0xc05f814b019a) (w 0x38c36083aa80eb 0xc05f814b00ea 0x14bc383407580a6 0xf8420b40c98022)) (q (w 0x2a2066c1e107d6 0xa1c066854b0b36 0xc4415c80c90602 0x78403c8057008a) (w 0x79402581b3029a 0x12e0a582a703aa 0x227a02bc7b10195 0x15c008404d809a)))) (q (q (q (w 0x12c005819107a2 0x10c0a580c3054e 0x29c05280c700a6 0x9fc00180bf00ea) (w 0x14e24980108097 0x45202bc14b0026 0x10c02580fd0486 0x9fc02b8003017e)) (q (w 0x2fc061804b01fa 0x6aa025c0430006 0x1840d7800b0812 0xa1c00981ef0926) (w 0x4e13b814b054e 0xa1c0d780890021 0x4e00982430196 0x4c11f81f505d9))) (q (q (w 0x2fc021804b0296 0x136a009c0030186 0x2e42ab8243091a 0xf3c04a40438026) (w 0x89c2c6404b856e 0x71c14385b3053a 0x16ca02bc6390b42 0x15e02b81d9050e)) (q (w 0x13bc16783250b89 0xaac15481d503ae 0x149a03ac5cf086e 0x14341d6885f07de) (w 0x1a4c09685d10b96 0xa1c2d980750d16 0x10dc24c85c70372 0x108412e80570b9e))))))) (q (q (q (q (q (q (w 0xaac3fa81e080af 0x21fa03ac5a1055e 0x1d203cc573001e 0x168203ac2870512) (w 0x15a061c28d01b2 0xa3c2a0805d026a 0x7842d980d90b42 0x15e03a85c50186)) (q (w 0x148402ec7a700f1 0x12642e885c700eb 0x15e02b80c3891a 0x79c20282dd06a5) (w 0x19ac0f581cb039e 0x4ea063c43910b6 0x8c414e824903aa 0x16cc06385d10193))) (q (q (w 0xc7402b85cd0512 0x4d414485b2818f 0x30c2e240c7818e 0xaac07740c7818e) (w 0xaa419240cd855a 0x15dc06185c50556 0xa3c2a040c3818e 0x6e421740c78186)) (q (w 0x173414880c707d2 0x10e4061854100ae 0x15e24980570b9a 0x30e2d080cd0a81) (w 0x15e02b84970b95 0xa3c2d981350a81 0x1ec03c85c4818f 0xa3c1b985410f4e)))) (q (q (q (w 0x16cc02b85cf018e 0x12342e884970b96 0x15d2063c4990b8e 0x127c208838902f2) (w 0x9bc12a828108d2 0x17442e380c704e6 0x125c24684990b96 0x5ec19640c78926)) (q (w 0x31e0638576819b 0x171415582a9063d 0x31e14380c6819f 0x173a068c7f50b99) (w 0x33e18e8057019e 0xe9422b83e901a1 0x12642e885c700f2 0xaac0308493091a))) (q (q (w 0x31c2d08577055e 0x115a063c0cf0b8a 0x33e1f480790a6a 0x34632882e30a6d) (w 0x38e03882c90c51 0x31c14682910185 0xbd439e86d08187 0x1e436f87a7075a)) (q (w 0x3f418f85c481fb 0x173c15582a90522 0x125c2e580c700ae 0x17241b2848d0ba2) (w 0x124c24c85c70186 0x30e3f8807880af 0x118a02bc0570b19 0x13843b740c7849e))))) (q (q (q (q (w 0xc4429440fd8572 0xfa428880fd087e 0xe641b2809481fb 0xb344138545114a) (w 0x4461f480050f22 0xf6a092c1450e35 0xc5402441338646 0x81209dc01107ae)) (q (w 0xb3419641498c56 0x1a8a00fc111003e 0x6400881118fae 0x6600f8003059a) (w 0x4b20a5c31d0021 0xa1c28b85bf0c1e 0x7842a68877075a 0x189c225807100de))) (q (q (w 0xe641af814b0bb6 0xb342cc80190f22 0x131c273818a8033 0x51c2df854d025a) (w 0xe941d48819050e 0x5362cc83ad0a2e 0x41e083810909a9 0x264048870b0725)) (q (w 0x153407c85310256 0x1532048c5e90202 0x24207cc5310256 0xc1a048c5990932) (w 0x13c436883e902a2 0x21dc2f4836b0892 0x242cc84990926 0x124c2cc41018122)))) (q (q (q (w 0x40608088da8213 0x17a42e086d102a1 0xfa42cc88770932 0x42426e836b08ee) (w 0x236c0488009000a 0x4142d285e88123 0x24408041098932 0x406147854c8123)) (q (w 0x16920a8c0b30d69 0x4740a18493075a 0x1664249810882bb 0x9843a141099176) (w 0x59e24c85e882cb 0x9fc0a7416d8b32 0x5ce059839282df 0xe6c1c98093093d))) (q (q (w 0x5d643b816d06d2 0x1bc428b83ad02e5 0x5b41b4887702ea 0x11ca0b6c1090a9a) (w 0x15c087417386d2 0x43e083857a80af 0xa1c2df81350435 0xc940fe41018202)) (q (w 0x2fc31083910576 0xbf42ed828f0a9a 0x13541e386d105e2 0xd940808107021e) (w 0x38c0f040918122 0x24400c88da81c7 0x640a688768033 0x135200cc8db00f2)))))) (q (q (q (q (q (w 0xa3400c410180da 0x176c048814a8033 0x2400940198032 0x24604a88448027) (w 0xca04ac0410225 0xbf410e410787f6 0x13a2089c06d021f 0x1f9a0a5c59902d6)) (q (w 0x30c383414d87a2 0xf1a061c2fd09e2 0x6a090c2fd0242 0xdbc08981210fca) (w 0xf1c1bc80c30012 0x1124116401b85fa 0xe408740c38e0e 0x1464076401b8036))) (q (q (w 0x160a01cc3430876 0x65415140ed8c22 0x67c15c410f8b5e 0x14aa058c0b1013e) (w 0xb640c24113834a 0xa6c14e878f0422 0x5ae0fb85e28243 0x5d605c8027043d)) (q (w 0xa2c09783d9110d 0x42e1d2810a825f 0x5e6104847d08e9 0x15e4258856100f9) (w 0xf3c3cc80a90f4e 0x1f600884490772 0x6160f98241054d 0x221c1df823b04a5)))) (q (q (q (w 0x222c13f81848317 0x221c44a81290316 0x88c4424185825e 0x7b4085807d0c56) (w 0x6142568287009e 0x22541fc8129077e 0x1f60978501110e 0x20403e848d0a35)) (q (w 0x5bc03ec28b025e 0x26406b8392825f 0x3402783f50612 0x1d72006c0b3013e) (w 0x184402d40998642 0x16e04c862101ae 0x464048862b0119 0x29c06a80d30726))) (q (q (w 0xa9c11c800d00b6 0xa9c11c800d0086 0xf44097812900fa 0x2e4373400d84fe) (w 0x16e1ea86208087 0x294059808d81ba 0x5a4009808c8133 0x8e405280430132)) (q (w 0x20424984488087 0xefc1408782811b 0x4a4040807d0086 0x3600681ed025e) (w 0x10e1de812b1079 0x7b415382430abd 0x1f40a780430252 0x20204cc12b001a))))) (q (q (q (q (w 0x7b415382430286 0x1f40a780430252 0x9f404cc099001a 0x3561d6819481a7) (w 0x34c41e80810286 0x34e040849300fa 0x9f402180d50abd 0x264006807d0256)) (q (w 0xa9a021c3bf01a6 0x4a40fc809984f2 0x34e03e80430472 0x10c11c81290131) (w 0x19542af409980fa 0x1f402182390256 0x4ac2af40d5801a 0x35c1df847c81af))) (q (q (w 0x356021800d01aa 0x152206bc3ad0929 0x120421b887908a2 0x15441df82790b6e) (w 0x2640ea80d501ae 0x34c07c807d0086 0x8403c400d801a 0x4c05540218c4e)) (q (w 0x343f3807d0166 0x19a2009c07d0172 0x441c084bb057a 0xa24249814d0eba) (w 0x20400687e70026 0x13e4008400d80fa 0xa2c006401380ee 0x2041668060801b)))) (q (q (q (w 0x16ec0a084f48087 0xe5c1d680c480ef 0x2f414780810086 0x4a40b881268087) (w 0x1f4031818080fb 0xb341cc8043001a 0xdcc3d3407d817a 0x3409f851c8133)) (q (w 0x3940918375052a 0x3f41ab8043001a 0x2f4166839906ca 0x1bc009404380fa) (w 0x10c093829100c6 0x2f4001812900fa 0xa3c03080808027 0xb1433d40138026))) (q (q (w 0x14402782b9000e 0xa7c0948728800f 0x340ac8013001a 0x340ac40438026) (w 0x29c003404f8026 0x9c0ba80e101b6 0x10c02780b9053e 0x864009800d0252)) (q (w 0x10ca003c013001a 0x21c03280050096 0x18840288129004e 0x1c006829f0432) (w 0x4c00681590026 0x4c006829e800f 0x10c01381588087 0xae2013c013001a)))))))) (q (q (q (q (q (q (q (w 0x141c086f90096 0x2e406d80a70c56 0x8640ac80270252 0x1c0068013053e) (w 0x143088006800b 0x1e0068422800b 0x232009c0bb06cd 0x1c009800502c2)) (q (w 0x2dc1df857a804f 0x166c17580868087 0xf3c3cc80a90af2 0x124c22484b10796) (w 0x60402f80470102 0x4a400680270086 0x17c1ee4027800e 0x111409c80b7024e))) (q (q (w 0x4c002800d004e 0xf72013c0070252 0x4c013810301ea 0x1e002800d000e) (w 0x14040815d07b9 0x4ea009c00d088a 0x204003849308b6 0x111405b81390026)) (q (w 0x124c09b4013801a 0x20415b82b5018a 0x200400e8350804f 0x18200ec00d016e) (w 0xe72021c0810a5a 0x10c00e862b0092 0x63c018401d800e 0x42018c0870116)))) (q (q (q (w 0x9c00e8043877e 0x1ac415c401d800e 0x12607988b0804f 0xda41f580ed0c41) (w 0x1b7c40c8079058e 0x604002869300ee 0x2c2025c1e1001a 0x1a1c2328667005e)) (q (w 0x15402581d50c1e 0x12d4078812702ee 0xa440f080490102 0x60405b80050252) (w 0x4c00e8043001a 0x1d7410c4013800e 0x76006801305b6 0xe42017c2db0eb9))) (q (q (w 0x242021c49306be 0x743088391000e 0x7430880810086 0x10c05983968087) (w 0x4c0ac801d0c22 0x125c040401d801a 0x188400680790986 0x340ac829f068a)) (q (w 0x78200ec01d0026 0xda41c9404380d2 0x130c24481548093 0xc6a025c00d0026) (w 0x8640ac8129041e 0x2cc024404f853e 0x14008804f0a72 0xefc0068159075a))))) (q (q (q (q (w 0x12c009801d000e 0x44297875c803b 0x1e400680070432 0x862003c013003a) (w 0x4c003800d00b6 0x1e006801302b2 0xb42bc803d0bd5 0x1b440a887990a72)) (q (w 0x4a407f836509e2 0xa7c10c8159000a 0x42009c007001a 0x27c0b9401d8292) (w 0x1429c84dd01ee 0x3410c8159000e 0xa7c009801c805b 0x8641e9802d001a))) (q (q (w 0x1184008401d801a 0x4c0048005008a 0xa7c016804701f6 0x160068219000e) (w 0x116052826d0235 0xc14053862b0021 0xac01a8087031a 0x4c0d0803b0016)) (q (w 0x3ec14f8047008a 0x340ac8219005a 0xc1201ac129000e 0xc0c0c6862b014e) (w 0xae0158087010a 0x4405386a7006d 0x2c138811b009a 0xd4002803d0056)))) (q (q (q (w 0x3ec023801d008a 0x1c0948013005a 0x3414f821902b2 0x16003828f077e) (w 0x155c24984490021 0x206404d400782c2 0x155c2ac8161000e 0x42003c291051e)) (q (w 0x49c07a83750e0e 0x2e0318145017a 0x7c1ab856f0b2d 0xd341cc85930b1e) (w 0x2c3cd82cd020a 0x49c07a80e506ea 0x1c0318145017a 0x2c02985888017))) (q (q (w 0x2f41ba812701ea 0xa3c0a2800700c6 0x11944118710800f 0x46a005c24f018e) (w 0x2c02884c5042e 0x7dc293400b804e 0xedc12786d703e2 0x3604f80a10146)) (q (w 0x3404e837d0015 0x2ec1c980f1028a 0x168c082858e8017 0x141c9839b0f1e) (w 0x32c3d0875c801b 0xa3c00683690e0e 0x1c05d812500ce 0x1e843bc866a801b)))))) (q (q (q (q (q (w 0xd8438380cb049e 0x2c168401386d2 0x19c00681090026 0x1e00380bb024a) (w 0xe42005c0170061 0x5140058611005e 0x2dc023805f0006 0x1922005c0070376)) (q (w 0x21dc32e859d0362 0x64c0db400d818a 0x2202009c7550956 0x21c3ae82e502c6) (w 0x140068013010a 0xa440f0828b028a 0x2dc023805f0006 0x6ec005800f0716))) (q (q (w 0x11740db400d800e 0x4c042808703ee 0x32c04481148027 0x3c0068013018a) (w 0xa2c0a2800b0716 0x2dc023805f0006 0xc32003c0070376 0xe00186770596)) (q (w 0x582005c00507cd 0x1c2c03c400d8166 0xf9c1ad800b0027 0x16ac06c8358802f) (w 0x17642cb800b050e 0x1edc2d7400b802e 0x761f483ba802f 0x1b5a013c3630afd)))) (q (q (q (w 0x143a015c33303aa 0x1024187402d86fa 0xc624c8032805f 0x204a01ac4990781) (w 0x96c39b403782b6 0x32c13186368077 0x1b7c219800c808b 0xbc422b80ef06ae)) (q (w 0x106c19782b70ba6 0x1e408e844f0c8e 0xf8c27e400d858e 0x15401040478736) (w 0x12e02288768093 0x13619c812108a9 0x12e025879d0c91 0x840888009017d))) (q (q (w 0xe03480030c4e 0x21dc023848d0859 0xccc2c040478736 0x4740238003001a) (w 0x1e9431b80790f16 0x1e2c03c858707d2 0x32c02286371016 0x1c408040458096)) (q (w 0x12e1528032808f 0x170a027c1350089 0x141e0804f0916 0x112431b4045808a) (w 0x13e065804507d2 0xac2028c0e700ad 0x14436640539012 0x1142d8856d0bee))))) (q (q (q (q (w 0x52028c11d02aa 0xf2416185790816 0x123404440158ca2 0x32c02880578c6e) (w 0x6bc0d44045808a 0x12e009804a80a3 0x194202dc4af07bd 0x197202fc293027a)) (q (w 0x144425c4045808a 0x1142ff40638152 0x10e43b8841c808b 0x11fc34a856880cb) (w 0x1a623b847102be 0x1c61b284ff00c9 0xd540cc869103c1 0xd4c0ea87f7080a))) (q (q (w 0xeec31f884d05a6 0x47424880330872 0x93a03bc0450812 0x1f631f874f0906) (w 0x1de03b80450812 0x1db40e183150e89 0x79c33c4085808a 0xb7c3d586d70ad6)) (q (w 0x7ea043c409046a 0x16436b8671039e 0xfac04280868117 0x224a042c04500ee) (w 0x21e36b816b03d6 0x93c11a83a50339 0x214043c409010e 0x1de022807707d6)))) (q (q (q (w 0x16bc04582dd091d 0x11e43a780858812 0x8f4252408b8812 0x22c022408d88fa) (w 0x1d44252409180ee 0x5ac0ea852708fa 0x1dc20480590dae 0x93a04dc091008a)) (q (w 0x1dc048809b005a 0x124c041402d808a 0xca016c3df005a 0xc203bc0110616) (w 0x1dc2c480918022 0x1dc00887da80ef 0x1de383802d805a 0xb403b80110459))) (q (q (w 0x1de3b68650805b 0x5a04dc3af002d 0x13241c1409d8992 0x8ca04fc36508f2) (w 0x2861b284790992 0x102403e83eb010d 0x21e1f680c280fb 0x1fcc3e584410225)) (q (w 0x128c1ff810d090a 0xa4c328840f0586 0x1dc249834d07d6 0x41c0168045023a) (w 0xb203bc02d010e 0x21e0228077013a 0xb408e805f0115 0x166202fc04500ee))))))) (q (q (q (q (q (q (w 0x17c24c858f0136 0x1dc01680870066 0x224116405f808a 0x60008116810f) (w 0x163c1fb85850b2e 0x2045c5890b26 0x1364401400187ee 0x74144808303c2)) (q (w 0x4005801f07d2 0x163c2c9808b0c6e 0x124c000c0910b12 0x10243bb84e88017) (w 0x163c19980830676 0x24606583df0117 0x177a000c0010016 0x124c02b880b01b2))) (q (q (w 0x994328400b8002 0x28e0bd87ca8137 0xca005c00b0c91 0x2c0008499013a) (w 0x246048800b8926 0x296000800b0352 0xa240f084470265 0x22401980a50116)) (q (w 0x4005858f0122 0x58401b4001823a 0x1e41d281d08017 0xd3403c8106806f) (w 0x4048c4930117 0xa24067800c814b 0x1e41cd83db0666 0x431b80890b26)))) (q (q (q (w 0x5a006c589014a 0x36052800d0e16 0x164c019830b0b11 0xc40008013001a) (w 0x2a000c0010026 0xd2006c0b30172 0xd60408031800a 0x29638380018002)) (q (w 0x832053c0a90185 0x8b42d3855d06d2 0x405484810bfe 0x1411640ab814a) (w 0x2c60008060800b 0x17fc059c70b021d 0x8143f5815e816f 0x127c37780930296))) (q (q (w 0x22400880b7001e 0x2c405285ff045a 0x12049c0010156 0x17fa002c0930002) (w 0x600280010082 0x1e426483150445 0x1264249803300ba 0x11ec00080610286)) (q (w 0x27432740058002 0x106000814300c2 0x10400080110c9d 0x11ec00284930516) (w 0x9342d340018002 0x58420f40058aba 0x24e0e0817c8083 0x782052c1c10525))))) (q (q (q (q (w 0x1b40f040ab83a6 0x2c60e0817e80db 0x200a05bc1c10f45 0x70440c40b98382) (w 0x30e0e088928177 0x115a062c1cd03c1 0x7040c340c78382 0x8e0e0802281a7)) (q (w 0x782067c1c1019d 0x11c0f0402f805e 0xe00181e0808f 0x16a06ac40f03b9) (w 0x93c032405b8002 0x1c61e4807106ca 0x118a050c0a10021 0x10ec1a182f7018a))) (q (q (w 0xe601c8236818b 0x31618e80c5046d 0x50a064c0c90aa1 0x13e0308001009e) (w 0x3563d680d50955 0x35e000805f0b3d 0x124c0308585009d 0xe6c0218334809f)) (q (w 0x89201bc079006e 0x3762ae8005042e 0x1422070c493009e 0x1741d6837302ca) (w 0x76c29e80d700f2 0x12641d1880b01d2 0x35e000859f0926 0x396163838700b9)))) (q (q (q (w 0x16b406b81d91179 0x292073c0010b3e 0x51c03c40ed8002 0x984233856481df) (w 0x3bc2d180f18f3e 0x1264074810b01da 0x124c07380e10152 0x16b4000859f009e)) (q (w 0x51c06340e781ae 0x31e02e8079056e 0x50a073c03101cd 0xda077c001008a) (w 0x274008805d0566 0x2a424980010c9a 0xde077804f01c2 0x1e2079c00100bd))) (q (q (w 0xda414c40f5875a 0x1b4055800b1042 0xb1c03c80e3070e 0x42c04e802d00ba) (w 0x401b849901d2 0x384054849308f2 0x138a005c0ef009e 0xc1cd85010c62)) (q (w 0x76c163807901ea 0x2c327809d0022 0x13c07080a903b6 0x11a001c0ef0926) (w 0x42c03c88a502da 0x42df80f302ce 0x2a400181db0a9a 0x124c077804f01c2)))))) (q (q (q (q (q (w 0x47405240038062 0x1ca005c0030002 0x124c00080a5018e 0xc07780e10152) (w 0x3c42a14037809e 0x42023c53f0a9a 0x126408280e9002e 0x40058037008e)) (q (w 0x384054849301ce 0xc4027800301de 0xdcc25082068007 0x15740028215042e) (w 0x3543d3837e8017 0x8c22183ef0312 0x10241fe80d30186 0xf6c015829c8047))) (q (q (w 0xde04f80108057 0x8ac015405d80ea 0x16bc2ba802b8736 0x184204802307d6) (w 0x13c000859f01ae 0xc06c80ef0006 0xacc24740038062 0x114001853a8063)) (q (w 0x13b2027c1db0002 0x3c08740619106 0x8b4377806080db 0x13c383800b0152) (w 0x8ac2c084c080c3 0x13a40f1833f053a 0x1c1c03080438086 0x1664000858b009e)))) (q (q (q (w 0xc04580618006 0xf243f28628813b 0xc2c2c9409f802e 0x16240728033013e) (w 0x42c580430006 0x13c030809d0b32 0x20400180b50006 0x31402240438006)) (q (w 0xc02180010a76 0x9ac11b404f83b6 0x27602280b480c3 0x402287070015) (w 0xc05a804f0152 0x2741a681b4809f 0xc0008043063a 0xccc24e8506813b))) (q (q (w 0x103404280310f5a 0x11341c2809d063a 0x1d4019802f07ee 0x4001853b008a) (w 0x2040ed804f0086 0x19c173402f8006 0x12c2ff404380aa 0xc04080030b3a)) (q (w 0x12e2728224808b 0x11a2027c0ed005d 0x1563d383d70506 0xdcc1ea863d0509) (w 0x40858055096e 0x18202ac04508f2 0xc7401c4061863a 0xc000858a8073))))) (q (q (q (q (w 0x1ac0a4815680cf 0xda40bc406b85fe 0x1bc05e837480eb 0x1ac03a8556810b) (w 0xc085808900aa 0x8b40278045010a 0x37402240558e0e 0x15602a80a90e0e)) (q (w 0x15402280910b09 0x12e025820c80d7 0x6c04f806f0aad 0x31c025849f108a) (w 0xc022802f009e 0x1be1e8807e8097 0x164c43d82510765 0x12c004806f0086))) (q (q (w 0x2bc2cb81d90116 0x42c585890b32 0x1ac02a804f0006 0xe40224009805e) (w 0x14c204848e8073 0xd3400583e50152 0x2bc022831d036a 0xe401780030b2e)) (q (w 0x1dc29d40098012 0x2400180010b16 0xb402f80868017 0xc000858b0a76) (w 0x16a005c00b0012 0x76c005402d8012 0x18bc35c8454805f 0x84c2ce834d03b2)))) (q (q (q (w 0x162c004802f0106 0xe600185990002 0xc021c0830181 0x11601780670012) (w 0x2400180f10b1d 0x114017802d0072 0xc04080030b32 0xc040800a805b)) (q (w 0xc9a017c1db0017 0xfac02c81bd0da6 0x1bfc05b85270126 0x15ac38e82210812) (w 0x7a40168003069a 0xbc00087070812 0xc1a6802d0196 0xcc3cd87068073))) (q (q (w 0xe42488003069a 0x134427440338016 0xbcc37b8523000e 0x164c00e81db0b2e) (w 0x16242c780510c6e 0x2400180010b16 0xb42ff80330016 0xb401982e1000f)) (q (w 0xcc01b802c8017 0x8b201cc009000e 0x1c01980458b0a 0x159410b80048097) (w 0x10a421b83e50aba 0xbcc0198007084e 0xc004858f0b2e 0xbc01c804b015e))))))))) (q (q (q (q (q (q (w 0x1600183d10b26 0x15d411581df052d 0x162c2918267002e 0xcc00185890002) (w 0x29c01680070812 0x8b2000c0050016 0xb40048585006e 0x3ac0e48033000e)) (q (w 0x1429180010b26 0xc004858f0b12 0xe42285a68003 0x2002c2870001) (w 0x69c000400784de 0x2e26e80008013 0x2016c1fd0001 0x954000402f851e))) (q (q (w 0xe612b80008067 0x2025c20b0001 0x153c000404f84e6 0x14e2a9800080a3) (w 0x202ac85f0001 0x15f400040598d9e 0x17e21a800080b7 0x2033c42b0001)) (q (w 0x1004000406b8346 0x600c800080df 0x13da00cc0050b15 0x209c05d407581ca) (w 0x32a03ac02d00ea 0xb41f587070046 0x7140cd804c8047 0x121c2aa83f703b2)))) (q (q (q (w 0x165c2cc858f005a 0x1d42f040198032 0xfac38380230032 0x1e42f040198926) (w 0x1c1c00c84470047 0x660168493069a 0x1e7c0e281ad0099 0x15540ec849b07ee)) (q (w 0x136002858b005a 0x163a03ac11f01a9 0xb54218404d809a 0x1ed402a86eb09d2) (w 0x166421c885b00fa 0xb42c78447009a 0x124c29d834d0032 0x124c1a680230e0e))) (q (q (w 0x89200cc0cb0e0e 0xbfc02f4007800e 0x661df80188047 0x62026c1d91165) (w 0x2841164019805e 0x2e202ac0190b0a 0x6401683e90586 0x3f403780be80bf)) (q (w 0x18bc467407787d2 0x64000807700f3 0xb40ac80550306 0x1f400f807880fb) (w 0x56402a8183005a 0x15431b80190002 0x64038801080fb 0x1c400f807680e3))))) (q (q (q (q (w 0x15403e86370032 0xe6c29985b880ab 0x9ec1ed80970576 0x6432e8037095e) (w 0x14fc41a80550b7a 0x3a202ac02d0b6a 0x56428580550d96 0xdc078800080ab)) (q (w 0x101a038c02d0032 0x1ec021407788f2 0x64000802d00e2 0x64016800108da) (w 0x75404d84fc8087 0x146c1ef812d0676 0xdc324808900ae 0x6402182630032))) (q (q (w 0x126436585068087 0x1540ac804301d2 0x17fc03883368087 0x8b4021805502b2) (w 0xdc02340438086 0x56432b8019005a 0xbc021864f0086 0x6406788c0806f)) (q (w 0x21a2021c037005a 0x43c30883890b06 0xb4067800f06d2 0x2b2023c01901a2) (w 0x11c24f80330132 0x13402140478032 0xdc023802d0002 0x109428540438032)))) (q (q (q (w 0x13607480478a7e 0x11602180190089 0xafc3c680a30171 0x159c292806b097a) (w 0x15600c802d07d2 0x33202bc62f10ed 0x1ac00582a10596 0xfa402a805b0046)) (q (w 0x60c02b40238032 0x10c016804d008a 0x1160c180788087 0x2542b280391131) (w 0x208a01cc0190872 0x107431f8065001e 0xcc1f8404d8872 0x1341a3868705d2))) (q (q (w 0xce01180190072 0x1d0201cc0c90a75 0x4c421284df0696 0x3a421c80470072) (w 0x10c01980610306 0xda019c037005a 0x3c05940138026 0x4c05480370b4e)) (q (w 0xb201cc0190066 0x4c01c818300f2 0xea000c0190002 0x10342d384c90712) (w 0x642888687063a 0x1a4219800a8073 0x18c00d8365078a 0x144403786870072)))))) (q (q (q (q (q (w 0x6400080130152 0x8a2000c033006e 0x91c0c48195105a 0x64003803700ee) (w 0x431b80330002 0x91c38581948027 0x12c42283cd040e 0x2a4003855d0b4e)) (q (w 0x400c80130066 0xcc02288768067 0x2242009c02d0026 0x6432684790056) (w 0x4c18e8001081a 0x8b40008637006e 0x1401781590002 0x4e00c85848003))) (q (q (w 0xf1400f80590015 0x18dc00c83e906ca 0x11042b2400b8026 0xfc0ca846900ce) (w 0x1ee4015c0010032 0xce000801904b2 0x2e019800b0bfd 0x96401583ad0459)) (q (w 0x4e00980010032 0xce0e382270539 0x10415c80090625 0x7c037851100be) (w 0x4c31b801907d2 0xd02004c0130bfe 0x159401580670c22 0x4e21c801904b2)))) (q (q (q (w 0x7600c80230039 0x2400e80130bfd 0x1ee400b40098016 0x1eb2005c0010032) (w 0x158c03940138062 0x2c054801908f2 0x1f640a940178012 0xa405880db004a)) (q (w 0x14c1d880df0582 0x163c00d8651001e 0x169c078804b011e 0x162c000802d0aba) (w 0x6400480a9004e 0x16ba007c3d10b32 0x6432883b10826 0x5c005800f0002))) (q (q (w 0xde412580728017 0x16bc20782b90a26 0x13c2b283190f5a 0x1c23c85e50502) (w 0x3e00480190002 0x1740dc85e506d9 0x64204808d08f2 0x3e005800f0002)) (q (w 0xc1d6806d0021 0x642ae85a70096 0x3c05480178002 0x1f4a00dc0090016) (w 0x169c234804b075a 0x14400081b90aba 0x3c054801b0032 0x1d2007c00b0012))))) (q (q (q (w 0x1794140804f06e6 0x64000800708f2 0x242c5802d0b32 0x6400985ae800f) (w 0x1e00384090002 0x12c00180390021 0x5c00480190aba 0x2c00780070152)) (q (w 0x1e32e80038012 0x76432480490065 0x1c31b887700f6 0x1e01680030002) (w 0x1f6400683690dbd 0x643238021007a 0xcfc27486370002 0x166410983330106))) (q (q (w 0xc003858b0b3a 0x6400a4001805a 0x1e00080030c6e 0x1c000801904c5) (w 0xc2ff80030c6e 0xbc01a80030cae 0xa 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h48 h59 h91 h95 h97 h110 h112 h114 h126 h143
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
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
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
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
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u209 := (R u210 Z3861 210)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u2 := Z3893
  have u66 := Z3894
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1235,(R (R Z2646 u119 119) u123 123),Z4158⟩,⟨Z391,(R u126 Z1545 126),(R u126 Z2998 126),Z391⟩,⟨Z657,Z1898,Z3919,Z657⟩,⟨(R u18 Z971 18),(R u110 (R u98 Z2160 98) 110),Z4029,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1329 82),Z2700,(R u65 Z129 65)⟩,⟨Z491,(R u95 Z1637 95),Z3112,Z491⟩,⟨(R u95 Z762 95),(R (R (R Z1982 u47 47) u55 55) u167 167),Z3943,(R u95 Z762 95)⟩,⟨Z1057,(R u48 Z2242 48),Z4051,Z1057⟩⟩,⟨⟨(R u65 Z238 65),Z1438,(R u126 Z2788 126),(R u65 Z238 65)⟩,⟨(R Z562 u91 91),Z1779,Z3496,(R Z562 u91 91)⟩,⟨(R u48 Z797 48),Z2034,Z3967,(R u48 Z797 48)⟩,⟨Z1129,(R (R (R Z2302 u47 47) u61 61) u173 173),Z4076,Z1129⟩⟩,⟨⟨Z330,Z1500,(R (R Z2907 u119 119) u128 128),Z330⟩,⟨Z616,(R u98 Z1829 98),Z3896,Z616⟩,⟨(R u82 (R u65 Z866 65) 82),Z2094,Z3996,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1200,(R (R (R u48 (R Z2460 u47 47) 48) u64 64) u176 176),Z4114,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1271,Z2678,Z4163⟩,⟨Z402,(R u127 (R u95 Z1588 95) 127),(R u63 (R u59 Z3023 59) 63),Z402⟩,⟨Z664,(R Z1903 u97 97),Z3924,Z664⟩,⟨(R u82 Z998 82),Z2198,(R Z4034 u91 91),(R u82 Z998 82)⟩⟩,⟨⟨Z176,(R (R Z1362 u31 31) u155 155),(R (R (R Z2726 u55 55) u61 61) u181 181),Z176⟩,⟨(R Z510 u66 66),(R u34 (R u1 Z1663 1) 34),(R Z3121 u123 123),(R Z510 u66 66)⟩,⟨Z777,(R (R Z2005 u111 111) u119 119),Z3949,Z777⟩,⟨Z1070,Z2257,Z4059,Z1070⟩⟩,⟨⟨Z277,(R Z1442 u91 91),(R u126 Z2799 126),Z277⟩,⟨Z595,Z1790,Z3632,Z595⟩,⟨Z814,Z2044,Z3975,Z814⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R u126 (R u110 Z2361 110) 126),Z4083,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z336,Z1529,Z2912,Z336⟩,⟨Z622,(R u98 Z1839 98),(R Z3901 u91 91),Z622⟩,⟨(R u82 Z903 82),Z2106,Z4010,(R u82 Z903 82)⟩,⟨Z1215,Z2525,Z4120,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1299 18),Z2682,(R u65 Z115 65)⟩,⟨(R u65 Z443 65),(R u127 (R u95 Z1599 95) 127),(R u63 (R u59 Z3030 59) 63),(R u65 Z443 65)⟩,⟨(R (R Z695 u46 46) u142 142),(R u110 (R u98 Z1936 98) 110),Z3929,(R (R Z695 u46 46) u142 142)⟩,⟨(R u82 Z1009 82),(R (R Z2217 u111 111) u123 123),(R Z4039 u91 91),(R u82 Z1009 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1401,(R (R Z2750 u119 119) u125 125),(R Z191 u66 66)⟩,⟨Z539,(R u34 (R Z1729 u2 2) 34),(R u126 Z3221 126),Z539⟩,⟨Z785,(R (R Z2010 u111 111) u119 119),Z3957,Z785⟩,⟨(R u18 Z1088 18),Z2269,Z4063,(R u18 Z1088 18)⟩⟩,⟨⟨Z288,(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R (R Z2881 u55 55) u64 64) u184 184),Z288⟩,⟨Z601,(R Z1795 u97 97),Z3690,Z601⟩,⟨(R Z826 u112 112),(R Z2058 u112 112),Z3979,(R Z826 u112 112)⟩,⟨Z1161,(R u126 (R u110 Z2365 110) 126),Z4099,Z1161⟩⟩,⟨⟨Z345,Z1534,(R (R Z2959 u123 123) u125 125),Z345⟩,⟨Z645,Z1852,Z3906,Z645⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z2115 u97 97),(R Z4017 u91 91),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1224,(R u34 (R u18 Z2551 18) 34),Z4129,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1322 82),(R Z2695 u114 114),(R u65 Z125 65)⟩,⟨(R u65 Z450 65),(R (R (R Z1629 u31 31) u64 64) u160 160),(R u63 (R u59 Z3037 59) 63),(R u65 Z450 65)⟩,⟨(R u110 Z715 110),(R u110 (R u98 Z1948 98) 110),Z3937,(R u110 Z715 110)⟩,⟨Z1023,(R (R Z2222 u111 111) u123 123),(R Z4046 u91 91),Z1023⟩⟩,⟨⟨(R u65 Z231 65),Z1432,(R u126 Z2781 126),(R u65 Z231 65)⟩,⟨Z547,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3328,Z547⟩,⟨(R u48 Z792 48),(R u48 Z2019 48),Z3963,(R u48 Z792 48)⟩,⟨(R u82 Z1113 82),Z2276,Z4069,(R u82 Z1113 82)⟩⟩,⟨⟨Z309,Z1478,Z2898,Z309⟩,⟨Z612,(R u34 Z1813 34),Z3800,Z612⟩,⟨(R u18 (R u1 Z838 1) 18),Z2070,Z3986,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1191,(R (R (R u48 (R (R Z2456 u46 46) u47 47) 48) u64 64) u176 176),Z4109,Z1191⟩⟩,⟨⟨Z350,(R u126 Z1539 126),(R u126 Z2992 126),Z350⟩,⟨Z651,Z1882,Z3914,Z651⟩,⟨Z950,(R u110 (R u98 Z2148 98) 110),Z4022,Z950⟩,⟨Z1228,Z2623,Z4153,Z1228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1248,Z2647,Z4159⟩,⟨Z398,(R u126 Z1546 126),(R u126 Z3003 126),Z398⟩,⟨Z659,(R Z1899 u97 97),Z3921,Z659⟩,⟨(R u18 Z981 18),Z2170,Z4030,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1332 82),(R (R (R Z2721 u55 55) u61 61) u181 181),(R u65 Z130 65)⟩,⟨Z492,(R u95 Z1638 95),(R (R Z3118 u123 123) u128 128),Z492⟩,⟨(R u95 Z764 95),(R (R (R Z1983 u47 47) u55 55) u167 167),(R Z3944 u91 91),(R u95 Z764 95)⟩,⟨Z1058,Z2247,Z4053,Z1058⟩⟩,⟨⟨(R u65 Z239 65),Z1439,(R u126 Z2793 126),(R u65 Z239 65)⟩,⟨(R Z564 u91 91),Z1780,Z3500,(R Z564 u91 91)⟩,⟨Z804,Z2040,Z3969,Z804⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R u110 Z2307 110),Z4077,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z331,Z1501,(R (R Z2909 u119 119) u128 128),Z331⟩,⟨Z617,(R u98 Z1836 98),Z3897,Z617⟩,⟨(R u18 (R Z900 u2 2) 18),Z2096,Z3998,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1202,(R (R (R u48 (R Z2461 u46 46) 48) u64 64) u176 176),Z4116,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1280,Z2679,Z4165⟩,⟨Z403,(R u127 (R u95 Z1589 95) 127),(R u63 (R u59 Z3024 59) 63),Z403⟩,⟨Z665,(R u34 Z1906 34),Z3925,Z665⟩,⟨(R u82 Z1000 82),Z2200,(R Z4035 u91 91),(R u82 Z1000 82)⟩⟩,⟨⟨Z184,Z1394,Z2733,Z184⟩,⟨Z518,(R u34 (R u1 Z1666 1) 34),(R (R Z3122 u123 123) u128 128),Z518⟩,⟨(R u48 Z781 48),(R Z2006 u111 111),Z3950,(R u48 Z781 48)⟩,⟨Z1072,Z2258,Z4060,Z1072⟩⟩,⟨⟨Z281,Z1447,(R Z2802 u114 114),Z281⟩,⟨Z597,Z1791,Z3633,Z597⟩,⟨Z815,Z2047,Z3976,Z815⟩,⟨(R u95 Z1157 95),(R u110 Z2362 110),Z4091,(R u95 Z1157 95)⟩⟩,⟨⟨Z341,(R u126 Z1530 126),Z2946,Z341⟩,⟨Z628,(R u98 Z1840 98),Z3902,Z628⟩,⟨(R u82 Z906 82),Z2109,Z4012,(R u82 Z906 82)⟩,⟨Z1218,(R (R Z2537 u97 97) u114 114),Z4121,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u18 Z1302 18),Z2690,(R u65 Z116 65)⟩,⟨(R u65 Z446 65),(R u95 (R Z1600 u91 91) 95),(R u63 (R u59 Z3031 59) 63),(R u65 Z446 65)⟩,⟨(R u110 Z701 110),(R u98 Z1937 98),Z3930,(R u110 Z701 110)⟩,⟨(R u82 Z1010 82),(R (R Z2219 u111 111) u123 123),(R Z4040 u91 91),(R u82 Z1010 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1404,(R Z2751 u125 125),(R u1 Z213 1)⟩,⟨Z542,(R u98 Z1735 98),(R u126 (R u110 Z3222 110) 126),Z542⟩,⟨(R u48 Z786 48),Z2011,Z3958,(R u48 Z786 48)⟩,⟨(R u82 Z1103 82),(R Z2270 u112 112),Z4065,(R u82 Z1103 82)⟩⟩,⟨⟨(R Z298 u66 66),(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z2883 u55 55) u64 64) u184 184),(R Z298 u66 66)⟩,⟨Z605,(R Z1796 u97 97),Z3697,Z605⟩,⟨(R Z827 u112 112),(R Z2059 u112 112),Z3982,(R Z827 u112 112)⟩,⟨(R u95 Z1172 95),(R u126 (R u110 Z2374 110) 126),Z4103,(R u95 Z1172 95)⟩⟩,⟨⟨Z346,(R u126 Z1535 126),(R (R Z2960 u123 123) u125 125),Z346⟩,⟨Z646,Z1866,Z3907,Z646⟩,⟨Z917,(R u34 Z2119 34),Z4018,Z917⟩,⟨Z1225,(R u34 (R u18 Z2557 18) 34),Z4130,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1323 82),(R Z2696 u114 114),(R u65 Z126 65)⟩,⟨(R u65 Z452 65),(R (R (R Z1630 u31 31) u64 64) u160 160),Z3071,(R u65 Z452 65)⟩,⟨Z718,(R u110 (R u98 Z1949 98) 110),Z3938,Z718⟩,⟨Z1027,Z2223,(R Z4047 u91 91),Z1027⟩⟩,⟨⟨(R u65 Z232 65),Z1433,Z2782,(R u65 Z232 65)⟩,⟨Z551,Z1746,Z3488,Z551⟩,⟨(R u48 Z793 48),(R u48 Z2020 48),(R Z3964 u91 91),(R u48 Z793 48)⟩,⟨(R u82 Z1115 82),(R (R (R (R Z2297 u46 46) u47 47) u61 61) u173 173),Z4073,(R u82 Z1115 82)⟩⟩,⟨⟨Z310,(R u95 Z1484 95),Z2901,Z310⟩,⟨Z613,(R u98 Z1826 98),Z3866,Z613⟩,⟨(R u82 (R u65 Z859 65) 82),Z2088,Z3988,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1192,(R (R u48 (R (R Z2457 u46 46) u47 47) 48) u176 176),Z4110,Z1192⟩⟩,⟨⟨Z351,Z1540,Z2994,Z351⟩,⟨Z652,Z1892,Z3915,Z652⟩,⟨Z953,(R u98 Z2151 98),Z4023,Z953⟩,⟨Z1229,(R (R Z2641 u119 119) u123 123),Z4154,Z1229⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1259,Z2652,Z4160⟩,⟨Z400,Z1547,(R u126 Z3004 126),Z400⟩,⟨Z660,(R Z1900 u97 97),Z3922,Z660⟩,⟨(R u18 Z985 18),(R u59 Z2173 59),Z4031,(R u18 Z985 18)⟩⟩,⟨⟨Z139,(R u59 Z1345 59),(R (R (R Z2722 u55 55) u61 61) u181 181),Z139⟩,⟨Z497,(R u95 Z1640 95),(R (R Z3119 u123 123) u128 128),Z497⟩,⟨(R u95 Z767 95),(R (R (R Z1984 u47 47) u55 55) u167 167),Z3945,(R u95 Z767 95)⟩,⟨Z1065,Z2252,Z4054,Z1065⟩⟩,⟨⟨Z244,Z1440,(R u126 Z2794 126),Z244⟩,⟨Z565,Z1781,Z3524,Z565⟩,⟨Z805,Z2041,Z3970,Z805⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R u110 Z2309 110),Z4079,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z333,Z1502,(R (R Z2910 u119 119) u128 128),Z333⟩,⟨Z618,(R u98 Z1837 98),Z3899,Z618⟩,⟨(R u82 Z901 82),Z2102,Z4006,(R u82 Z901 82)⟩,⟨Z1210,Z2488,Z4118,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1282 u91 91),Z2680,(R u65 Z31 65)⟩,⟨Z405,(R u127 (R u95 Z1594 95) 127),(R u63 (R u59 Z3025 59) 63),Z405⟩,⟨Z670,(R u34 Z1918 34),Z3926,Z670⟩,⟨(R u82 Z1007 82),Z2205,(R Z4036 u91 91),(R u82 Z1007 82)⟩⟩,⟨⟨Z185,Z1399,(R (R Z2747 u119 119) u125 125),Z185⟩,⟨Z519,(R u34 (R u1 Z1668 1) 34),(R Z3123 u128 128),Z519⟩,⟨Z783,(R (R Z2008 u111 111) u119 119),Z3951,Z783⟩,⟨(R u18 Z1081 18),Z2259,Z4061,(R u18 Z1081 18)⟩⟩,⟨⟨Z282,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2859,Z282⟩,⟨Z599,Z1792,Z3639,Z599⟩,⟨Z817,Z2053,Z3977,Z817⟩,⟨Z1158,(R u126 (R u110 Z2363 110) 126),Z4093,Z1158⟩⟩,⟨⟨Z342,Z1532,Z2947,Z342⟩,⟨Z631,(R u98 Z1841 98),Z3903,Z631⟩,⟨(R u82 Z907 82),(R Z2112 u97 97),Z4013,(R u82 Z907 82)⟩,⟨Z1222,(R (R Z2538 u97 97) u114 114),Z4122,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1316 82),Z2691,(R u65 Z117 65)⟩,⟨(R u65 Z447 65),Z1606,(R u63 (R u59 Z3035 59) 63),(R u65 Z447 65)⟩,⟨(R u110 Z704 110),(R u110 (R u98 Z1942 98) 110),Z3934,(R u110 Z704 110)⟩,⟨(R u82 Z1011 82),(R Z2220 u123 123),(R Z4044 u91 91),(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1406,(R (R Z2752 u119 119) u125 125),(R u65 Z226 65)⟩,⟨Z543,(R u98 Z1736 98),(R u126 (R u110 Z3223 110) 126),Z543⟩,⟨(R u48 Z787 48),(R u48 Z2013 48),Z3959,(R u48 Z787 48)⟩,⟨(R u82 Z1107 82),(R Z2271 u112 112),Z4067,(R u82 Z1107 82)⟩⟩,⟨⟨Z300,(R u95 Z1474 95),(R (R (R Z2884 u55 55) u64 64) u184 184),Z300⟩,⟨Z607,Z1799,Z3730,Z607⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2063 u112 112),(R Z3983 u91 91),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1182,(R u126 (R u110 Z2375 110) 126),Z4104,Z1182⟩⟩,⟨⟨Z347,(R u126 Z1536 126),(R (R Z2961 u123 123) u125 125),Z347⟩,⟨Z648,Z1880,Z3912,Z648⟩,⟨Z935,(R u34 Z2132 34),Z4019,Z935⟩,⟨Z1226,(R u34 (R u18 Z2560 18) 34),Z4131,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1325 82),(R Z2697 u114 114),(R u65 Z127 65)⟩,⟨Z455,(R (R (R Z1631 u31 31) u64 64) u160 160),Z3091,Z455⟩,⟨Z724,Z1958,Z3940,Z724⟩,⟨Z1038,(R u48 Z2229 48),(R Z4048 u91 91),Z1038⟩⟩,⟨⟨(R u65 Z233 65),Z1436,Z2783,(R u65 Z233 65)⟩,⟨Z556,Z1777,Z3489,Z556⟩,⟨(R u48 Z795 48),Z2021,Z3965,(R u48 Z795 48)⟩,⟨(R u82 Z1120 82),(R (R (R (R Z2299 u46 46) u47 47) u61 61) u173 173),Z4074,(R u82 Z1120 82)⟩⟩,⟨⟨Z320,(R u95 Z1485 95),Z2904,Z320⟩,⟨Z614,(R u98 Z1827 98),Z3868,Z614⟩,⟨(R u82 (R u65 Z862 65) 82),Z2091,Z3994,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1197,(R (R (R u48 (R (R Z2458 u46 46) u47 47) 48) u64 64) u176 176),Z4111,Z1197⟩⟩,⟨⟨Z352,(R u126 Z1541 126),Z2995,Z352⟩,⟨Z653,Z1893,Z3916,Z653⟩,⟨(R Z964 u91 91),(R u110 (R u98 Z2154 98) 110),Z4024,(R Z964 u91 91)⟩,⟨Z1230,(R (R Z2642 u119 119) u123 123),Z4155,Z1230⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1268,Z2671,Z4162⟩,⟨Z401,(R u127 (R u95 Z1583 95) 127),(R u63 (R u59 Z3019 59) 63),Z401⟩,⟨Z663,(R Z1901 u97 97),(R Z3923 u91 91),Z663⟩,⟨(R u82 Z997 82),(R u59 Z2178 59),Z4032,(R u82 Z997 82)⟩⟩,⟨⟨Z172,(R u59 Z1350 59),(R (R (R Z2724 u55 55) u61 61) u181 181),Z172⟩,⟨Z498,(R Z1658 u128 128),(R (R Z3120 u123 123) u128 128),Z498⟩,⟨(R Z772 u111 111),Z1988,Z3946,(R Z772 u111 111)⟩,⟨Z1069,Z2253,Z4055,Z1069⟩⟩,⟨⟨Z275,(R Z1441 u91 91),Z2795,Z275⟩,⟨Z594,Z1789,Z3553,Z594⟩,⟨Z808,Z2043,Z3971,Z808⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R Z2328 u111 111) u125 125),Z4081,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z335,Z1503,(R Z2911 u128 128),Z335⟩,⟨Z621,(R u98 Z1838 98),Z3900,Z621⟩,⟨(R u82 Z902 82),Z2103,Z4008,(R u82 Z902 82)⟩,⟨Z1212,Z2499,Z4119,Z1212⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u18 Z1293 18),Z2681,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u65 Z440 65),(R u127 (R u95 Z1595 95) 127),(R u63 (R u59 Z3029 59) 63),(R u65 Z440 65)⟩,⟨(R (R Z694 u46 46) u142 142),(R u98 Z1932 98),Z3928,(R (R Z694 u46 46) u142 142)⟩,⟨(R u82 Z1008 82),Z2211,(R Z4038 u91 91),(R u82 Z1008 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1400,(R (R Z2748 u119 119) u125 125),(R Z190 u66 66)⟩,⟨Z531,(R u34 (R u1 Z1669 1) 34),(R u126 (R u110 Z3220 110) 126),Z531⟩,⟨(R u48 Z784 48),(R (R Z2009 u111 111) u119 119),Z3955,(R u48 Z784 48)⟩,⟨(R u18 Z1087 18),Z2265,Z4062,(R u18 Z1087 18)⟩⟩,⟨⟨Z287,(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R Z2880 u55 55) u64 64) u184 184),Z287⟩,⟨Z600,(R Z1794 u97 97),Z3641,Z600⟩,⟨Z820,Z2056,Z3978,Z820⟩,⟨(R u95 Z1160 95),(R u110 Z2364 110),Z4095,(R u95 Z1160 95)⟩⟩,⟨⟨Z344,(R u126 Z1533 126),Z2958,Z344⟩,⟨Z634,Z1850,Z3904,Z634⟩,⟨(R u82 Z910 82),(R Z2114 u97 97),Z4014,(R u82 Z910 82)⟩,⟨Z1223,(R (R Z2539 u97 97) u114 114),Z4127,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1319 82),Z2693,(R u65 Z118 65)⟩,⟨(R u65 Z449 65),(R (R (R Z1628 u31 31) u64 64) u160 160),(R u63 (R u59 Z3036 59) 63),(R u65 Z449 65)⟩,⟨(R u110 Z706 110),(R u98 Z1943 98),Z3936,(R u110 Z706 110)⟩,⟨(R u82 Z1012 82),(R (R Z2221 u111 111) u123 123),(R Z4045 u91 91),(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1413,Z2753,(R u65 Z227 65)⟩,⟨Z545,(R u98 Z1739 98),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z545⟩,⟨(R u48 Z790 48),(R u48 Z2016 48),Z3962,(R u48 Z790 48)⟩,⟨(R u82 Z1109 82),(R Z2275 u112 112),Z4068,(R u82 Z1109 82)⟩⟩,⟨⟨Z308,(R u95 Z1475 95),Z2897,Z308⟩,⟨Z611,(R u34 Z1810 34),Z3756,Z611⟩,⟨(R u18 (R u1 Z836 1) 18),Z2064,(R Z3984 u91 91),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1190,(R (R u110 Z2377 110) u112 112),Z4108,Z1190⟩⟩,⟨⟨Z349,Z1538,(R (R Z2964 u123 123) u125 125),Z349⟩,⟨Z650,Z1881,Z3913,Z650⟩,⟨Z941,(R u98 Z2145 98),Z4020,Z941⟩,⟨Z1227,Z2594,Z4149,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u82 Z1328 82),(R Z2699 u114 114),(R u65 Z128 65)⟩,⟨Z486,(R u95 Z1634 95),Z3111,Z486⟩,⟨(R u95 Z756 95),(R (R (R Z1979 u47 47) u55 55) u167 167),Z3942,(R u95 Z756 95)⟩,⟨Z1046,(R u48 Z2230 48),Z4050,Z1046⟩⟩,⟨⟨(R u65 Z237 65),Z1437,(R u126 Z2787 126),(R u65 Z237 65)⟩,⟨(R Z559 u91 91),Z1778,Z3495,(R Z559 u91 91)⟩,⟨(R u48 Z796 48),(R u48 Z2031 48),Z3966,(R u48 Z796 48)⟩,⟨(R u82 Z1121 82),(R (R (R (R Z2300 u46 46) u47 47) u61 61) u173 173),Z4075,(R u82 Z1121 82)⟩⟩,⟨⟨Z328,(R Z1498 u125 125),(R (R Z2906 u119 119) u128 128),Z328⟩,⟨Z615,(R u98 Z1828 98),Z3895,Z615⟩,⟨(R u82 (R u65 Z864 65) 82),Z2093,Z3995,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1199,(R (R (R u48 (R (R Z2459 u46 46) u47 47) 48) u64 64) u176 176),Z4112,Z1199⟩⟩,⟨⟨Z385,(R u126 Z1542 126),(R u126 Z2997 126),Z385⟩,⟨Z654,Z1894,Z3918,Z654⟩,⟨(R Z965 u91 91),(R u98 Z2157 98),Z4028,(R Z965 u91 91)⟩,⟨Z1231,(R (R Z2645 u119 119) u123 123),Z4156,Z1231⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
