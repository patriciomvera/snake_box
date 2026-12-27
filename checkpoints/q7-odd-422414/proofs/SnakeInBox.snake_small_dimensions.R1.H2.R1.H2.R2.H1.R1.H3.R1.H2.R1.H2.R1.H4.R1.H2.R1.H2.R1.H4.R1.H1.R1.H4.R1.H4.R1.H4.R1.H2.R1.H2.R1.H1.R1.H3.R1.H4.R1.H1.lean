import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16644333688) (lf 155655) (lf 155655)) (lf 106113677861009) (lf 811075) (lf 68727329415253)) (node (node (lf 87420906365067) (lf 15369683030) (lf 87420906365067) (lf 87420906365067)) (lf 7315365933) (lf 63228026183699) (lf 3391773)) (node (lf 30238650327059) (lf 6863008549520194945170) (lf 120960977617098) (lf 3490139)) (node (lf 8043618172539877081226) (lf 1414163272303001626) (lf 57731273252903) (lf 100065759117336))) (node (node (node (lf 4765048839) (lf 138550143057966) (lf 4765048839) (lf 4765048839)) (lf 434221) (lf 117661167575174) (lf 9298262528114529304756)) (node (node (lf 3288473615) (lf 131956428636256) (lf 3288473615) (lf 3288473615)) (lf 3154468903) (lf 5973385299) (lf 3244331)) (node (lf 118209782145159) (lf 12685090997) (lf 105180088500219139439820828) (lf 3309933)) (node (lf 8117414157133615939732) (lf 68723839311925) (lf 15906463915) (lf 102265050841116))) (node (node (node (lf 1006739467) (lf 117660227125306) (lf 1006739467) (lf 1006739467)) (lf 88859811084653856798556166) (lf 13758980235) (lf 1711436585663037532)) (node (node (lf 1812111379) (lf 16643981414) (lf 1812111379) (lf 1812111379)) (lf 62126769446957) (lf 48934106587159) (lf 3440955)) (node (lf 720660063086346376) (lf 101717107957911) (lf 139103053652125) (lf 3506553)) (node (lf 1318945) (lf 139100905906333) (lf 925743) (lf 105563719991326))) (node (node (node (lf 13624500363) (lf 12885737536) (lf 13624500363) (lf 13624500363)) (lf 32438747504683) (lf 15906480331) (lf 3285391)) (node (lf 14161436819) (lf 132503030800529) (lf 66526963769429) (lf 3342661)) (node (lf 87421711769747) (lf 106115288719513) (lf 1843360) (lf 100065222246416)) (node (lf 53330676293661) (lf 35738222010417) (lf 64329148424243) (lf 12482723875)))) (node (node (node (node (lf 1335431) (lf 102266258800686) (lf 1335431) (lf 1335431)) (lf 7084274890716363292816) (lf 1745097) (lf 112434676543674628493180980)) (node (node (lf 9731956871) (lf 136353804124246) (lf 9731956871) (lf 9731956871)) (lf 15906218155) (lf 118211795902611) (lf 3408159)) (node (lf 100615582834835) (lf 8929061901273685835922) (lf 120410617757850) (lf 3375457)) (node (lf 85837127663781805736280076) (lf 12685107371) (lf 1908841) (lf 119856968712216))) (node (node (node (lf 10134610055) (lf 117659958689846) (lf 10134610055) (lf 10134610055)) (lf 1482915) (lf 860233) (lf 1693419988130267224)) (node (node (lf 97316511015053) (lf 835685) (lf 97316511015053) (lf 97316511015053)) (lf 11879702699) (lf 7852466261) (lf 3457327)) (node (lf 7896026205551422750854) (lf 16443220149) (lf 123709890977949) (lf 3359091)) (node (lf 1302559) (lf 95509714816837451367415836) (lf 15168258218) (lf 123155772080156))) (node (node (node (lf 5033287691) (lf 15369453626) (lf 5033287691) (lf 5033287691)) (lf 1384489) (lf 14698504331) (lf 139104664527069)) (node (node (lf 3422773267) (lf 138554572243056) (lf 3422773267) (lf 3422773267)) (lf 91882494582086001678942224) (lf 1540279456911376406) (lf 3350935)) (node (lf 828750302635262088) (lf 35737953558581) (lf 9298167940976811278492) (lf 3375485)) (node (lf 53328528793629) (lf 1581243) (lf 7584194665) (lf 123155906297886))) (node (node (node (lf 112710479093899) (lf 138551351017536) (lf 112710479093899) (lf 112710479093899)) (lf 102815948431499) (lf 1654926) (lf 3449251)) (node (lf 10182981059645553156114) (lf 32439284441139) (lf 53332287234073) (lf 3342667)) (node (lf 120407060603027) (lf 136902151184565) (lf 827491) (lf 117657408552976)) (node (lf 88521357631633) (lf 1441187618913386528) (lf 1666395090623021106) (lf 14362001443)))) (node (node (node (node (lf 89070240874630) (lf 119858445107246) (lf 89070240874630) (lf 89070240874630)) (lf 352291) (lf 125358554317000) (lf 139104664576213)) (node (node (lf 11745222795) (lf 15369715802) (lf 11745222795) (lf 11745222795)) (lf 12684992653) (lf 120410953375891) (lf 3522847)) (node (lf 118208171548823) (lf 7852171315) (lf 68725987057755) (lf 3514795)) (node (lf 121506572230805) (lf 1548349) (lf 108807456308923179341512744) (lf 131951596797976))) (node (node (node (lf 13356032135) (lf 15369420854) (lf 13356032135) (lf 13356032135)) (lf 1876141) (lf 15638012103) (lf 136905641238713)) (node (node (lf 6493974569610265067656) (lf 16241279077) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 792729753094504590) (lf 14832804051) (lf 3309875)) (node (lf 84628054144109948558278664) (lf 31339772796967) (lf 121510733389981) (lf 3539315)) (node (lf 1288047087694561294) (lf 139100906021037) (lf 16175177933) (lf 133051376877596))) (node (node (node (lf 9597722763) (lf 136351925076026) (lf 9597722763) (lf 9597722763)) (lf 7046832169) (lf 6241755211) (lf 139104597409980)) (node (lf 10403094675) (lf 106114751783057) (lf 118211594469526) (lf 3506497)) (node (lf 50031738724379) (lf 66524816023607) (lf 6510321753) (lf 3506557)) (node (lf 35736342749201) (lf 1532087) (lf 925745) (lf 131951999451166))) (node (node (node (lf 918828891648401546) (lf 835651) (lf 918828891648401546) (lf 918828891648401546)) (lf 6862972516324592599178) (lf 6510157841) (lf 3383707)) (node (lf 99516339658901) (lf 63225610002451) (lf 1558296054712647754) (lf 3408215)) (node (lf 120407194820755) (lf 136902151184537) (lf 1876195) (lf 131951059927056)) (node (lf 123705863954577) (lf 12953526449) (lf 133605898215603) (lf 15033720928)))) (node (node (node (node (lf 1543626759) (lf 11677777966) (lf 1543626759) (lf 1543626759)) (lf 1400995) (lf 14430052551) (lf 139104933028021)) (node (node (lf 6420178585566483398790) (lf 136354072559706) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1433647) (lf 1089988771796639890) (lf 3260709)) (node (lf 118208171532435) (lf 12416622771) (lf 68725718605853) (lf 3309923)) (node (lf 121506572181645) (lf 68723839311931) (lf 136904835670185) (lf 86871887822876))) (node (node (node (lf 110511187435657) (lf 136351656640566) (lf 110511187435657) (lf 110511187435657)) (lf 56628540153895) (lf 1663051) (lf 16712007864)) (node (node (lf 792721505079378056) (lf 16912449637) (lf 792721505079378056) (lf 792721505079378056)) (lf 35737416622097) (lf 14832803989) (lf 3506487)) (node (lf 101715094462613) (lf 1396146674501828630) (lf 139103322218701) (lf 3375481)) (node (lf 87421577519247) (lf 106115557073053) (lf 139104396091597) (lf 10940039198))) (node (node (node (lf 11476787339) (lf 119859653066816) (lf 11476787339) (lf 11476787339)) (lf 15637815465) (lf 630797) (lf 3162371)) (node (lf 12013723795) (lf 132504104607917) (lf 53332287348809) (lf 3195205)) (node (lf 50029859659787) (lf 66524816023605) (lf 1843420) (lf 85771570872336)) (node (lf 35736342732825) (lf 1499295) (lf 16175169712) (lf 11677319203))) (node (node (node (lf 25840603766799) (lf 16912449603) (lf 25840603766799) (lf 25840603766799)) (lf 3020251149) (lf 50033618231379) (lf 3375385)) (node (lf 1237015) (lf 133603213615283) (lf 121510733439179) (lf 3293529)) (node (lf 6862900449933387776138) (lf 9150449853405433495704) (lf 7047274595) (lf 85772107743256)) (node (lf 123705863938201) (lf 869298094524989600) (lf 133605831098546) (lf 16107462768))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16912449571) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 123705863905425) (lf 630857) (lf 68727329415221)) (node (node (lf 9731956875) (lf 14362132566) (lf 9731956875) (lf 9731956875)) (lf 7315234829) (lf 102158438002440724053245970) (lf 3490077)) (node (lf 30238650327047) (lf 8929061901273753084066) (lf 990912328639266970) (lf 3539291)) (node (lf 1286173) (lf 1414163272302936090) (lf 6913024071) (lf 102264782405656))) (node (node (node (lf 9597689991) (lf 102266795671606) (lf 9597689991) (lf 9597689991)) (lf 10773348927599370633250) (lf 1646665) (lf 9298276040562678857908)) (node (node (lf 1140957193) (lf 133055940280416) (lf 1140957193) (lf 1140957193)) (lf 3154468879) (lf 6241820755) (lf 3309867)) (node (lf 6715326495144419672198) (lf 12416622741) (lf 123709890978005) (lf 3342701)) (node (lf 8117414157133615939724) (lf 35738221912093) (lf 15839543498) (lf 105563585773596))) (node (node (node (lf 2885787659) (lf 119859250413626) (lf 2885787659) (lf 2885787659)) (lf 100616656707719) (lf 14698520779) (lf 1711436585663037500)) (node (node (lf 3422724115) (lf 16912449638) (lf 3422724115) (lf 3422724115)) (lf 35737416572945) (lf 47834326425623) (lf 3506491)) (node (lf 828750302635278484) (lf 12282388631) (lf 9298167940976811344076) (lf 3539321)) (node (lf 18144022470681) (lf 7084401006900703232156) (lf 843823) (lf 10603749406))) (node (node (node (lf 7453250302387237781643) (lf 131954281152576) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 10994466657705893576714) (lf 15906611405) (lf 3293443)) (node (lf 7748434236364146507923) (lf 132504104607889) (lf 53332287332377) (lf 3293511)) (node (lf 87421711769739) (lf 136901614297257) (lf 1859683) (lf 102264245534736)) (node (lf 53328528744465) (lf 11806208974138999439392) (lf 1666395641519816786) (lf 12483584058)))) (node (node (node (node (lf 1204363) (lf 105564793733166) (lf 1204363) (lf 1204363)) (lf 8265006124671624741008) (lf 1876169) (lf 139104933028083)) (node (node (lf 10671497359) (lf 138552827412566) (lf 10671497359) (lf 10671497359)) (lf 12685025453) (lf 133605361361107) (lf 3440927)) (node (lf 118207768879251) (lf 1482805) (lf 1810525) (lf 3408225)) (node (lf 121506840682651) (lf 12550824107) (lf 66528037642343) (lf 123155503644696))) (node (node (node (lf 11208351879) (lf 119858981978166) (lf 11208351879) (lf 11208351879)) (lf 1482921) (lf 598025) (lf 1693419988130267192)) (node (node (lf 97316511015049) (lf 1876070) (lf 97316511015049) (lf 97316511015049)) (lf 97318524510351) (lf 5973385237) (lf 3211569)) (node (lf 1253401) (lf 16443154581) (lf 139103053766869) (lf 3391859)) (node (lf 18144022454295) (lf 103916399665309) (lf 1941613) (lf 15369207836))) (node (node (node (lf 2885902347) (lf 12483084346) (lf 2885902347) (lf 2885902347)) (lf 3288670247) (lf 1663115) (lf 139104664527037)) (node (node (lf 5570256915) (lf 136355683172466) (lf 5570256915) (lf 5570256915)) (lf 132503030849709) (lf 1540278906820018198) (lf 3375425)) (node (lf 1269787) (lf 66524279136309) (lf 9298154428528259072156) (lf 3391869)) (node (lf 18144022437905) (lf 1581239) (lf 7584194609) (lf 10604027934))) (node (node (node (lf 95118293082253) (lf 14362001475) (lf 95118293082253) (lf 95118293082253)) (lf 12550774955) (lf 1622158) (lf 3482023)) (node (lf 86321931657363) (lf 63225610018867) (lf 66526963769369) (lf 3211601)) (node (lf 102814874558603) (lf 136901614280857) (lf 860261) (lf 119856431841296)) (node (lf 123705863954589) (lf 1441187618644951072) (lf 134706483716307) (lf 14362632278)))) (node (node (node (node (lf 1105927) (lf 123156980039726) (lf 1105927) (lf 1105927)) (lf 417827) (lf 1630279) (lf 139104664576181)) (node (node (lf 10671480967) (lf 14630568026) (lf 10671480967) (lf 10671480967)) (lf 15906349229) (lf 133605092909203) (lf 3178789)) (node (lf 100615582834823) (lf 3825639445) (lf 53332555816989) (lf 3539297)) (node (lf 103914386186381) (lf 35738222026805) (lf 136905372803273) (lf 133051108442136))) (node (node (node (lf 84122371432583) (lf 12214648886) (lf 84122371432583) (lf 84122371432583)) (lf 1876149) (lf 13490512009) (lf 16712106216)) (node (node (lf 720655664502898824) (lf 16242221170) (lf 720655664502898824) (lf 720655664502898824)) (lf 1450033) (lf 16443416787) (lf 3359031)) (node (lf 84628054252200188107210772) (lf 30239992635415) (lf 139103053766813) (lf 3309941)) (node (lf 1288046537603203086) (lf 139100906021021) (lf 16175177901) (lf 136349911810076))) (node (node (node (lf 10403029131) (lf 138550948364346) (lf 10403029131) (lf 10403029131)) (lf 11879653543) (lf 7315497035) (lf 139104597278908)) (node (lf 12013707411) (lf 132504104607919) (lf 14430126230) (lf 3522881)) (node (lf 32437673615379) (lf 66524279136297) (lf 53332555800609) (lf 3539325)) (node (lf 53328528793617) (lf 1532079) (lf 132507057856689) (lf 133051511095326))) (node (node (node (lf 1171471) (lf 16107044931) (lf 1171471) (lf 1171471)) (lf 1417261) (lf 7584096273) (lf 3244303)) (node (lf 117108525703317) (lf 92487031301390908245950482) (lf 1558296054712647706) (lf 3424599)) (node (lf 120407194820747) (lf 136901614182553) (lf 1908965) (lf 133050571571216)) (node (lf 123708011454623) (lf 12953526433) (lf 134156727894226) (lf 835619)))) (node (node (node (node (lf 2617368583) (lf 131953073193006) (lf 2617368583) (lf 2617368583)) (lf 1466531) (lf 13490512007) (lf 136905641074869)) (node (node (lf 1187857) (lf 138553095848026) (lf 1187857) (lf 1187857)) (lf 3288719403) (lf 1089990970819895442) (lf 3309861)) (node (lf 118209782145171) (lf 12685058227) (lf 68725987057741) (lf 3342691)) (node (lf 121508719730837) (lf 68723570860085) (lf 1080992018976014504) (lf 10940022812))) (node (node (node (lf 900812294115631238) (lf 138550679928886) (lf 900812294115631238) (lf 900812294115631238)) (lf 30239724199943) (lf 1486229663507824650) (lf 136905574121656)) (node (node (lf 792721505079361672) (lf 16913309820) (lf 792721505079361672) (lf 792721505079361672)) (lf 62126769446959) (lf 16443416725) (lf 3522871)) (node (lf 101715094462601) (lf 1396146674501730326) (lf 123709890863261) (lf 3408249)) (node (lf 10671579279) (lf 139101174472877) (lf 139104396091565) (lf 95668115193886))) (node (node (node (lf 13624270987) (lf 123158187999296) (lf 13624270987) (lf 13624270987)) (lf 15637881001) (lf 7315628109) (lf 3187075)) (node (lf 14161207443) (lf 132503030833297) (lf 66526963769431) (lf 3227973)) (node (lf 50031738740763) (lf 66524816023593) (lf 15101296800) (lf 86871082516496)) (node (lf 53328528777241) (lf 1433759) (lf 16175136944) (lf 11678277678))) (node (node (node (lf 25840603750411) (lf 119861129461846) (lf 25840603750411) (lf 25840603750411)) (lf 7315234859) (lf 63228026200147) (lf 3424537)) (node (lf 30238650343447) (lf 133602810945683) (lf 121510733439131) (lf 3359067)) (node (lf 8043618172539944263826) (lf 1531963) (lf 57731273482279) (lf 86871619387416)) (node (lf 106113677893777) (lf 581699) (lf 2007157) (lf 16241279011))))) (node (node (node (node (node (lf 1138823) (lf 16912769148) (lf 1138823) (lf 1138823)) (lf 123708011454617) (lf 11953940565911115726914) (lf 68727597867061)) (node (node (lf 87420906365063) (lf 131955757547606) (lf 87420906365063) (lf 87420906365063)) (lf 11879686315) (lf 120410953392339) (lf 3522845)) (node (lf 47832447049751) (lf 8929043885775664726162) (lf 120960977617050) (lf 3244381)) (node (lf 85837127537679366701088780) (lf 1414162721943142426) (lf 6913024039) (lf 105563317338136))) (node (node (node (lf 10134560903) (lf 105565330604086) (lf 10134560903) (lf 10134560903)) (lf 1384611) (lf 598087) (lf 2039929)) (node (node (lf 3288473609) (lf 136354475212896) (lf 3288473609) (lf 3288473609)) (lf 3154436111) (lf 7852433491) (lf 3326251)) (node (lf 7895918115861830975622) (lf 16443187381) (lf 123709890977997) (lf 3211631)) (node (lf 8117414155484147122316) (lf 68723839311917) (lf 15839543466) (lf 117658213859356))) (node (node (node (lf 1812062219) (lf 123157785346106) (lf 1812062219) (lf 1812062219)) (lf 783718705347707014) (lf 120410282221707) (lf 1711436585662906428)) (node (node (lf 1812127763) (lf 133057014022256) (lf 1812127763) (lf 1812127763)) (lf 62126769446953) (lf 1540279456911474758) (lf 3522875)) (node (lf 828746454143238280) (lf 828762948696850582) (lf 8265136760400524181660) (lf 3187075)) (node (lf 18144022470673) (lf 9298023808194401697964) (lf 201218144911406) (lf 117658348077086))) (node (node (node (lf 42333143965709) (lf 133053792796736) (lf 42333143965709) (lf 42333143965709)) (lf 10994520700901422022666) (lf 15906480269) (lf 3326211)) (node (lf 46731190542357) (lf 7084346957107568115856) (lf 66526426865689) (lf 3342663)) (node (lf 120407194837147) (lf 136901614297241) (lf 13060754226330580041762) (lf 105562780467216)) (node (lf 53330676293657) (lf 1441187618913452080) (lf 1666395641519816754) (lf 12885426211)))) (node (node (node (node (lf 1335435) (lf 11677491246) (lf 1335435) (lf 1335435)) (lf 1335331) (lf 1745101) (lf 136905641320661)) (node (node (lf 11745239183) (lf 123159932829786) (lf 11745239183) (lf 11745239183)) (lf 11879686285) (lf 133604958691475) (lf 3473695)) (node (lf 87421443301511) (lf 3825639475) (lf 53332555817045) (lf 3440993)) (node (lf 86322065875085) (lf 12550758555) (lf 66527500755017) (lf 15369175064))) (node (node (node (lf 13355835527) (lf 123157516910646) (lf 13355835527) (lf 13355835527)) (lf 1876137) (lf 7047159881) (lf 1693419988130136120)) (node (node (lf 97317584773263) (lf 16107044965) (lf 97317584773263) (lf 97317584773263)) (lf 11879702671) (lf 6241820693) (lf 3162419)) (node (lf 31338296188951) (lf 9002857885867424759956) (lf 121510733455517) (lf 3424627)) (node (lf 1288047087694594070) (lf 139100906021045) (lf 13429734148748914294828) (lf 10469818396))) (node (node (node (lf 5033385995) (lf 131953878499386) (lf 5033385995) (lf 5033385995)) (lf 7046766631) (lf 14698504331) (lf 139104664395965)) (node (node (lf 5570453523) (lf 138554706460786) (lf 5570453523) (lf 5570453523)) (lf 97318524493969) (lf 118211661586583) (lf 3408193)) (node (lf 32437673631771) (lf 35737953558569) (lf 9298167940976408625308) (lf 3416479)) (node (lf 35736342749209) (lf 1581231) (lf 925801) (lf 15369224222))) (node (node (node (lf 112710479126669) (lf 14630469699) (lf 112710479126669) (lf 112710479126669)) (lf 11745452171) (lf 13557612686) (lf 3514795)) (node (lf 99516071190675) (lf 32439284424723) (lf 103972048106303450790821912) (lf 3162451)) (node (lf 120407060603019) (lf 106115288604825) (lf 893029) (lf 123154966773776)) (node (lf 88521357598865) (lf 12953559225) (lf 134706483716275) (lf 14630469667)))) (node (node (node (node (lf 1006706695) (lf 11677769774) (lf 1006706695) (lf 1006706695)) (lf 811043) (lf 56630687883271) (lf 134706483601589)) (node (node (lf 11745222791) (lf 131956025983066) (lf 11745222791) (lf 11745222791)) (lf 15906218125) (lf 133605361344659) (lf 3195173)) (node (lf 118207768879239) (lf 7852204085) (lf 68725718605909) (lf 3162467)) (node (lf 121508719763613) (lf 35738222026797) (lf 136905372803241) (lf 136349643374616))) (node (node (node (lf 110511187370119) (lf 131953610063926) (lf 110511187370119) (lf 110511187370119)) (lf 1026919682631073954) (lf 15638012041) (lf 136905574121656)) (node (node (lf 792713258540826760) (lf 16643981413) (lf 792713258540826760) (lf 792713258540826760)) (lf 35737416622125) (lf 14295916693) (lf 3408183)) (node (lf 84628054252200188107210760) (lf 11437233557518980268054) (lf 139103322218709) (lf 3342709)) (node (lf 10805829783) (lf 106115557138589) (lf 16980484301) (lf 138548935098396))) (node (node (node (lf 13624254603) (lf 12885450816) (lf 13624254603) (lf 13624254603)) (lf 15637749927) (lf 761933) (lf 139104060407996)) (node (lf 14161191059) (lf 132503030849681) (lf 14430027926) (lf 3547567)) (node (lf 50029859659795) (lf 66524279136281) (lf 6510288929) (lf 3383707)) (node (lf 53330676293663) (lf 1532063) (lf 16175169768) (lf 136350046027806))) (node (node (node (lf 17043571204107) (lf 16241279043) (lf 17043571204107) (lf 17043571204107)) (lf 3288703019) (lf 1513271052548505616) (lf 3178773)) (node (lf 117110136348821) (lf 92487031319405306755432466) (lf 1558296054712582170) (lf 3490135)) (node (lf 120409073868947) (lf 7084382990303170461848) (lf 1941733) (lf 136349106503696)) (node (lf 88521223381137) (lf 12953460897) (lf 134156727894194) (lf 1335398)))) (node (node (node (node (lf 2617434119) (lf 133052584837166) (lf 2617434119) (lf 2617434119)) (lf 1859747) (lf 118210990497927) (lf 9298276040563618513076)) (node (node (lf 26939175854093) (lf 15369764960) (lf 26939175854093) (lf 26939175854093)) (lf 3288719399) (lf 1089990970954113170) (lf 3326245)) (node (lf 118208171532423) (lf 12148170901) (lf 53332555702301) (lf 3342697)) (node (lf 6936696433977169445004) (lf 68723570860077) (lf 1117020815994978472) (lf 95667980976156))) (node (node (node (lf 900812294652502150) (lf 105565599039546) (lf 900812294652502150) (lf 900812294652502150)) (lf 56628540203047) (lf 14698520779) (lf 2072701)) (node (node (lf 1204243) (lf 16107044966) (lf 1204243) (lf 1204243)) (lf 62125695688721) (lf 1098999269653364884) (lf 3359035)) (node (lf 101715094446217) (lf 1396146124410372118) (lf 139103322218653) (lf 3424633)) (node (lf 10671546511) (lf 139101174472861) (lf 9298240007367613317292) (lf 100066161770526))) (node (node (node (lf 11476885643) (lf 12885729344) (lf 11476885643) (lf 11476885643)) (lf 15637749897) (lf 7315496973) (lf 3227907)) (node (lf 12013756563) (lf 106114751733905) (lf 53332287348761) (lf 3260741)) (node (lf 50031738707987) (lf 66524816023577) (lf 15101296800) (lf 10939924496)) (node (lf 35736342732817) (lf 864793395251757214) (lf 132506990739632) (lf 12214255651))) (node (node (node (lf 25840603750407) (lf 123159664394326) (lf 25840603750407) (lf 25840603750407)) (lf 3288702989) (lf 63228026216531) (lf 3490073)) (node (lf 47830836387863) (lf 133602945163411) (lf 121510733373595) (lf 3391835)) (node (lf 8043618172539944263818) (lf 33539064487963) (lf 7047274567) (lf 10939990040)) (node (lf 123705863938193) (lf 614467) (lf 68727597867123) (lf 16241680498))))) (node (node (node (node (node (lf 1204359) (lf 100067235512366) (lf 1204359) (lf 1204359)) (lf 123708011454609) (lf 1679561) (lf 112434528969722038816768052)) (node (node (lf 96216999387271) (lf 133055269191766) (lf 96216999387271) (lf 96216999387271)) (lf 12684992683) (lf 133605092925651) (lf 3359007)) (node (lf 87421443301523) (lf 8929061900174174208146) (lf 120960977551514) (lf 3318163)) (node (lf 85837127663781805736280084) (lf 12685107379) (lf 6912794663) (lf 117657945423896))) (node (node (node (lf 13355786375) (lf 12214362166) (lf 13355786375) (lf 13355786375)) (lf 1417379) (lf 729161) (lf 66528305946681)) (node (node (lf 79724190736521) (lf 138553498501216) (lf 79724190736521) (lf 79724190736521)) (lf 11142049619144025096206) (lf 6241853525) (lf 3359023)) (node (lf 7896026202252887867526) (lf 12685058197) (lf 139103322218715) (lf 3285391)) (node (lf 8117414157133615890572) (lf 68723839311901) (lf 15839346858) (lf 119857237147676))) (node (node (node (lf 2885804043) (lf 12483076154) (lf 2885804043) (lf 2885804043)) (lf 819747502366670982) (lf 1794251) (lf 1711436585126035516)) (node (node (lf 5570224147) (lf 136355548954736) (lf 5570224147) (lf 5570224147)) (lf 62126769446929) (lf 1540279456911474710) (lf 3277117)) (node (lf 828750302635278472) (lf 1515577) (lf 9298167940976811344028) (lf 3219847)) (node (lf 35736342749213) (lf 9298010295745849426076) (lf 1974385) (lf 119857371365406))) (node (node (node (lf 86321394720907) (lf 136352327729216) (lf 86321394720907) (lf 86321394720907)) (lf 11745468587) (lf 1654982) (lf 3350935)) (node (lf 10182981059645284720658) (lf 1466419) (lf 66526963769417) (lf 3162443)) (node (lf 102814874558611) (lf 106115288703129) (lf 133056209641634) (lf 9664225296)) (node (lf 53330676293649) (lf 1441187618913452064) (lf 1666395641519685682) (lf 12886237248)))) (node (node (node (node (lf 1335443) (lf 117659421818926) (lf 1335443) (lf 1335443)) (lf 319523) (lf 1876181) (lf 136905641320629)) (node (node (lf 10671480971) (lf 14630559834) (lf 10671480971) (lf 10671480971)) (lf 15906250925) (lf 133605361377491) (lf 3490079)) (node (lf 100615985504407) (lf 4094074931) (lf 53332555817037) (lf 3490145)) (node (lf 103914386186389) (lf 846779546229620890) (lf 66527500754985) (lf 10201382936))) (node (node (node (lf 13355901063) (lf 12214640694) (lf 13355901063) (lf 13355901063)) (lf 1482925) (lf 7047028745) (lf 1693419987324829752)) (node (node (lf 97316510998665) (lf 16108003440) (lf 97316510998665) (lf 97316510998665)) (lf 11745452175) (lf 7852433429) (lf 3277107)) (node (lf 48932092846103) (lf 1499191) (lf 139103053766861) (lf 3506547)) (node (lf 1288047087694594062) (lf 103916399599773) (lf 16980517101) (lf 131951865233436))) (node (node (node (lf 5033517067) (lf 133053390143546) (lf 5033517067) (lf 5033517067)) (lf 3825606697) (lf 630859) (lf 139104597410012)) (node (node (lf 10134659219) (lf 138555109113976) (lf 10134659219) (lf 10134659219)) (lf 132503030849705) (lf 14430126278) (lf 3440961)) (node (lf 50029859676187) (lf 35737953558553) (lf 1843297) (lf 3441021)) (node (lf 53328528793625) (lf 1581215) (lf 7584161841) (lf 10604036126))) (node (node (node (lf 112711552966797) (lf 15033172035) (lf 112711552966797) (lf 112711552966797)) (lf 12550758539) (lf 6510190609) (lf 3547567)) (node (lf 117108257235091) (lf 63225878470707) (lf 1794139) (lf 3359063)) (node (lf 120409073885339) (lf 136902151184553) (lf 958565) (lf 9664512016)) (node (lf 123705863954585) (lf 12953559217) (lf 134706483585203) (lf 14631067738)))) (node (node (node (node (lf 2617319431) (lf 15369355310) (lf 2617319431) (lf 2617319431)) (lf 1368227) (lf 12027736542807803314182) (lf 139104933028053)) (node (node (lf 11745353871) (lf 133055537627226) (lf 11745353871) (lf 11745353871)) (lf 8707709976289488486540) (lf 981902380739747986) (lf 3227941)) (node (lf 118209782161559) (lf 7852236853) (lf 68725718605901) (lf 3195235)) (node (lf 103914386137229) (lf 35738222026781) (lf 132506789159081) (lf 138548666662936))) (node (node (node (lf 92919001391241) (lf 133053121708086) (lf 92919001391241) (lf 92919001391241)) (lf 1368103) (lf 127556839325832) (lf 16712106168)) (node (node (lf 792721505079378060) (lf 16644874360) (lf 792721505079378060) (lf 792721505079378060)) (lf 35737416622121) (lf 16443482325) (lf 3424567)) (node (lf 84122774184073) (lf 1396146674501828646) (lf 123709890928797) (lf 3252619)) (node (lf 10805829775) (lf 139101174472885) (lf 16980484269) (lf 10603487262))) (node (node (node (lf 10403045515) (lf 117660629778496) (lf 10403045515) (lf 10403045515)) (lf 12416589993) (lf 893005) (lf 1139544861982818492)) (node (lf 10403111059) (lf 106114751766673) (lf 53332287348821) (lf 3178821)) (node (lf 32437673615371) (lf 35737953542169) (lf 1585320401323098144) (lf 83572547584016)) (node (lf 18143888220177) (lf 1499311) (lf 132506990739632) (lf 138549069316126))) (node (node (node (lf 17043571204103) (lf 16643981379) (lf 17043571204103) (lf 17043571204103)) (lf 4094009387) (lf 1728595) (lf 3277077)) (node (lf 954862087519248530) (lf 102816485367955) (lf 1558295504352788506) (lf 3539287)) (node (lf 120409073868939) (lf 9150449853405433594008) (lf 2007269) (lf 138548129792016)) (node (lf 106113677893785) (lf 106115557171377) (lf 134156727763122) (lf 16107044899)))) (node (node (node (node (lf 4764917767) (lf 136351119769646) (lf 4764917767) (lf 4764917767)) (lf 368681) (lf 14430036103) (lf 9150688575524852891828)) (node (node (lf 1140973577) (lf 15033221216) (lf 1140973577) (lf 1140973577)) (lf 3288719375) (lf 1744981) (lf 3162407)) (node (lf 118209782210711) (lf 16443154611) (lf 68725987057693) (lf 3244397)) (node (lf 8117288054694580748428) (lf 68723570860061) (lf 15906660555) (lf 100066027552796))) (node (node (node (lf 1138699) (lf 12482797626) (lf 1138699) (lf 1138699)) (lf 56628540137479) (lf 1679563) (lf 68727329235005)) (node (node (lf 1543675923) (lf 16241279078) (lf 1543675923) (lf 1543675923)) (lf 35737416605713) (lf 1761367) (lf 3391803)) (node (lf 6789122479188201341064) (lf 12416639155) (lf 139103053717661) (lf 3449251)) (node (lf 720663361889681550) (lf 139100905971869) (lf 925799) (lf 102265185058846))) (node (node (node (lf 13624369291) (lf 15369502784) (lf 13624369291) (lf 13624369291)) (lf 1400875) (lf 14832738507) (lf 3260675)) (node (lf 14161240211) (lf 132504104607913) (lf 66526426882073) (lf 3293509)) (node (lf 50031738707979) (lf 136901614297269) (lf 15101296800) (lf 95667175669776)) (node (lf 53328528777233) (lf 1581121) (lf 1990771) (lf 12215148598))) (node (node (node (lf 9961448974183116652550) (lf 14362124374) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 7315267629) (lf 50033618214931) (lf 3522841)) (node (lf 47832447000599) (lf 133603213598867) (lf 120410684874907) (lf 3440987)) (node (lf 8043618171440365453450) (lf 1414163272303001642) (lf 7047274535) (lf 95667712540696)) (node (lf 123708011454621) (lf 680003) (lf 66528306159701) (lf 16643981347))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xaf615e82c71015 0xaf43af82bb0ec9 0x2064046876e8577 0x206215ec5bf0b82) (w 0x206a468c8bd0b82 0x234646885bf0b86 0x1b2c469c7550d0d 0x11a246bc1ad11ab)) (q (w 0x13ac3c748d980b2 0x23763aa86ca91b7 0x231c45084eb0f21 0x23860ad81ac91bf) (w 0x11a2471c0590131 0x19bc36948e5811a 0x230446d889e8da7 0xfac33686d091b7))) (q (q (w 0x1cfc39e48e78d1e 0x18ac475c6cf11d3 0xa423548ed87d6 0x23c60ad884491df) (w 0x1c32353c7550d4d 0x1cf639e88f38e7e 0x23d6449815b1095 0x11a247bc8d30e11)) (q (w 0x1d5438448f980e6 0x1af63aa86bc91f7 0x88c36f87070d35 0x140247fc40511fb) (w 0x104c2334901888e 0x241602b84689207 0x11a2483c4490a0e 0x19bc3484909887e)))) (q (q (q (w 0x242e044846a8d23 0x2382015c02b08d5 0x243e0ea890d820a 0x11aa488c3970f5d) (w 0x245603989138826 0x6ba48bc11509a9 0x246e0ea891982b6 0x24760ea81d10ed9)) (q (w 0xbfe10d82ff0021 0x1a4c356c7450d59 0xcda179c22305e6 0xe641f2491f86a2) (w 0x248e19286229243 0x24960e780fb0361 0x1b2a493c3190601 0xf9c1bf89298d7a))) (q (q (w 0x21a2495c1d50732 0x24b642c885b0a4e 0x157a497c5af0ba9 0x182c2fb4931840a) (w 0x24d62d785a29267 0x24de1f488d50361 0x1c2a49cc3670469 0x1eea49dc74b0e9a)) (q (w 0x4249ec3cf079a 0x19c43a4493f8fd6 0x250e388870e9283 0x19a435b49458da2) (w 0x1a1a35bc33b0cd3 0x1d3436649479282 0x252e1f489498e96 0x25360b4816d0021))))) (q (q (q (q (w 0x1c244a7c7550df5 0x254e33686c292a3 0x1a2435fc74d0d7d 0x254e4a9870092ab) (w 0x255e3f1894d1085 0x5ac3f7c7ef0021 0x5be4ab816f02ce 0x424abc94f0e91)) (q (w 0x1f9c0084959900a 0x1fc63f880108fcf 0x10423f1c7e30021 0x24e24adc5390a6a) (w 0x10f4283493986da 0x19ac354495d8a5e 0x5f4005817a8cd7 0x5f63aa86b282f7))) (q (q (w 0x1b2a354c8eb0c59 0x258619d895f82fa 0x1ae24b1c2e70701 0x1a3c19d89658cda) (w 0x15d42bb864e92cf 0x25ae39f86f292d3 0x25be264896d8d16 0x1a2a4b8c7550ddd)) (q (w 0x1f7c00849738cd2 0x20a41a888888fbf 0x14bc208497590ae 0x20a426d88388a5f) (w 0x25c43844977905a 0x25ee3a6874a92f3 0x2292336c66d0d1d 0x1a3e416885b06a2)))) (q (q (q (w 0x1a6417a86610d5d 0x22043f582348cc3 0x25f636b84048fd7 0x25fe2ba85770ca1) (w 0x201645d88050469 0x199e11186670d39 0xc4e202831311f9 0x141a34ec6ef0991)) (q (w 0x182c31b46ef8892 0x26064a283e891fb 0x424c1c08f0fcd 0x1afc35a498581ba) (w 0x262619e8381130f 0x1bf24c5c60b0be9 0x263e378898d8e9a 0x18ca4c8c41908d5))) (q (q (w 0x16e42ec49938c16 0x265e1a38636932b 0xc9c25c819b01ed 0x119c02d80988337) (w 0x25bc0d8499988d6 0x224a4cdc7bb101e 0x267e45f899d88fa 0x26861cc83970f69)) (q (w 0x268e42583970f59 0x26963d88397109d 0x269e3ce83a71041 0x424d4c8e70361) (w 0x122426949ab8fb6 0x91610b8244935b 0x26be2b985770c69 0x26c640784db103d)))))) (q (q (q (q (q (w 0x26ce14382930b4d 0xdda4dac5890bb5 0x1cb21bbc3790456 0x1cb636083798e7e) (w 0x11aa4dbc7550e51 0x25423549b9883e 0x95c17249bb883e 0x26fe4a483e6937b)) (q (w 0x250439449c18c8a 0x270e12d84369283 0x424e2c4731109 0x11aa4e3c11d0232) (w 0x24a41c049c9805e 0x27363a286589397 0x273e11180030d26 0x18b22ffc5ff0c59))) (q (q (w 0x17f43ea49d189d6 0x1cae3a6872a93a7 0x17924eac2b30bb1 0x1f5a394c6710e52) (w 0x196400149d393a6 0x112423446598cb6 0x275e16985da8cb7 0x1fc24ecc5fd0bcd)) (q (w 0x12c42a649db82e2 0xd3c1a887948a9b 0x277e494838293bb 0x278640383511015) (w 0x1b124f1c34f1045 0xd544e8466f8cde 0x8742b885668d8b 0x274635e87488acf)))) (q (q (q (w 0x17602e805f0b51 0x16a24f2c44708d1 0x16924f3c05900b6 0x17ec2f249e98b5e) (w 0x17ec1c8865293d7 0x261e4c3833693db 0x1f024f7c5af0c9d 0x27143b449f186a2)) (q (w 0x27d617785e893e7 0x1404297c52b0a5d 0x27e620c846693ef 0x13424fdc95f0671) (w 0xbbc1c049fd8216 0x280616e80b093ff 0x280e08681070021 0x1bb2502c4b70ca9))) (q (q (w 0x1b9a376c6d70e8a 0x149c2ac46e78e8a 0x24c04b89aa940f 0x282e22385089413) (w 0x1dc2506c6170ca5 0xaee15d881b0572 0x1352507c35510cd 0x12c42ac4a118832)) (q (w 0x28442698a138822 0x285e2478508942b 0x1e8a50cc5250821 0x25c2344a1b873e) (w 0x260e0498982943b 0x17542ec82590b39 0x288627f84d2943f 0x1042511c5ab13a9))))) (q (q (q (q (w 0xc943104a258962 0x2862513c6330c72 0x96c2cd4a198a46 0x42514c6330c6e) (w 0x1d24323477d8efa 0x273436b46718ce2 0x273a36bc4050006 0x188a176c2e905da)) (q (w 0x424e6c64d0652 0xd3c3bf4225844a 0x26042ab4a2b900e 0x151c20685489303) (w 0x152624784d28a8f 0x194a516c44708cd 0x96c31b4a2f8a4e 0x1984111425b8c66))) (q (q (w 0xe261c486508cc3 0x6b4518c8f70aad 0x28d607e81ac9467 0x6ba51bc74d0d11) (w 0x7441c08a3992aa 0x25541c14a3b8732 0xce44b981b0947b 0x29061d383e6947f)) (q (w 0x1bea354c6a907cd 0xf2338c4f10ce2 0x1bf201ec0270866 0x13d44708a37946e) (w 0xacc4da4a4382b6 0x29161ae83eb0c5e 0x1de2523c14d0359 0x13d2524c757038a)))) (q (q (q (w 0x17c4824a4b8a22 0x25464a88556920b 0x1c443974a4d89e6 0x1ba2527c7010bc6) (w 0xc21d86650d92 0x10fc2da85a294a3 0x2956239875e94a7 0x1e724b2c9650de9)) (q (w 0x7040e4814901e6 0x29664b9833894af 0x16bc4104a5b835a 0x297e2d9823494bb) (w 0x18dc12d8a290632 0x1bcc479855694c3 0x1ae42c3833c8de7 0x23ce082870f0e22))) (q (q (w 0x131c531c96d0361 0x25be4b781ac94cb 0x19c0594a67820a 0x94c1224a698102) (w 0x29ae0e7877e84a7 0x155c2888a5d11a1 0x238434387550e12 0x1e7252ec7bb1012)) (q (w 0x144428988210766 0x23cc3aa869c94db 0x1a7608285570e12 0x1dfa370c6e10809) (w 0xd1c09681c10286 0x1bc431685570992 0x1d2c3a6873b0e16 0x12ec41085110c82))))))) (q (q (q (q (q (q (w 0x4fa096c5fb0c22 0xd0c26944bb8066 0x1834537c5f711e7 0x1eec0e78a5c94e3) (w 0x29d62ac881294e7 0x29d2539c3d114e6 0x47c3bf8a7309d6 0x12dc26980f9022e)) (q (w 0x23c234411f903e 0x45e08b877e94e7 0x47e538811f14dd 0x297e12d8a5f1451) (w 0x297a537c9270c6d 0x134c06c8a6f05f2 0xcea17cc60d0bee 0x1d7a52fc62b0afe))) (q (q (w 0x23840e98a57006e 0xd1c4f083c91012 0x23442d9823514be 0x1b143bf81110f76) (w 0x1d3439d86890d6a 0x1f6c28886410e96 0x206440385ab102e 0x208407c86150bf6)) (q (w 0x12dc2698a750c22 0x155c47d86b294af 0x3ec0e788fb8672 0x29c64a4864694bf) (w 0x29de1cc81e507ce 0x23ea53cc93d1015 0x201c40589e103aa 0x16bc41085110792)))) (q (q (q (w 0x20c23448fb91a2 0x29740e9875f14f7 0x29cc17387bb11f6 0x28fa47dc4d301f2) (w 0x202c4f081d511f2 0xb8c01d48f9900e 0x151c0fb814907f2 0x8ac18e831b097a)) (q (w 0x23e449c83c90602 0x1eec46885af0b66 0x23ec275877f0222 0x134c07c80d90022) (w 0x295c2fb82e70a9e 0x1f6c40b82f9103e 0x158201dc811023e 0x278451f44bd840a))) (q (q (w 0x11a40e0820500e6 0x201c3dd81230ac2 0x3640088a7301f2 0xb9c01d881309a6) (w 0xbe440f8a570bee 0x204440b87db023e 0x202c1cc88088077 0xec2108466823f)) (q (w 0xbe638886f48077 0xbfa2a3c0f90991 0x80c2b046f584de 0x23ee0f7856091f3) (w 0xe7c1c089d10c8d 0x37400881771012 0x25343ce814b05ce 0x12dc41085f70fb6))))) (q (q (q (q (w 0x1424280850b0a56 0x4201dc5ab0076 0x5de26980d90896 0x4b42c084c30679) (w 0x36431484f1100e 0x1cec35a86fb05fa 0x112c3a687550022 0x1444320874b0e92)) (q (w 0x17ec21c85ab0fb6 0x183440f85f905ce 0x167c2f986111042 0x130e1ea87ba85fb) (w 0x206425b82fd14e9 0xbf62cf85f31022 0xbf4295c9b114e9 0x167c2f9860d096e))) (q (q (w 0x261428242fd901e 0x12dc0bb82fd089a 0x167c3ed85f30bf2 0x1b5435d403b8076) (w 0x133c01784d285fb 0x11a401684668d77 0x24f41ea811e9273 0xf2c08f494d8f76)) (q (w 0x261649c803a823f 0x18a42be85470259 0x1d2c3a6873b0de2 0x207c2fd85110c82) (w 0x29d430888210c1a 0x203c29584b71032 0x17cc30684b70d76 0x16ac40889850b3e)))) (q (q (q (w 0xe7c1c0403b8076 0xec2238984825b 0x1d7c04587ba8077 0x119c49c84208a57) (w 0x440418a548a8f 0x10442d888d08e97 0x9c201dc8170076 0x1d2a37ac0590dea)) (q (w 0x11a449c85470926 0x206c409803b0fb6 0x104424385468e97 0xec40b874b0b62) (w 0x206c2df88188e97 0x1d7c0e987ba9037 0x11ac00880890126 0x155c26284130896))) (q (q (w 0x1c243788a611362 0x1bec37e87550e9a 0x16bc410851109e2 0x12cc40785f51036) (w 0x1184208848d090e 0x1f6c3a584390b3e 0x204c01d8477102e 0x1bf608281ac891b)) (q (w 0x1044230848f0a8d 0xec24688110916 0x118c2ac448d902e 0x206e40b8a128e97) (w 0x123446885b11425 0x1cca01dc03b102e 0x101430486df0e0e 0x26164b584c6891b)))))) (q (q (q (q (q (w 0x10e42d44a138e1a 0x295e19f863694ab 0x151a36dc6db0809 0x182c3274a5d8872) (w 0x29ce46c85a694c3 0x42c535ca6b0f75 0x271e3ed8011138e 0x29d60e981e714f1)) (q (w 0x104453ec43f0a8d 0x2a062fd864494ff 0x1012541c15b09e9 0x27841f346df8dbe) (w 0x1bd430785f6950b 0x17642ca8285046a 0x169c23489390baa 0x79453c46f5887e))) (q (q (w 0x1f6c37a4a79839e 0x234440b84110076 0x7540f3852a8deb 0x134c085877e8a57) (w 0xec50f4a8789d6 0x2a2e4688a89902e 0xa142ec46f58dea 0x1bb63768404951b)) (q (w 0x3640bb8a730021 0x5de3ed84d30d76 0x2a3e40483d1100d 0x202a34ec15b0d3a) (w 0x1a7449e894d07d2 0x1d5436886fb1496 0x155c38787090e22 0xb8c3af469d8a22)))) (q (q (q (w 0x1c3e0ea81d31016 0x3cc21080270281 0x1dfc3ce846b1406 0x202c0f281e10a56) (w 0x70438787bb127a 0x13042784a038fb6 0x1d5435986fb0672 0x201c40583eb0d96)) (q (w 0x18dc1a3833f07e2 0x10e42258a030d3a 0x18342ec85470566 0x206440788d105ce) (w 0x1c02260c5110076 0x254c27a469d8e22 0x26cc0a884390702 0x96c3ce82351012))) (q (q (w 0x14fc1c8831b070e 0x1f6c53086510a16 0xe1e173860d102e 0xec1c384c11041) (w 0x1a1c0d643879026 0x1eec3aa8105029e 0xdd41f581ef0d96 0xacc1f881c11016)) (q (w 0x14dc2ec85610f3a 0xcfc40383470ab2 0x28a412d86370632 0x205c0bb880f070e) (w 0x1bd430685f70076 0x37452b8a6e82ef 0xe1e2d385090716 0xe1a1c5c4c31011))))) (q (q (q (q (w 0x5dc40887db088e 0x1bd430685f70076 0xe1e54685a682ef 0xce21f8c8dd0df5) (w 0x5dc54544c1820a 0x53c0a8838a82ef 0x130e2258a728717 0x202c4f0835d022d)) (q (w 0x1a1e47583e6822f 0x41440346b38c5e 0x1bee38785d88deb 0x1912380c5890c51) (w 0x206c0bb475593a2 0xc1e10d83068fb7 0x188230fc5770c3d 0x86c18246218aee))) (q (q (w 0x9c610c8270860b 0xc2210bc217048d 0x15dc30e42478436 0xc0e10d83028613) (w 0x248a180c21b0601 0x15dc311461d8aee 0x166e2b9859a8c47 0x16722dec5750b79)) (q (w 0x86c493459d8ae6 0xaee1ef82ba9037 0x273246ec08f1411 0x8441314923896e) (w 0x16462b5859084c7 0x10ea304c56f0c11 0x844132443b87fa 0x181e2b7860684cb)))) (q (q (q (w 0x16b217ac21305e9 0xffc24145ad8ada 0x83e10782408907 0x1592120c3fb082d) (w 0x42c4d64417842a 0xbce10982f28acb 0xa493c3fd14a1 0x199400146638cc6)) (q (w 0x197632e80028ccb 0x88a001c65f0005 0x1a54111465f8d26 0x1a5634b82228d27) (w 0x88a34bc6990445 0x1b6420242238d36 0x101636e84048d33 0x1a022e2c7250b89))) (q (q (w 0x1cfc33d46818e9a 0x19f6388867c8cf7 0x19fa341c7110d05 0x1b54342467f8daa) (w 0x1a6e3a287148d0b 0x1c5a34fc7450d3d 0x1d1c34946d58e8e 0x1a663a386988d27)) (q (w 0x1a5232ec7370cb9 0x1cdc36d46958e6e 0xe39380028db3 0x101234bc7270d2d) (w 0x1c1c37144058e4e 0x1b7638386f88db7 0x1b7a331c7070cc5 0x1b2435246df8e0e)))))))) (q (q (q (q (q (q (q (w 0x199636486648d4b 0x42114c2290021 0x834008421d843a 0x86610c8010841b) (w 0x4210dc21b0021 0x1ee40084227844e 0x1b8e3fa80108d93 0x4237cc7fd0021)) (q (w 0x1e6c00847078ff2 0x1c5640080108e23 0x8d2008c75d0021 0x3411a40098012) (w 0x3e0078234801b 0x8d62b48401082d 0x29fa20bc5771245 0x1c5e3ed840d102e))) (q (q (w 0x1c9623480591355 0x124c21f85a71272 0x1c5c01d87db02ee 0x1c9e35f83808e2f) (w 0x206a096c1510259 0x2410d43418682 0xe5c1f34737801a 0x125c07085f48e7f)) (q (w 0x1d1e23185d88e8b 0x16362c6858f11fd 0x6ba3a6c3d90f75 0x198c358475d946e) (w 0x1e6e1cc83808d63 0x1ee61cb814d0701 0x1a2221ec43d0a8d 0x53c37e47278e4e)))) (q (q (q (w 0x17d425985f88fb7 0x1fe61d286668feb 0x13d23fec43908d1 0x14640a8864712ae) (w 0xd741f34801873e 0x137c52249238732 0xfa24d9c80b0efe 0x251c0d749cd94e2)) (q (w 0x23ac3174a038c8e 0xacc2c488eb87d6 0x26aa504c5d90baa 0x2946006800f0012) (w 0xb9c52bc4770bed 0x29ce0a78a3494df 0x8140ff877f0f3a 0x137c4c24a8b8382))) (q (q (w 0xf2c37a49858d16 0x16ac32046f5927a 0x2a464ab84f2951b 0x3f4279898f098d) (w 0x1902549c47d09be 0x287c2d581ad128e 0x2a4c40784d301f2 0x8143dd877f029e)) (q (w 0x20742fe84b103e6 0x1e742b081c10e2e 0x204429a88210a6e 0x207c468850b0a46) (w 0x13ca4a3c8170822 0x45c1f34a938716 0x2a4c23e880f09a6 0x1d4c3a486d3129e))))) (q (q (q (q (w 0x251c40589a70c8a 0x1c5c40e85fd0962 0x14dc3ce85610382 0x148c40885351042) (w 0x205c208881f0a16 0x29041f884f2822f 0x7041f9880b0716 0x251e23e83470ac2)) (q (w 0x202c3dd88d71481 0x7041c583f3036a 0x203c269856101f2 0x207431b8347128e) (w 0x2044258850b0e2e 0x1e7429a88210a46 0x205c20884b70a6e 0xdbc5284117822e))) (q (q (w 0x13ca4a3c81706d2 0x2a443224a93946e 0x13ca548c39f02a2 0x2a56322812d0bc2) (w 0x176254bc8d507cd 0x45c2ac4a998b66 0x2a6e1778a5a822f 0x14641d3894b0c89)) (q (w 0xecc329494b8bfa 0x16f614485bc953b 0x261254fc5a30b52 0x1eec23e8a8b01fa) (w 0x2616102877f03e6 0x2a2e2d686df0e41 0x160c2f14aa18502 0x26aa552c4c51547)))) (q (q (q (w 0x35c4d54aa780b6 0x26aa554c4d30d76 0x13fe27f89051272 0x2aae19c85e10c59) (w 0x2a42556c453124d 0x52c2824a918a32 0x2ac60a58506955f 0x134a54fc447153d)) (q (w 0x54454a4ab388ee 0x14642794a958a32 0xca430f4ab5829e 0x2ae61bc86fe956f) (w 0x195255dca4f09e1 0x168a327c64f156e 0x205c5284ab788be 0x2af60f0898094a3))) (q (q (w 0x1952241c6ed0905 0x134a376c50b14da 0x15042084a6d8222 0xa2c32a45418a7e) (w 0x2b060f2877e957f 0x126a561c1e507cd 0x2b1626a84cf01b6 0x190432282810b59)) (q (w 0x1c7e38f85ac958f 0x2b260a7875d09e9 0x1752565c47709e5 0xe941114acd8862) (w 0x2b4617185da959f 0x5da569c70f1299 0x2b5640b84110916 0x110e2d884430b45)))))) (q (q (q (q (q (w 0x29aa56bc3b50019 0x271e4e3811d022a 0x2782535c5af1599 0x2b44387874d8e9a) (w 0x18a431685890bb6 0x2b6e49d855695b3 0x2b761f389450aad 0x2b1e36f8721158d)) (q (w 0x133a509ca130aad 0x26aa56fc5af159a 0x38a570c1150216 0x37c24c4ae381d6) (w 0x2a342ea4ae58a0e 0x2b9e07c8ab2951b 0x178a574c4770bcd 0x33c07b4aeb846a))) (q (q (w 0x13ca576c1470292 0x16bc5044aef95ce 0x14c4296841095e3 0x16a423185bc8a63) (w 0x1a8413145bd8b46 0x24ec32346a18d2a 0x134c08c89aa9277 0x16c42d14af38d76)) (q (w 0x2bde2c9841095eb 0x164c5134af9944e 0x2b942804afb8812 0x2bf61cc83e695cb) (w 0xfa257fc1690a09 0xef432a4b018732 0x294412b85da9607 0x6b2582c5d50b66)))) (q (q (q (w 0xd7c31b4aef95de 0x2c261948620960f 0x2c2e2db83c10ca9 0x18e2586c3630c71) (w 0x16bc2ca85d704ae 0x2b06560880a961f 0x1562588c28505c9 0x103408b4b138a16)) (q (w 0x159c2d14b158812 0x2c6622f8558962f 0x166e2cd822b0c41 0x2c6e1df83c114a1) (w 0x1eea58ec3991301 0x2c2c3ce4b1f82b6 0x197a590c50b0a26 0x1bec2ab4b23872a))) (q (q (w 0x2c1e3078b068df7 0x2ac2592c0fb0359 0x1d245464b278a16 0xdac5604a8d8a22) (w 0x2c2560ca51128e 0x183c5824b2980d6 0x1942595c6330c72 0x1d142f94b2d8b76)) (q (w 0x2cbe21f84668e8b 0x2342598c4391205 0x2cce21f856715ea 0x119a54ac39f1529) (w 0x2cc42784b358872 0x2cde4b8894f098a 0x2a7c2de840d15c9 0x1b942018240953f))))) (q (q (q (q (w 0x1340628665124e 0x131427884f3003e 0x112c233401f898e 0x237408c89ac809b) (w 0x1cc20889190f76 0x205c23384690832 0x11dc57987ba818b 0x112c52584f102b6)) (q (w 0x1a444a780c50872 0x100e2ab87130e12 0x164332c28904e1 0x202c2d485a30792) (w 0x1b96234852b0ace 0x9bc4d6c5651355 0x104449285a90efe 0x24e420c80730ace))) (q (q (w 0x9be40b846708d2 0x8e411f83a5139d 0x297c19d83e705d6 0x3e4570877f1456) (w 0x13c423b84d31032 0x55413784390896 0x1eec4058aef02b2 0xf441ea83c9100e)) (q (w 0x1b4c34882fd129e 0x100c38987091012 0x1f6440688150aae 0x26b42084403903a) (w 0x2b8426a8419083e 0x29e4372877f0896 0x26b640b8b330806 0xe1247fc24b11fd)))) (q (q (q (w 0x1b9c2f0843b009e 0x13cc227897d158e 0x237252fc15b1486 0x3e452f87bb0232) (w 0x2c7a52fc80d102a 0x11dc24484f311ba 0x25ec2138a5f09a6 0x31434486bf131a)) (q (w 0x1064208849f08d2 0x18da062c81708ce 0x251c52888dd8c36 0x1a4c355494785b2) (w 0xe9411c82c98592 0x25ec33486470676 0x26c4d486890d16 0x1dfc1a780fb04de))) (q (q (w 0x201c3dd80991016 0xf541e485650616 0x20244d58a5107a2 0x31402c85ab0512) (w 0x16fc2d485a30b2a 0x20642b388d10822 0x24e4372841900e6 0x205440b846708d2)) (q (w 0x2ccc4d6881d0fb2 0x198c56789c0818b 0x6c11c82eb0bc2 0xcec19c84f102b2) (w 0x5f44a78aef124a 0x16842ec426f91a6 0xfac1c882b3071e 0x36413786cb07ce))))))) (q (q (q (q (q (q (w 0x48c3bf8a2b017a 0x1aec55480f915c2 0x1f64406881509a6 0xf44403844b0872) (w 0xf2440583d50f76 0x107c47784d484df 0x290c13788088d27 0x3e408c87bb138e)) (q (w 0x1a4c4d5848909a6 0x20644688afb0822 0x2ccc06284390896 0x316410881d102e) (w 0x289c30d8b0511a1 0x205c06286330c72 0x9be30b8a28818b 0x168c2da85af0822))) (q (q (w 0x1aae23384190ace 0x9c2137c40904dd 0x104414286170712 0x16bc2ec85930b4a) (w 0x112c2b388d1125e 0x31440b8b330d56 0x1aae041846c818b 0x1b9604480831355)) (q (w 0x10ea062c0c51025 0x2b02373c97d0dce 0x18dc12d89471532 0x2aec29585fb1016) (w 0x1314209858308d6 0x1c2c37f896b0aae 0x23be23e84f1131a 0xfac1d282c30ccd)))) (q (q (q (w 0xd1c1b8880b07ce 0x180c375863708ea 0x2b1c37086990bf6 0x180e3ec880d102a) (w 0x16cc40ac2db0bb1 0x18dc12d836b14a2 0x115c3af86410bf6 0x1dfc2aa860308de)) (q (w 0x1d2447784d909ba 0x1c0c4a7849f0da6 0x10e421f84f10822 0x205c4108afb0a8e) (w 0x16fc468881d08fa 0xe222aac80f1032 0x112c52882710c32 0x16942d185d9050a))) (q (q (w 0x159c2aa85af161e 0x31640980c511a2 0x24021c4c44908cd 0x14222aac4b70966) (w 0x26ac1388491071a 0x180e349846900b2 0x111c2d185a90512 0x289a40cc811101e)) (q (w 0x10c457286330c92 0x168c2a384670812 0x12fc40b8567088e 0x31440885671032) (w 0x20660d887ba818b 0x2732477c447153d 0x9c0a249a7934e 0x141a4d6c421005e))))) (q (q (q (q (w 0x6f440c49cd8a62 0x7a40cc07301f2 0x1c04546401f88fa 0x102420c8ac48e03) (w 0x2a3646c85a894bf 0x271c2014a9f8896 0x26ac24484d3150e 0x16bc2088821153e)) (q (w 0x205c3498a1f0b62 0x204452f8567103e 0x1c0639c87008807 0x1c044b889b71549) (w 0x2baa4e3c47d0bfa 0x1c042e289b70daa 0x11f42e385fd138e 0x24f41ec89e08b8b))) (q (q (w 0x162437d862f0f76 0x2cdc49787090e72 0x11f42e288210b5e 0x2344201880f1362) (w 0x31440f88131022 0x111c3014403903a 0x159c2d185a90b66 0x17164688403088e)) (q (w 0x155c53a8ad90ebd 0x1d443a7894311d2 0x16bc41085fd0c82 0x26c42b385a30b56) (w 0x100c22388d10b8a 0x2074062881f1026 0x1354570877e818b 0x10fc57a440389d6)))) (q (q (q (w 0x141c06f84fe8b8b 0x38a27fc4471202 0x17f4322460381de 0x1bee39e85568dab) (w 0x199a2a2c4090a89 0x6c2160c2c1058a 0xef432942c5820a 0xbce18682f28e03)) (q (w 0x47a39ec41902ed 0x1ccc303411f87a2 0x24540d847518dbe 0x12a43a849158992) (w 0x112c2344317862e 0x278637289ab138f 0x2a1e249811b09a5 0x1902552c60d0be5))) (q (q (w 0x133a18bc647062e 0x106c4f0473d8e7a 0x5024f0c6e508d6 0x5d42844aa9820e) (w 0x1a4c3924abb892a 0x1cf4249803b0b4e 0x29f62038a7c8e4b 0x26ac2c9844b0e49)) (q (w 0x1cf424986931656 0xf92560c81f1357 0xd1c36983eb15a6 0x13c431b880b0e06) (w 0x183421c82b3128e 0x151c23b85d91022 0x5dc01d8ad50822 0x29f459585930b2a)))))) (q (q (q (q (q (w 0x207c5608821102e 0xee46880c51026 0x10444f784b102ed 0x26ac305881714fa) (w 0xec30586330b26 0xee46880c5103e 0x205c208848702ed 0x119a1f2c725087e)) (q (w 0x1064349846b154e 0xf9639e849307ca 0xc02392c6251511 0xe64322473d8636) (w 0x25341ec8a84928f 0x24524a6c80b0f76 0x2a3a48ac93d0dea 0x6c4408815b020a))) (q (q (w 0x119c0398447035e 0x47c1f449ab88d6 0x176c08282b3100e 0x26ac20984310992) (w 0x208448a880b129a 0x25c438986910da6 0x26c440785570e12 0x47e1f287250c4a)) (q (w 0x56c27a8a370365 0xf2437a8809129b 0x111c40587bb1022 0x1cc295808b0872) (w 0x29d43af846b08ce 0x1eec0768aa88deb 0x16cc38782e114a2 0x1bd42188acd0bb6)))) (q (q (q (w 0x1dfc01c81c113c2 0x47c53a875f14f2 0x204c1f2880f0e4a 0x31601d88d1018a) (w 0x205c076c5af143d 0x206426a411f8c4a 0x100c2ab87130d22 0x1064235846700b6)) (q (w 0x26ac3a643e5823e 0x25c448a880b15e2 0x155c38986910e12 0xf9440786251362) (w 0x17621f2c11f14d6 0x202c17184038b5e 0x1d7c535846b0a56 0x31408f83e514ea))) (q (q (w 0xee40988d10076 0x7a062c45f1449 0x155c3848971129e 0x47e2278926803f) (w 0x20441f2c50b09fd 0x2084409803b0a22 0xf961f2803a8a57 0x24e237ac4470a0d)) (q (w 0x125457f470f8872 0x169422582708e4b 0x2c84376874d8b46 0x159c46886ed8b5e) (w 0x2044409803b0a56 0x20661b986388ebf 0x24ba3afc3e50ebd 0x17ac58d81770b2e))))) (q (q (q (q (w 0x1bb42d789ef0caa 0x2344289879d0a16 0xec295875f1022 0x11aa01dc3e51026) (w 0x11f426341778836 0x14ae0b081be87cb 0x1582376c47d0989 0x204e01d875f83fa)) (q (w 0x133a48ac5fd0d51 0xea4d5c4190926 0xed40ce49b18ab2 0x29d62b0803a93c3) (w 0x29e6278898f0995 0x112c2d082ff071d 0x11f440e88d10baa 0x3f4521880914f2))) (q (q (w 0x1064218841b101e 0x11a423584390826 0x106e3bf803b022e 0x1c014849b09a1) (w 0x132a268c4191332 0x26344b584f11662 0x11f40d886890d16 0x177c268880f01fa)) (q (w 0x1eec408803b162a 0x1a4c4cc4a8580e6 0xe8417a4a898832 0x28ac3578a3f07ce) (w 0x5641e88003100e 0x13c427a880908fe 0x266421c80131486 0x26343ec880d08ce)))) (q (q (q (w 0x6c446986cb0d12 0xe3dd877f01fa 0x234426f8b2b103d 0xc20984311336) (w 0x2074544880f01fa 0x1dfc20d8073150a 0x7ac0fc880b0f76 0x7040ff818b032a)) (q (w 0x14a408b881114ea 0xec4d8850b0a76 0x2c5a001c8131042 0x152c22f874b0bbe) (w 0xec58a85590006 0x119c27c84ce8027 0xec29281170832 0x177c2b388ee832b))) (q (q (w 0x4c01d8559032a 0x1abe4d3880a8837 0x1d2e2ef881715f5 0x7bc36988e91365) (w 0x238c3a9874f03e6 0x16ac2d480ad0c82 0x10c456685670bb6 0x111c49c846708d2)) (q (w 0x207c2fe81c10bbe 0x106c0ca880f0e96 0x15642858525022e 0x208401d80130ac2) (w 0x2c542a585588027 0x207438b84070006 0x65408bc03b0026 0x2caa0cac03b0ab2))))))))) (q (q (q (q (q (q (q (q (w 0x3f44cd41ef8b26 0x7cc3bf87bb09be 0x1abc40781c1040a 0x1cc2ed85ab0566) (w 0x11a42098431159a 0x111c0e0882108ce 0x65446881ef103e 0x207408b87170006)) (q (w 0x156428585610026 0x106426740038076 0x18ca08bc48f0027 0x256c2c985d50c92) (w 0xc01d88170ab2 0x1344407419591a2 0xa14172898503e6 0x159c23585a5015a))) (q (q (w 0x16bc2cb84310bb2 0x158440e8811125e 0xc58a855912b6 0x207c468803b102e) (w 0x1d743dd4195832a 0x7041c581b709ea 0x119c235843900e6 0x1584408892f0862)) (q (w 0x156429e879d0a16 0xec0ca871711a2 0x149c27f41958006 0xe01d8003032a) (w 0x194a01dc0fb147d 0x54427941958c26 0x7ce20f84d483df 0x2c72102c4471055)))) (q (q (q (w 0x9b42d3438b8a22 0x116425583128837 0x6240c3824f04fa 0x12ae0b087de8627) (w 0x20e2268c5f7106d 0x4443c044ff86ba 0x153c41c897709d6 0x19261cf86468a4b)) (q (w 0x2c02255c1630955 0x17f426846af94e2 0x24423444d18bf6 0x13ac1ae8adc8e2f) (w 0xd641d083e68e97 0xf9c18a86448f3b 0x277c58043158742 0x56433147bb8732))) (q (q (w 0x14dc20847d982aa 0x14ee2ac85378a76 0xd5e1c9835707cd 0x88a404c53f1419) (w 0x2392405c2b5056e 0x343ef4811887e 0x1762409c831001e 0x244094817855a)) (q (w 0x207e048846c9027 0x2092410c55f1059 0x238e41c87811246 0x23be2d382a90bb1) (w 0x248e3238a2307d1 0x261628380df0a01 0x11aa48ac3991229 0x263c262499b812e))))) (q (q (q (q (w 0x20c4409498f89ee 0x269e48287de9027 0x26c61dc83b51025 0x26ce0d180d1034d) (w 0x277e145828f0ca9 0x269a10bc255042d 0xdb440949a781ae 0x53c0d74a0d86ce)) (q (w 0x28ae0ef87989447 0x1412485c41f1215 0x166c5144a758a5e 0xb2c2ec459b944e) (w 0x25864b083ea944f 0xc02542c0d90435 0x17e42f98a89863e 0x2a9e24785f8951f))) (q (q (w 0x123c2f9831f0bf1 0x2aa418085f89553 0xd3c4b04aa9891e 0xe5c0ee83e892c3) (w 0x276e0b989da9583 0x168a4c3c9870701 0x1df2332c5a90cca 0x502563c7870232)) (q (w 0x111c2d44acf8866 0x1cb639685e695a7 0x169a56ac2ef0bcd 0x22da56cc4390b56) (w 0xbbc19b4add935e 0x10042b489ce95c3 0x2b962ea88ae8ad3 0x2c02326c64d1611)))) (q (q (q (w 0x12c424c4aeb8572 0x2bc611e889e95df 0x2bce2088177127d 0x29d6208848b14e9) (w 0x175257ac4310841 0xec43284aff8b26 0xc642b987370b6e 0x18dc12d86331036)) (q (w 0x182c2fa85f301c2 0x169423085a8960b 0x2bc6578882c88c3 0x1d92587c105098d) (w 0x2c5642d87c103a6 0x169258bc0fb1351 0x41451f4b1b8b66 0x3400486f8947f))) (q (q (w 0x243f14b1d9166 0x2c7e0078849001a 0x13ee27d84b10935 0x1f34004800d0d91) (w 0x18b2590c7cd001e 0x12c424b46fb8df6 0x187e502861e9657 0x289a01ac0350281)) (q (w 0x16dc2d24a058b76 0x187c18445b784ce 0x211428987a08613 0x2cc62d785d68c3f) (w 0x1772599c4890821 0x182c3284b378c62 0x1bce37983e49673 0x295a59dc0370171)))))) (q (q (q (q (q (w 0x10242a54a578bf6 0x142c2ae4b3d880e 0x134c35d81228abb 0xb3c1658b20967f) (w 0x2d0e1338b1a9683 0x15825a2c16d0a0d 0x2243644b478382 0xb845904b498106)) (q (w 0x17b42b34b4b85b6 0x2d3e01c8140969b 0x81c2b04b518402 0x18641d68650840f) (w 0x2d5616785da96a7 0x19425abc3c90f81 0x25ec3784b598b5e 0x2d7628887c696b7))) (q (q (w 0x29e25afc50b0ca9 0xa4c2ec4a7988fa 0x136c26f878a96c3 0x1e5426e88a496c7) (w 0x13ac3c34b6396c6 0x3841834b6590fa 0x22222f7c31f0bde 0x190a5b1cb6316ca)) (q (w 0xed45904b659282 0x11940384b678772 0x69c32a805308cb 0xd0c5444b698342) (w 0x121c26985f301b2 0x16542ed43438fea 0x2c960e18b249513 0x1f22374c6a50dd1)))) (q (q (q (w 0x247648e875b03ce 0x169a5b5c5b50ca9 0x170c4194b6d84be 0x2dc61e6880716df) (w 0x2dce16b82dd1025 0x5225bac5290abd 0x2de61b58b7781e2 0x2dee083810d0fbd)) (q (w 0x5225bec1f10abd 0x193221ac59d086a 0x37c27d464d896e 0x2dfe1e58b7089f7) (w 0x2832372c08d0dc9 0x247458a436186c2 0x28360458b48923b 0x1cda58ac10f16f5))) (q (q (w 0x102c57d4737801e 0x29ce0e18a728817 0x120a10ac2150ad1 0x103c137448387fe) (w 0x15a62b7875084df 0x10f2373c3fd0dcd 0x15ac2c6443d880e 0x1d2e0f2874a8b1b)) (q (w 0x1fe32e867300fd 0x197645381c90f69 0x17d2339c849163d 0x23923a8c7f50c46) (w 0xe9c4e04afb888e 0x85e0188216963f 0x5da5a4c1db0f45 0x2443644b7b8126))))) (q (q (q (q (w 0x2544e44b81812a 0x2e161cf86d49707 0x24006800f0e29 0x111c49c4b87916e) (w 0x2e2e2dd85d89713 0x48a5c6c4b309a5 0xc245964b8f81ae 0x17f445d43098b76)) (q (w 0x2c7245bc8b71166 0x3c38a89590bfa 0x1c5645b8009001a 0x24006800f0439) (w 0x12cc31048b78ae2 0x1ecc28c88988c43 0x1a5e34b86c69177 0x11a2363c5fd1071))) (q (q (w 0x123c35d4b2d8556 0x2a0654086369723 0x18da5c9c0570d91 0xa45c94b958c2e) (w 0x25064a086d49727 0x295e2798a570c89 0x1f3a5cbc2df0bb5 0x111c2a34b998b7e)) (q (w 0x2e7617783389737 0x17925cfc2d90bb5 0x7ac2b04b6596ca 0x12fc08e8ac69743) (w 0x11dc3968384958f 0x1cb628385010296 0x2e8e00780090431 0x10425d2c2df1511)))) (q (q (q (w 0x10424cac617132a 0x265432885b9172a 0x189456e85db0b26 0x19442e98634932b) (w 0x2e9e0a687a6972b 0x27a25cacb951329 0x3c00680090432 0x15dc30c8ba9916e)) (q (w 0x265416c8ba5172a 0x29461e68a50932b 0xeec3128add1751 0x17521dbc995076e) (w 0x1a2a56ec5730aea 0x192c2ee4b9586f2 0xb7c4ca85950c6a 0x56c5d342df876e))) (q (q (w 0x17763188650876f 0x22aa4cac5c30dc5 0x26540048ba78b86 0x2eae16f836f06d2) (w 0xdbc5d58ba70019 0x175a5d3c2df06d2 0x2e9c007857307ee 0xb7c1b4836f0b5e)) (q (w 0x2e9c00785770ca2 0xb7c1b783690b5e 0xb7c1b7836914a2 0xfde51286ba86df) (w 0x289608280fb0f0d 0xb6416f8b370ca1 0xb7e2d7836f0776 0x3400780090fe1))))))) (q (q (q (q (q (q (w 0x5440ad879886df 0x29460a787a08777 0x28943c080fd1051 0x8f407d878e966f) (w 0x72c0e7876c847b 0xdbe44e836e974f 0x3400780090dc5 0x3c58e489d9156)) (q (w 0x2eae29e8558963b 0x2c925d6c1050675 0x235437e4baf829a 0xd3c0e683e69763) (w 0x42c08a82189767 0x6740368542976b 0x1e44d445438342 0x11f456a4bb78572))) (q (q (w 0x15dc2b9863295ab 0x29c653889209773 0x2eee3c781cd0f9d 0x1c325dec0d909a5) (w 0x2cdc54d4bbf8cf6 0x2c0442b4bc19052 0x158415981c103fe 0x2f0e23384310bb6)) (q (w 0x1b2c3e288d31231 0x14a45e181eb10f6 0x15840e0846900e6 0x2c041fa88569787) (w 0xe7c32387530da6 0x2b342d58bc30f4a 0x7042ac850b0566 0x104421885db0ac2)))) (q (q (q (w 0x16b25e1c88108ce 0xe843fc4bc58e42 0x2f1e21c8a828ff3 0x27925e4c0670339) (w 0x112453d4bcb80e6 0x197c34f820e94f7 0x1c943d2401d803a 0x142c288851f10f6)) (q (w 0x1a7e2238984841f 0x141c0b68939127d 0x2f3e0ab8658979b 0x25d221ac4350bb5) (w 0x2f4642b892b0c6e 0x221c444855d0da9 0x2f4443e81f90c6e 0x1b2c5d987870e92))) (q (q (w 0x221c177837f0d7a 0x157641488570732 0x1c7a5e9c2af13c9 0x168423446958d2a) (w 0xaa415788850bb2 0x18da38fc8830b7e 0x7044914bd586d6 0x22142ac85610a16)) (q (w 0x248e44183990b7e 0x292a5ebc1f90abd 0x10e4223887b02b6 0x142c1078bcc97b3) (w 0x11aa107c51110f6 0x205e40b8a1f159a 0x191c28f820f0f49 0x25ec5ec85a70b56))))) (q (q (q (q (w 0xf9c36586cd129e 0x2f0a107c39903aa 0x190a5e1c5470812 0x11dc0ad84f712ae) (w 0x17d42fc887b0bf6 0x2f0c21c859f088e 0x21f453e88170b56 0x1f141cc8881041e)) (q (w 0x255e2df8882902f 0x25d440b8bcd910a 0xfc4541481790ae 0x142c0e0887b07ce) (w 0x15642b08439088e 0x83c43e8a7d1786 0x220c2df88850732 0xfc621f85a6841f))) (q (q (w 0x183457b4a7d8b62 0xd1c53e86370c72 0x22042df8885041e 0x16cc513420f9106) (w 0x205c10787c4944f 0x1d24491420f90ae 0x1a745ec887d0d96 0x56c1c086c30d7a)) (q (w 0x159c2d4844710f6 0x215c44382ef0732 0x83c3e288179052 0x2bde58989c0841f) (w 0x83e420871f041d 0x75438fc56110f9 0x1fd424b4bc38382 0xf6c1074bd98bf2)))) (q (q (q (w 0x25ec4c68a56841f 0x109c257856894af 0x191c0c3864508ae 0x47a5edc51f0aae) (w 0x292c08081030092 0x19b434e88e11232 0x47e0ad83810d86 0x2f7630783690c6d)) (q (w 0x2402107c3cd041d 0x16a42f88a0b0316 0xc645e8825f088e 0xe6408f887b063e) (w 0x1fa441482e710ae 0x2f7e0b48a0a8317 0x62c5f0c30101c2 0x215c1cc811f10f6))) (q (q (w 0x1fa4420882905ce 0x21f20c5c1f910fa 0xd441a48bdb1246 0x250c365874907ce) (w 0xe0436186bd0d06 0x21ac0c587a5029a 0x215c1cc82e71052 0x2eca0c5c5df1082)) (q (w 0x1e1c59b834f13f6 0x2f0c42b49239052 0x24fc5c1814297c7 0x16a42f88a0b02da) (w 0xc7c18c8bd104be 0xe6449182fb063a 0x2f8422382e710ae 0x248c0c5820f1082)))))) (q (q (q (q (q (w 0x215c1cc811f10f6 0x20a410782e717c6 0x16a208fc7e91082 0x47c3e2431d97a6) (w 0xc541a88bda823f 0x250c365874907ce 0xe0436186bd0d06 0x47c3d2814d0a3e)) (q (w 0x215c1cc882910d6 0xb9c3e28be30bbe 0x273a08fc841041e 0x4041a68349057e) (w 0x1b2c0d683e707d2 0x1af403b80750cda 0xe641c08a3b0d86 0x62c08f871e927f))) (q (q (w 0xe643e2892317c6 0x210410782e710ae 0x21f41018142823f 0x71c49f876917a2) (w 0x97c2ae87a5029a 0x34c18f8319102e 0x47c123830301b2 0x1fa443f886b1246)) (q (w 0xe6410782e71052 0x47e3e2884110ae 0xac20c5c1030cb1 0x1cc11b820f84be) (w 0x1af40d8833506fe 0x8de36588d302fa 0x47a18cc2b307d1 0x109c36b411f87b6)))) (q (q (q (w 0x10425780bf0032 0x6b42ab864508b2 0x1d240c48187035e 0x1af4341866d1286) (w 0x53428f83810d86 0xf3408f455d873e 0x1c7e1678bcc823f 0x205e1df83c10fd5)) (q (w 0x2f32491c5951109 0xb3c4e2493f9716 0x176a4e2c88b102e 0x2b2c2fb45978b2e) (w 0xfac0ad86cb129e 0x142c299834710f6 0x184c0788653065a 0x205c15982cb0fd6))) (q (q (w 0xa340ce42cb8e3e 0xb344e28768851b 0x271643e888b102e 0x17ec30586c51111) (w 0x21ec29989c50ca6 0x1b3c46988e911c2 0x222c43e83eb0d96 0x2f324e2c2b3069e)) (q (w 0x47c44588410596 0x2212165c7c510ae 0x95444185bf1662 0xe0c039820e84ab) (w 0x83e35e88d3035e 0x21ea4e7c4031799 0x1bd60a5815b0dea 0x23f44ba4a3b841e))))) (q (q (q (q (w 0x165c2084acb868e 0x2f342cbc8810b72 0x184430985b98fd6 0x2e2598c6530caa) (w 0x1da63b481f50072 0x15825c1c53d17ad 0xb2c4e74bd183f2 0x1faa165c11f1116)) (q (w 0x2bca0cac817032a 0x14144ae84490916 0x652579c8810a0e 0x14f40cac9df0e3e) (w 0x20a43e2888b138a 0x24fe49f8b308e3f 0x21ec039872515e5 0x83c47081b10296))) (q (q (w 0x2ecc12a86cb11a6 0x210449f8391102e 0x1e1c08f888b1052 0x1f1459b871f166e) (w 0x83e420811f0f0e 0x155c23b893316c5 0x234c4c6870909e6 0x21f40ad88e10d12)) (q (w 0x142c299853d10f6 0x21041658b37041e 0x47c44587c510ae 0xb2e28981ee841f) (w 0x255e4ab89ef1109 0x25f4073851d030d 0xba402386590cea 0xe041c181010206)))) (q (q (q (w 0x1af43408a47035e 0x138436586cd11a6 0x25d435483e709ce 0x255c2fd860b1112) (w 0x20a43f4887f10d6 0x4ac0a68857072e 0x39c2ac887c81cf 0x210408f888b0f4a)) (q (w 0x98a073c7c5041e 0x11c13c86630d46 0xe0c0c481010206 0x1af43408a47035e) (w 0xfa436586cd11a6 0xe5c14c87e910d6 0x215c41482b3029a 0x39c4e7850b0f8a))) (q (q (w 0x83c3d2811f1116 0x234c59240e79082 0x1b2c5d9451d829a 0x1e943c383970a3a) (w 0x83c07388570f8a 0x222a073c8291082 0x72107c3910ca6 0x247c5ce857f049a)) (q (w 0x21fc44489750c56 0x20a444382ef0fd2 0x7642b8393072a 0x6ba126c5851105) (w 0x8540ab8385008e 0xcf41a681010206 0x17ec2f2824d15c2 0x5f435e89b7041e)))))))) (q (q (q (q (q (q (q (w 0x221c17786cb11a6 0x215c1c983951052 0xb3c16689f2841f 0x186458587eb10fa) (w 0x83c1f589750ca6 0x215c1c882b31116 0x8563e28bd1041f 0x1b2c35e86f50701)) (q (w 0x215c10a82b307d2 0x20a444382ef0f8a 0x192c2ca85d6842b 0x1744491424d902e) (w 0xfa41a389750c6a 0x95451d86cb07ce 0x95642b8653102e 0x56c23b850510f5))) (q (q (w 0x26dc1c085e70296 0x165c3f542cd8d7a 0x221412686551716 0x25d430c86170ba2) (w 0xb3436583e707d2 0x47c44582550bf6 0x20a444382ef10ae 0x8d4394424d9082)) (q (w 0xb04315871b0e72 0x22244ba83eb0b9e 0x16fc42b87e910fe 0x22142df823484ab) (w 0x92432f85970d36 0x7430c86170fd6 0x5f44db88e90bca 0x1fa443f86cb0d9e)))) (q (q (q (w 0x20a444382ef0532 0x17ec42b8393072a 0x9542d78884803b 0xe4c414888705de) (w 0x194c2fd865510ae 0x185c2dc42558722 0x2c2c00e82550c32 0x9341c886530caa)) (q (w 0x7608f888b1082 0x9561b985950c71 0x47c42082150039 0x169200ec0e70f8a) (w 0x158c32a83c3050e 0x9542dd87ea859b 0xb0438d82348787 0xb341e188850b7e))) (q (q (w 0x18dc2fd86190bca 0xfa41a389750692 0x222c3f4887f07ce 0x1b2c3608379023e) (w 0x221c17783810d7a 0x1e941cb814d1052 0x74166c84110ae 0x85200ec0e70f8a)) (q (w 0xe040a687a5032a 0xacc1f486cb0d7a 0x6563e288571116 0x24fc39283bf0601) (w 0x1af41c0815b10f6 0x21044ba83e70d96 0xb9c42b811f1116 0xefc1e18bcc842b))))) (q (q (q (q (w 0x8543058a610ca6 0x85608f888b049a 0x1af43658acb07cd 0x1e94166814d0702) (w 0x222c4208195042a 0xb9c3e28857023e 0x7d42324195803a 0xc7c0d081a50cae)) (q (w 0x2c06e80d3045e 0x119210ac2470606 0x6840d281f5052a 0x2a3c00580dd01a6) (w 0x194c32a85ed0bde 0xe441cb87a5042a 0x222c420801d032a 0x221a00ec857023e))) (q (q (w 0x210417382ef01ce 0x27ec1f140d39052 0xd3c3e28b370566 0x2eca073c8290f0e) (w 0x20a459b834f046e 0x39e3e280e70f0e 0x6560a68727175d 0x28bc28285fb15d1)) (q (w 0x52c0ad872b10f6 0x83c5ce8bc10d6a 0x2cdc445871f110e 0x20a43c3834f0f8a) (w 0x39c1cb87a50722 0x24fc44541a590ae 0x69442b80e70722 0x210408f80d3003a)))) (q (q (q (w 0x11dc5578bc0834b 0x21ec32985fb0bce 0x1ad4336872b11c2 0x6944438b9d0d72) (w 0x2cdc1a780e70722 0x20a4420801d0f0e 0x1f1442b811f1116 0x113c36b401d81a6)) (q (w 0x40c02480e78942 0x2a0c27985570202 0x1a744a188e11232 0x56c1c086c30cda) (w 0x14f443d842310fa 0x21fc43585330a82 0x142c3e287e91102 0x83e0a689ca834b))) (q (q (w 0x40408180410cb1 0x197c0a68a47035e 0x1a0c336818904fa 0xd341a483810d86) (w 0x21fc43583e907ce 0x142c42b88290fd2 0x164c2ed4041829a 0x1e941078040842b)) (q (w 0x1063e28829034a 0x404081804701cd 0xe1454184f30aae 0x253c4a181ad035e) (w 0x1b2c36888d30d7a 0x254c54140e782b6 0x19640238049070a 0x6b40d781010206)))))) (q (q (q (q (q (w 0x11ec27641a582b6 0x263438484f30aae 0x221c0d2868911a6 0x197c11186dd11fa) (w 0xd1c4ba8351069a 0x20a43f4887f10d6 0x215c0ad84230256 0x197c1618768841f)) (q (w 0x21ac0d781a500e6 0xacc0ad87e910fe 0x1bac1618474834b 0x1b8434c82230582) (w 0x155c250844f0dbe 0x26343848a8309e6 0xfac0d2868911a6 0x21f40ad80e7041e))) (q (q (w 0x150429e887b0846 0xe5c1c987a50a66 0x21fc4358041072a 0x215c41487e91102) (w 0x23fa020c50b0f8a 0xcd42ab83950942 0xd5c1f5844f09e6 0x263433487091766)) (q (w 0x1a2434588d301ce 0x21f40ad88e11486 0x150429e887b0846 0x220443f886b0a66) (w 0x39e1a7850b0fd2 0x39c3d283970329 0x740208787166e 0x222c414884101a6)))) (q (q (q (w 0x2f0c3e28857023e 0x194a00ec8570f8a 0xf6c00e40418c16 0x1b2c35e89fe803b) (w 0x761e6801c81a7 0x39e2238a8d0cc9 0x47e40785c31105 0x118c208401d803a)) (q (w 0x54e0a98bce832b 0x62a0d2c1ff0ac1 0x1ec331418b8202 0x1844329420f80fa) (w 0x91e59b87c4846f 0x936288815b14ad 0x9f608f83d70039 0x9360ad89630499))) (q (q (w 0x169a14ac2d50bb1 0xa3c2d342cd84ce 0x324179428f850a 0x2da179c38306fe) (w 0x964497430380d6 0x18bc254860884b3 0xacc20143358c56 0xf8e1a8879e8787)) (q (w 0x2262232c6b105e9 0x18b223ac8cf0a22 0x11ee39c83e70c7e 0x12a61d583af1025) (w 0x132a276c8d5035d 0x119228ec3fb07fe 0xfaa064c2130192 0x1f42232c34d0586))))) (q (q (q (q (w 0x9740a245639732 0x41452c86fc84bb 0xea634b83a88b0b 0x24da2cbc5110c89) (w 0xb8454445b980f2 0x16e615c85b88b77 0x1e022ebc14f1465 0x1e1227fc9dd09fe)) (q (w 0x1dea2f3c9dd141e 0x17b625f8b3701fe 0x2e8a304c26b1635 0x18645ea4635801a) (w 0xfc62da83f08c7f 0x16d63ed85131461 0x249a325c451124d 0x104c376445988b2))) (q (q (w 0x175e28985d68caf 0x1d82341c8b31639 0x282234bc77506a2 0x2d743eb469989b6) (w 0x1ebc1d388c88d37 0x1ebc0a788948d53 0x1b7615083848d63 0x1b2c1c1829b07d1)) (q (w 0x1bae34488d30d7e 0xa8c1c146f5835e 0xa8c3dd471f8d7a 0x56c3758919053e) (w 0x15ac31447258732 0x414415456b8ade 0x115c550472790f6 0xc0a394c6410c8a)))) (q (q (q (w 0xa7435b430385b6 0x63405946b78d16 0x1e1e03581a28ed3 0x1e9603380830165) (w 0x2ca3ddc0370161 0xa2c05b47db806e 0x1fae09e80ba8fd3 0x1e1a407c15b1045)) (q (w 0x3cc0cf48178782 0x3c409f452d8a5a 0x3c41df81a09053 0x1bd60ea86f490f7) (w 0xfa437a871f0d95 0x1bd637a829f03aa 0x2ca38fc037027d 0x79c3ac487d826e))) (q (q (w 0x424364487f83c2 0xdac30786369103 0xd4426d862e9113 0xf8e1f187b291ff) (w 0x248e4098351170d 0x34004800f0e21 0x24fe0798142924f 0x34004800f0e0d)) (q (w 0xf14148819e92af 0xa2e1458b8a8523 0x5760ae815f0cc5 0x13ca0afc1c90f45) (w 0xf1623e83e50356 0x258e0e481d30eb1 0x1f5a4bac73717b1 0x24643eb465d8cba))))))) (q (q (q (q (q (q (w 0x28ac3ad49c590a6 0x724523496392c6 0x273e0e287a89397 0x1e122dac1c90b69) (w 0x1dea4eec1d5039e 0x25d24f9c1d503ca 0x1fba4bac00f116e 0x27ee007800d0012)) (q (w 0x283e0e781c90ef1 0x283c3bd81db0f31 0x255e457895683b7 0x222a4fdc89113f5) (w 0x255a507c79709ba 0x1dea515c2d705c6 0x1d5a0f1c1d303c6 0x78e0f1875b039e))) (q (q (w 0xfe2517c4dd0f1d 0x1a0a518c1fb05ae 0x111c3324a33876a 0xee41da89fa9477) (w 0x1cde39b898a94b3 0x23823a6c5af0e99 0x18724c5c3e512da 0x1554311461d8aaa)) (q (w 0x2a3622f80629513 0x28c24e2c9c51135 0x56c44d4a318772 0x20c2354aa190a6) (w 0x2b2e14c8998955f 0xc1a56bc3b915ad 0x7ec0d04ae9863e 0x7dc56b83f883f7)))) (q (q (q (w 0x2c2e0a7884295e7 0x1e9a018c0310489 0x16a258dca4711c2 0x1eac4934b1d8432) (w 0x1e4426e88848f57 0x1e0c26e8840924f 0x2cc604b8b80964b 0x2b1a0dcc1b91725)) (q (w 0xcbc2f64ac78222 0x28ae16e8a2a8bdb 0x2a2a184c22f0611 0x15b434a4a8b8ada) (w 0x2d760fa85608d2b 0x2eda2dcc1d10b71 0x7242ae4b6383a2 0x84e10982ec8abb))) (q (q (w 0x29c20dcc0d70371 0x7242eb42ed8732 0xa2614486348baf 0x1d12538c27b06fd) (w 0x72c3ac47458a4e 0x2926524877a9703 0x2e2e3eb81c30f69 0x2e4e3e881c30f5d)) (q (w 0xfe25ccc3b506dd 0x70c5c04ba3876a 0x14744354b819492 0x1eb40a888928a3b) (w 0x103c3a28968975f 0x136c422440f8aee 0x137c3c747459082 0x273c3e448419106))))) (q (q (q (q (w 0x222a4b1c9630eda 0x1e42445c8a709b6 0x70c3d449699726 0x2cb659685a6939f) (w 0x253c1c08a6f03dd 0x1cc48c4a6f8d7a 0x140624785009727 0x1d6a5c2c5191709)) (q (w 0x2e04524879903ae 0x21342df884a9493 0x22842df889e9703 0x11dc2858900976f) (w 0x221426d88a09783 0x1d144284bcd918e 0x2f3e28988988e8b 0x2f4e1dd83b70f8d))) (q (q (w 0x23025ebc2dd07f1 0x2f6e4638bd98b7e 0x2f864ee89f30f81 0x2a241a2822b0489) (w 0x16fc371461d8c3a 0x12dc2fb4a898e0e 0x2f961eb88d097c7 0x2b6e2888adb0b2d)) (q (w 0x16f622385bd1309 0x271a5f3c3d90f9d 0x5b44e64be98106 0x2f260fa8bc897d7) (w 0x284a087c10f1101 0x142428384770a16 0x3ac0fa813e9103 0x57e0af87c09427)))) (q (q (q (w 0x13d427984a50dcd 0x1b9e24385f6894b 0x263a5f6c1f50339 0x244e23484391226) (w 0x17362e885cd11d5 0x23ae0f081d50f31 0x14cc282415f82be 0x21840ea87ce931f)) (q (w 0x1f9c0ea86c897df 0x2fce01c80b297e3 0x290a5fac0910cb5 0x18446c47fd8ffa) (w 0x23662e1884a80c3 0xadc1794bf78006 0x2c041f382b50536 0x2184369866f0732))) (q (q (w 0x155c2e187131152 0x1c945f342f38a22 0xc2e1886117cf 0x2fde1e88bf70796) (w 0xc5fcc5c31185 0x16bc2614bf797ee 0x2fde1eb8be517ee 0x1d344f482870611)) (q (w 0x212c5f388c2850f 0x159c14385c310c2 0x2f941e583d10006 0x212c17988c28613) (w 0x136c001832f0b86 0xb6c170800e85e7 0x150456685d91332 0x268c32886550c26)))))) (q (q (q (q (q (w 0x212c0ad86f50722 0x1f3c43088ab0dc6 0xbcc2d783d90b86 0x1d4216dc5df0006) (w 0x864114821b13d2 0xb6c13e421b843a 0x2fdc1e88be50796 0xc2410d8a870612)) (q (w 0xb6e1eb8bf717ca 0xa170c5c31125 0xc2617082f387ae 0x170c00142db85b6) (w 0x1bd62e182f28ca3 0x94e1a282530805 0x39a5f3c5c310c1 0xf5c16d83d10ace))) (q (q (w 0x2fee2d58acc97ef 0x1b8a0a2c4330289 0xf5c00185c3089a 0x2fdc2828507092a) (w 0xae43b74bfd85b6 0x1b8c26d8be91302 0x142450b849504fa 0x212c4618399088e)) (q (w 0xf2c00185c310c2 0x2fdc5fe83d10a16 0x119a5fec3d705b6 0x30062238bff959a) (w 0x22ac2d7895d14ea 0xb6c5fb80030b86 0x25761eb8be517fa 0xa53ac0731445)))) (q (q (q (w 0x5142104bfd87b6 0x37406f85f89807 0x2574482821a980b 0xa3a603cbf717ca) (w 0x95c45b89df09fa 0x187430982530806 0x35c06f8c050bee 0x25745f28c0701ba)) (q (w 0x94e1eb82db17ee 0xc1ec85c317dd 0x1c42129c2530796 0x5a45f8428f83c2) (w 0x1e8c0ef876485b7 0xe421041df90fe 0x94e1eb825289fb 0x230230ec08d08d5))) (q (q (w 0x10fc49c487f8b86 0x184630886e692bb 0x822373c4190099 0x2ccc26949df8a76) (w 0x23c4e34b339422 0x26fe4df864297ef 0x91a602c2af0b51 0x1a4c09142478bda)) (q (w 0xe9c2fe89c08bdb 0x30260db89e4980f 0x3da457c8af0821 0x3de0a081470646) (w 0x13522f3c5e71049 0x1d62605c02d0052 0x13ca3acc1d1038e 0x238451b8c0d82b6))))) (q (q (q (q (w 0x1e2c5d387c8981f 0x70c3e041e383c6 0x1de25d3c7a30f0a 0xb7405d4c11839a) (w 0x1c941794c13806e 0x2ecc07d88d6982b 0x16542d98b20982f 0x2a0260cc5db0bb2)) (q (w 0xf340014a81868e 0x30762ca89fa9837 0xcea586c5951619 0xd0260fc3530472) (w 0xb1c3b7434181b2 0x93635f824c858f 0x71c6084c218d12 0x308e1eb88249823))) (q (q (w 0x309646185bf1191 0x25460ea89511505 0x216c3d481c70f91 0x259c0d6415f82be) (w 0x3ac0858140984f 0x30ae39a83349853 0x291a2a2c4070a89 0x218a616c397152e)) (q (w 0x54453749119222 0x1dec0ec879894df 0x21a25d3cba71822 0x2cfa608c7b5038e) (w 0x12c45f14b3f977a 0x2f8e09c819c977b 0x1d6a0f8c1f10ac1 0x1ef2617c79903ba)))) (q (q (q (w 0x3b2618c82d03aa 0x22dc39b40ed92fe 0x1d663ac8c2e8e6f 0x25fe5c289d10259) (w 0x2e161c089d10da9 0x1f4a617ca3709e9 0xda446e4c33879e 0x2cdc12387bc86d3)) (q (w 0xcfe19f881a848f 0x132a1c3c5b3070d 0x8c21b496d92da 0xe7c4254023805a) (w 0x28642ac402d8f5a 0x7be4a981ee886f 0x29460d688e114a1 0x152a59bc3cb0039))) (q (q (w 0x13da61ac5590e8e 0xc941ba4ae795ce 0x246446a8afc864b 0x5342768ac086eb) (w 0x30e609081f2986f 0x1a0a61dc44f09e1 0x6ba61ec4110c36 0x32c36b4c3f829a)) (q (w 0x30436b40cb8946 0x22c0df40c1895a 0x79c3b98161095b 0x1f4c0e081e10f62) (w 0x20437c416183aa 0x162447f46d7810a 0x502620c5d511d2 0x170446247698ed2)))))))))) (q (q (q (w 0x1be401987689887 0x58436b81bf02c6 0x7843d881e70ee6 0x7543e981e50f26) (w 0x310c40e41618382 0x31165f985408ed3 0xbb436785ab1881 0x18dc46583511242)) (q (w 0x2dc05982b30276 0x142c622864d119a 0x1da443e819f033a 0x58c1ea83db109e) (w 0x1b5c37c888700ce 0x584083810d0222 0x1ec43b983d9106e 0x7840f387d30f26))) (w 0x70445981d503ca 0x2c3 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1425454),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(9,14430126281),(14,117660227911766),(15,19109721485375914416294164928141738016),(17,127556838875271),(21,13288923271),(22,837755300987322429),(24,109413085282471),(26,7416311777694326096007),(29,16926990841650492131713038),(30,109412682498185),(32,1139547611231649980),(38,1622155),(46,15167873163),(48,1400971),(63,163421989087055435124835434502),(96,16617236399593237087901235419493253126),(98,1026942225236975816),(100,282270278373146871828672757766),(101,16617236416925606785221221818539524102),(105,11843327642267988451354),(115,124259512303790),(118,1139547061341454524),(123,64078972100324597892792456),(135,6752197464743073595422),(139,133605361377481),(143,14362722390),(150,11585118278274758623261),(162,7416487435122425118868),(169,117570471193471488694116358),(174,122407096840672632358789126),(175,1008911880251736097),(176,1089933788496535585),(183,707150362641645626),(187,13490045063),(189,981886983952629915),(190,3383607),(197,117570471175457090184601610),(202,1067478470845169864),(205,121508719665298),(210,15101075613),(220,85222285762590),(237,711654513232846881),(239,864776900026572833),(241,1008893188151312417),(247,11621863147636018077725),(248,15100797073),(249,14429634695),(253,66498041368780108440174737),(258,111612644769846),(259,15101075601),(262,80273610948643),(263,122406174417886809864421391),(265,2028404386284037923462673126735878),(266,136905372541104),(267,128106460790951),(268,94018043199622),(269,9150679567770338803846),(270,124804368777350),(273,14905419600110310195234),(274,92918531571846),(275,95117554827398),(276,99515601338502),(282,23757373539),(283,1139544311153205436),(286,5608057922228349820951),(288,1468229558448218118),(290,95668787273862),(291,963870386419859479),(294,1032515439619671655611281924127),(297,1116993321895403617),(298,136905372278937),(300,139104395600041),(301,16712106153),(302,8597011493599088656532),(305,1342097980676988938),(306,1342104577746755594),(311,139104932987093),(312,837765199746654346),(318,14362820694),(323,76473708765689471380701358),(324,1067478468093370536),(325,139104395698349),(326,56826044448500371395133588),(327,47153494035810483368894497),(328,41875144472763757057525538908229812372),(330,132506990272657),(349,1080959577744744497),(350,9597493264),(352,123616834470152191827386402),(354,10551929453568162258958),(355,648580475593957425),(356,2271877479334687806636249575604240),(357,12765583798204147130397),(358,129755929501869),(365,4442323119933164259420824033566753),(367,139104932995265),(368,14630469679),(377,1499182),(378,11289920815357093109778),(380,3514711),(382,3547447),(383,1094477525801844870),(384,837769598330101906),(385,8892109854235006476430),(386,1089971177462849682),(387,1089973376486105234),(388,14631231578),(393,25942769225122153478127861994331950864809295323162),(394,114859759342597481028821024),(395,517249969341432039186687935647780430217282),(396,1441249191900184608),(398,124259512434863),(402,9039769388963176186008),(410,931043344219167655751412285492),(415,102266997989522),(416,102266997989527),(417,1094498968695120058),(427,11806208973589042167833),(432,869296444452053046),(436,136903493427381),(439,1008905284121591904),(442,309512515282083774287235506190),(443,1116998273120780440),(444,3449203),(451,16174891181),(452,14698463371),(453,309514329630174497402702397472),(468,2515266397298923014271456770277404),(475,981870484633411611),(477,711654509138894875),(481,16980516913),(482,7018560508610361091499881717309471),(497,9150404801458388541468),(498,12618090910408166268950),(504,16980222122),(507,8412710711340396249223),(513,16980517040),(514,14794739153262386675778),(517,1135044011537342665),(519,9335147001915733975254),(523,136355885326525),(525,129755929501835),(538,614091104055374942786989269140),(539,125359426855112),(541,181424519471114),(542,14698594509),(545,132506319544525),(556,2767164743340240486406),(560,15168282794),(562,11806208971389213605905),(570,9298276025712023183453),(573,8357145076113027251948350610014240),(577,282280555275775397087943393298),(582,2515308503280075497729613917339700),(594,7018003431059210846814719629803530),(596,6973711533059362496566),(597,6715331001493094449206),(598,720663361889681553),(605,55616491349509745386070151),(606,15101075609),(608,11437373169657520209951),(609,1933451),(616,63475320946320323218677814),(630,1445673074652561422),(637,133055739748507),(638,7896102763995906252934),(639,1116992773347090489),(640,1094495670428688586),(654,188030850195478),(658,74960116147105199498666038),(661,5903674262249538740366),(662,66196547657538609962229900),(663,1139536064883155144),(664,1026942225773822109),(667,1026944424931295389),(669,125359426699421),(672,1139536064882999453),(673,41875225666782005104206695762565955729),(674,1008927827197239452),(675,14362951880),(676,133605361377430),(678,9298167940976341516444),(682,16443465941),(686,2535548817783202240660741470543901),(689,16107421726),(690,118211795427475),(691,1982691),(692,297140974714950986839901093940),(693,206716307021912),(706,26296202859679909463449626),(710,2454431560583041301546289728946210),(712,13282160193960348811304),(715,14020088509750865256508),(717,76171514204273411884744904),(718,136355079848104),(726,1639371844329504812),(730,29319808829440772280672285),(731,139103388950701),(732,2398346971400487747601),(733,136905372278929),(734,1135039062661095571),(738,16175087821),(742,4464621020978478514208),(747,3579078226246335963158),(750,9335174027362258354361),(755,9150449851754151936057),(758,7932919693698909003922),(759,134704335896755),(767,13872496542212319518776),(769,64383048328715367900954771),(771,13724918087124272185396),(772,132506319282349),(776,1139544310817661106),(782,13288988817),(783,8264979100320718872634),(784,1135041812513841332),(785,1135043461982617780),(794,1026919682631098536),(799,139104932503705),(804,14020088505352482938909),(805,3431432186374935101446),(806,134706416558269),(807,9335169527061367455956),(808,1425511),(811,12618469225971206258775),(812,14351864145614343323654),(813,14698004619),(814,9298167906338033598497),(815,14315123789751604543522),(816,2312442300355490579888528234397714),(817,14942159955973048975366),(818,1017924578943811722),(819,15089887040847405711394),(820,3449143),(821,3481903),(822,3514655),(823,3547451),(824,37782916774058281973399612),(825,837768498281513018),(829,3449113),(830,3514649),(831,3547417),(832,3416349),(833,1089970077414260850),(834,3547421),(835,1697892797673570336),(839,9150593972441799458873),(840,3547423),(841,1761415),(842,33853944681719847509622818),(843,9150404794861318774800),(844,596758430023459518457370312736),(845,9298140884736309698590),(846,3514715),(847,14765744275),(848,247603725590029681966163705866),(850,3350827),(851,3383599),(852,9298239962829606625341),(853,111063963148427),(854,3186995),(855,309517654212968340240143351840),(856,8855419025868774957083),(857,36573843362462369485094944),(859,10588683330128273858582),(861,14430126215),(862,3383611),(863,3416379),(866,13872496542762679066649),(867,9150404784419448447030),(868,711649014735487006),(873,3547457),(874,14020088512500852293692),(876,14647165200672710262850),(877,3318087),(878,11584821018158558404634),(879,14942313105852063088706),(880,15052993570294320398402),(881,80273610948710),(882,80274080784430),(883,14430052491),(884,2711851),(885,86742825904327641916506138),(886,12618090910408166268998),(887,120960977158283),(889,284755528881373903497283764246),(890,1499239),(892,1089951383434608754),(893,36574286124867380446691360),(894,10551929453568162258970),(896,1139544860908855453),(899,1080944184179867760),(903,1105995),(904,702641815480746012),(906,76171477310752275358351477),(907,13557424267),(911,55616823422429918951276689),(914,37782289463144991374442527),(915,8043744286519219970071),(916,7707625169460437396075983185444930),(917,3416435),(918,544759813427198308464242081834),(923,76473745663674068514472104),(926,851282596369686674),(927,11806208973589243494429),(930,9150593984536695742522),(931,132505983885488),(933,4464548965583463874585),(934,9335137993064527020204),(936,9298276039463032750258),(938,1418702609883824188),(940,711654512695713825),(942,1562766664964194318),(943,15100780689),(958,684627416971264024),(963,66497856833787026402918545),(973,11585118263981107462170),(974,11806479223652350337056),(978,720662261773983880),(981,810742502202245148),(988,11584848044704326213661),(989,53198971783200660266270860),(1004,122407096840658888262115334),(1005,6235720156976579199116),(1007,819735405792378934),(1009,837749804301860922),(1011,864771402066083904),(1012,6973648470568407777420),(1013,55919313131750608111542412),(1015,981864992377716826),(1016,1008886590141939808),(1018,133605831123122),(1020,123617277192009961460531234),(1022,42920261207088902091038742),(1024,4612172457219889520669),(1026,1135006073687965820),(1028,1139547609218121885),(1029,122105197422654854925770786),(1031,6863008500583537827867),(1032,13758750865),(1033,819754099772031030),(1034,132506990256273),(1035,76472675437228434505547921),(1036,136904768299161),(1037,837771247731761298),(1039,111063963394187),(1040,990891984317841462),(1044,55617266144289887205113992),(1056,963853891262005337),(1085,76472675473257231524511897),(1087,16643981359),(1088,542278793642921171429886263318),(1092,136905506594969),(1093,9298167937122211668057),(1102,98967590600806),(1111,1080980472493310064),(1115,124806650757288),(1117,9150566931049000927325),(1128,1966254),(1129,3383583),(1130,2629919),(1131,1445673074652561430),(1132,12482723887),(1133,1117015863091576921),(1134,136903493353653),(1135,9150666047626010296409),(1136,10551947470165694996502),(1137,6490985149463174725240367836741664),(1138,13557424273),(1139,1292568830941724704),(1140,3449209),(1141,711654509541597217),(1142,36574286156377732283760672),(1143,132506990493871),(1144,8264979067335235330075),(1145,118211594346675),(1146,981886980193509403),(1147,2892063),(1148,15100747921),(1149,15100797081),(1150,139104933011640),(1151,113643491624268673533354039),(1152,14765744338),(1153,1654855),(1154,1269899),(1155,14765744267),(1156,1679502),(1157,14429593735),(1158,86441553801713007995387935),(1159,708131022280062442320593084447),(1160,8855301932278463569979),(1161,5239285192883954139162),(1162,309521584070535900715809177632),(1163,118210788794503),(1164,10551947470165694996494),(1165,86441775180659589822799886),(1166,1008911880251637793),(1167,11437526296992653131814),(1169,74960116241692341310070841),(1170,10551974489564368805902),(1171,8855401009271242760281),(1172,2629947),(1173,309514328670813196232205615135),(1174,8154325639884241059904),(1175,16980517096),(1176,123709823656089),(1177,1139547611231568050),(1178,139104396001482),(1179,19647258394216945615552526),(1180,1654919),(1181,1589839395187032124),(1182,12952387614),(1183,7859141725703172726934),(1184,13688047119174080364604),(1185,3514721),(1186,2892097),(1187,14020088509750529499195),(1188,3121473),(1189,309521584070549411513952895005),(1190,27808651491856696255627278),(1191,3383643),(1192,240188176272918688670088126495),(1193,2842939),(1194,2580767),(1195,1080962878159519856),(1196,1134987379708313724),(1197,1139536065151606984),(1198,1679495),(1199,2629943),(1200,19647073926779507122053142),(1201,1008893188419747873),(1202,2810167),(1203,1292563883072208918),(1204,8855148809893817745441),(1205,3449175),(1206,1292580927314640918),(1207,26599578080260235488083990),(1208,3383639),(1209,2547999),(1210,73450656238788712510881960),(1211,9150593984536427307062),(1212,2892119),(1213,3416445),(1214,14315123807345938333762),(1215,37783396492986988307562525),(1216,29319845722916825407553568),(1217,864778549428609088),(1218,120960977551507),(1219,18136064262251954405949466),(1220,18136064257745605194104854),(1221,284753715345052498618726211606),(1222,3416411),(1223,1139531116342124698),(1224,14430052494),(1225,139104933011688),(1226,80273610948655),(1227,16712106041),(1228,891808394335355014),(1229,13288988831),(1230,981847947531182163),(1231,1089990963436904531),(1232,1134992872366907451),(1233,837755299443515453),(1234,8929061886975671803965),(1235,819740354467119158),(1236,19647110820264355939139598),(1237,133605092827283),(1238,7896107292886918439060),(1239,16711983288),(1240,7121294492848293650486),(1241,8117414157133615882380),(1242,16174678121),(1243,3383667),(1244,14429569159),(1245,14429839495),(1246,7084382987553988771984),(1247,37783211994006760236449824),(1248,37783211921949166198521888),(1249,905332389169143944),(1250,708177872841491411418101317646),(1251,1163403),(1252,10134601863),(1253,10551974491763392094230),(1254,8412701696994047139994),(1255,8264843959342521901081),(1256,3121467),(1257,9298275992726473170974),(1258,16175169585),(1259,132506721984687),(1260,13651153631026661179442),(1261,8265127720761850642528),(1262,864774697848676383),(1263,564568667371049137378644131984),(1264,58337349238422802915295372),(1265,6863008486290155315225),(1266,1794190),(1267,15167774859),(1268,139104396001450),(1269,1666466560019808306),(1270,139102985822269),(1271,139104597450972),(1272,7084261359569871495198),(1273,711652310518341665),(1274,13651108582383788974135),(1275,9335079442422691348680),(1276,14430060745),(1277,981883686357368922),(1278,968389381894381715),(1279,11585073225236054728730),(1280,58336906516558436010918024),(1281,309517654212945806846964482062),(1282,139104395583661),(1283,16980386011),(1284,72846488039968136470396960),(1285,14698561690),(1286,80274080784414),(1287,9298122867041077305433),(1288,14430052502),(1289,55616380669045303061651592),(1290,1026944424528674966),(1291,1094495120404332698),(1292,1026944424931451080),(1293,7084252354570109820987),(1294,13557424287),(1295,1117025214578589896),(1296,986406529518493846),(1297,10551947455322220896270),(1298,963853886832238615),(1299,16174669997),(1300,1121530463741837512),(1301,869293696008462448),(1302,1794246),(1303,684603224963620951),(1304,869295894763380881),(1305,73147133381172415805235314),(1306,10551929440923711389721),(1307,2842911),(1308,1418651476888338446),(1309,1017933924792647818),(1310,1292566082363932698),(1311,26296202859679909463449614),(1312,11806479192865420607517),(1313,27808651491856696322809878),(1314,931027632500050764523907579929),(1315,10551803340134145040406),(1316,711654513233231905),(1317,12765709902292852490266),(1318,29319845736440270149648410),(1319,1562812850090295378),(1320,86445058993852977741291542),(1321,16980394189),(1322,15167995979),(1323,1032515441575152628765896966170),(1324,8043649714780571410522),(1325,16926990841650492131721238),(1326,14362935371),(1327,133055538454729),(1328,1139547611231781084),(1329,1544752266454679566),(1330,26599578134303431016497166),(1331,26599578080272879938953242),(1332,5903674262249203130504),(1333,139104395796679),(1334,118211594150041),(1335,1022612225890252600466699935773),(1336,11585046203638290464813),(1337,10551947485558790660121),(1338,10552181674938504306717),(1339,309517654397557380915957006361),(1340,34760011924705551143452694),(1341,14698029195),(1342,16174915754),(1343,125358688600264),(1344,14020646961052125724729),(1345,12765561280205473407007),(1346,98416425255046),(1347,133605092679827),(1348,131951194357894),(1349,33853944717761840547381292),(1350,66800715464475091397607563),(1351,8966135548799832473746),(1352,4612208486017445355549),(1353,1292583676697788442),(1354,940939013525403965817992208413),(1355,1292568831210225696),(1356,16174678189),(1357,284744042757759830836367278102),(1358,1139544860908806301),(1359,1851531),(1360,9298140900131283918875),(1361,13651113095330674655303),(1362,1121529913046376658),(1363,1094498968963571890),(1364,73450582456316567458594962),(1365,7626953570371634206016490371997718),(1366,4021727996733640753158),(1367,13288743051),(1368,120960977551387),(1369,14429634643),(1370,12765709898993713274909),(1371,129757540491469),(1372,3039579),(1373,1094495119531794579),(1374,29319845722916825407553565),(1375,1139540462862213293),(1376,11806208973588706598929),(1377,11806353092076122865689),(1378,1089990971021230278),(1379,968361341193633816),(1380,27808651491841852848709646),(1381,891799597302726703),(1382,132506990485703),(1383,7416487421928285585556),(1384,132506721984657),(1385,15168397482),(1386,111829918476942290041921591),(1387,8412584596254762442891),(1388,11409399883),(1389,37783211944481459865616416),(1390,1974501),(1391,1139543211306008777),(1392,11437499272096421175334),(1393,63475173277808086433841299),(1394,129757943210096),(1395,12766115222959639707671),(1396,1103514962096447634),(1397,96718677547955175890878481),(1398,64079857652130375701569672),(1399,1089992620221554834),(1400,1008906378531954727),(1401,564558995374124356240726499467),(1402,128107467563142),(1403,68006689561794613394997280),(1404,76171514204273961640558796),(1405,14698274961),(1406,11806479192865622130720),(1407,136905372827849),(1408,11806479192865622065184),(1409,1139540462862344349),(1410,1139547611231699126),(1411,136905506611381),(1412,1135041812513849533),(1413,8043618117555973234715),(1414,136905372393641),(1415,12617969311018801094687),(1416,7084346957107501006992),(1417,1843293),(1418,716156463526002742),(1419,160949132097932079029763121166),(1420,15101173963),(1421,86446239585456102966550550),(1422,1017924576259162246),(1423,37783211921949165929889821),(1424,810742502202261534),(1425,960671696029296940649682370594),(1426,7896044216647773003834),(1427,120410079993883),(1428,53199119357155448965939336),(1429,995415378779332754),(1430,129755929518255),(1431,1679558),(1432,96217066496030),(1433,1026938926231896211),(1434,1622091),(1435,117660697706582),(1436,1139547611231781052),(1437,6494015110253986848910),(1438,1135028616763613340),(1439,7933045807684426907800),(1440,8892141388779454971934),(1441,132506319184045),(1442,990912328102027403),(1443,1843233),(1444,7084252339176946802713),(1445,8892141388778314014750),(1446,16443531443),(1447,7416311777694326096017),(1448,7416460396482029322385),(1449,1139547610761617589),(1450,132506721837225),(1451,102814940921886),(1452,139104597450940),(1453,3121495),(1454,123705595469969),(1455,139104060145757),(1456,132503836164269),(1457,2398328957001978265617),(1458,37783212025555599678210098),(1459,7121294485151041167390),(1460,626464157735231702525732356240),(1461,139102986543292),(1462,15839346731),(1463,12214255663),(1464,12953501750),(1465,7121262966551994310710),(1466,123709756276893),(1467,6789217058629136621704),(1468,9187293788211378331784),(1469,13490184327),(1470,123709823377553),(1471,1581110),(1472,16107651130),(1473,139103321694361),(1474,309521584070553912365539541018),(1475,1116991675178483832),(1476,1794183),(1477,9297870667660967288857),(1478,134704604553366),(1479,6715326496793754263686),(1480,133605361377415),(1481,10552181674940316254239),(1482,3039519),(1483,132506721984681),(1484,67706967192906584519057504),(1485,14698594504),(1486,11437499272096421175318),(1487,132506721984685),(1488,15100797085),(1489,7121271974300937879709),(1490,136905372475561),(1491,864778000343957537),(1492,9335137994163635978408),(1493,16980385949),(1494,11437373169657520111647),(1495,981870487519322139),(1496,11843201538727830872090),(1497,11806208974138932191257),(1498,968367938397724810),(1499,16107962464),(1500,2040037),(1501,711652310853885985),(1502,133605495578802),(1503,2892057),(1504,14697603155),(1505,963817603619627039),(1506,1819515829424324652),(1507,12766061180315008196639),(1508,56825306493165181198278795),(1509,1794063),(1510,9150666047630171045977),(1511,9150566911255912357917),(1512,15100780697),(1513,981871590654828571),(1514,136905573703833),(1515,7121289990348245041297),(1516,16643981425),(1517,16644964472),(1518,136905506693301),(1519,120410617389203),(1520,864778000075071521),(1521,465521373494125413362618785932),(1522,1966263),(1523,12885426223),(1524,1187979),(1525,8412701696994047139979),(1526,56825306493165181198278796),(1527,864777996719628321),(1528,58034269170230913495998497),(1529,7416311777693990502540),(1530,14698274955),(1531,1302667),(1532,16912449583),(1533,132504641658989),(1534,1302574),(1535,132506990493897),(1536,132506990633161),(1537,64684873982270451391561862),(1538,124258371362959),(1539,309521584070553915114117136413),(1540,14698160287),(1541,14429577351),(1542,12765561280206010277919),(1543,27808651527885493341773846),(1544,9298023790048297885727),(1545,7121204408760111603852),(1546,55312968343251016309014559),(1547,19647258425742143007178777),(1548,9187564015185411948574),(1549,1581102),(1550,75264524651112766155096154),(1551,11437526317883373985814),(1552,710651029405472784137509625887),(1553,105564860842038),(1554,16913399932),(1555,16926990787607296603275286),(1556,7932820613957418115208),(1557,1010272715659251607974130942004),(1558,19647221536757595215470614),(1559,1292583676697722906),(1560,8264961087019841667105),(1561,133053859905566),(1562,76171218979794943164678300),(1563,160950038533970314825782403086),(1564,14429905031),(1565,1558296054712647757),(1566,5050926655076940492724529456808050),(1567,10551803340134145040398),(1569,133057014022191)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xed40c98a010d05 0xf3c43241938772 0xf3443242ed82c2 0x28c416e86828daf) (w 0x4dc09c80f10162 0x21941718c428ed3 0xdc09d8af290fb 0x1b5c40e887d0162)) (q (w 0x2194459806700ae 0x1a0a36bc7730f26 0xd9c0a4487d86ce 0x63403582dd0d06) (w 0xdb443e49218f62 0x1ac49083f910fb 0xa401281930166 0x219406b86d70df2))) (q (q (w 0x64e3d887730f26 0xfe41da8b3b0d05 0x1a0a36bc06b10fa 0x1b5c16e80af16ee) (w 0x1b5e3d8806b10fa 0xed434182dd0f75 0x1b5c3b4819d0772 0x240c26446d78f62)) (q (w 0x6cc21c868b12d6 0x65c0a44769929a 0xed434180370176 0x27823ddc87d07f2) (w 0x2a416e868301e2 0x2f8c51840a98f76 0x1b5c054806b0772 0x1e4c3b987b10326)))) (q (q (q (w 0x1f4c0e781d30392 0x58443281c105da 0x64e3f5819c8153 0xb5c03583b91462) (w 0x3c4609868285db 0xdc51946d785da 0x21f436b813f033a 0x2f5c34146d785da)) (q (w 0x1eee43e80f1032e 0xdc0578ba30d05 0x21f436b87bb027e 0x7243b987b105da) (w 0x7041e787d303a6 0x2be054816110ca 0x52c05b80730ed1 0x225c443810509b6))) (q (q (w 0x2ec01c853109a6 0x22cc0d3850b09f6 0x28c41b888cb0fd6 0x20dc16b806b0772) (w 0xbb61e4884f0796 0xed40c7871f0d05 0x3c40a1418f90fa 0x63c1fc82dd0d06)) (q (w 0x1dcc3d882ed10fa 0x21940e081d30392 0x30cc05780a902c2 0x30ca054c16110ca) (w 0x21940548793039e 0x52c0d940a982c2 0x2a45a388a2815f 0x19c0b1819e8153))))) (q (q (q (q (w 0x1a2c3348bac82c3 0xbb60e58784831f 0x13c2341c25310cd 0x11f427b44f1931a) (w 0x1c7e51b84f68daf 0x16a405682ab1621 0x2e72155c44713ca 0x2bfc53f476992e6)) (q (w 0x100c2e985dc8f77 0xa0413d83828ba7 0x13fe27f85e68503 0x261a2eec3d71069) (w 0xf4c00145e785de 0x56c38f891890fb 0x165456e8ba88e3f 0x159c4f44921925e))) (q (q (w 0xa2c2ec82851672 0x13ca145c5af1242 0xc842e9492188fa 0x24bc14586190c6e) (w 0x2c6c52888428517 0x3ec0e689608ba7 0x25ce0e68c168c33 0x10ee21d86e904c5)) (q (w 0x13dc13b804f08a2 0x1a741c28381181a 0x17a4398872f0cde 0x73451a427782b6) (w 0x21c01980b888a3 0x9f41ea87c4810f 0xf2459b46e99786 0x155a374c6e910ae)))) (q (q (q (w 0x66405d49878a22 0x95e12b80ba93c3 0x104200ec3d30039 0xc9431c4a0197e6) (w 0xc3c33043258c66 0xacc2c488ec9467 0x47a476c5d90baa 0x16ac5b6401d803a)) (q (w 0x47e1cf86490706 0x1b8626b84d90dc1 0x28d636587391489 0x25f2522c5fd1521) (w 0x13d2528c46f08e2 0x142c29388950d62 0x2bce344898d1523 0x61607284a30309))) (q (q (w 0x61425080a30261 0x48438340a381ca 0xd4441e40e58236 0x56c426412190a2) (w 0x277442d4131912a 0x13244b28b9c830b 0x2e744af8afc8943 0x257e2df88be8947)) (q (w 0x2596470815b15cd 0x26922d0c5a10561 0xf9c3c988a317a2 0xdec1a884df09b6) (w 0xac2451c8650152 0x85c2ca832b0512 0x176c2ec89ad0c6e 0x2ecc15983470f26)))))) (q (q (q (q (q (w 0x102c1cc8b0115fa 0x228c465828b119a 0xdec459886507ba 0x2a40d4832f097e) (w 0x170c45f42b188d6 0x228e1e6832b8006 0xa1a3ddc5b10f75 0xf6c19548bf8ace)) (q (w 0x1d34142840293bb 0x2cd4521428593d2 0x2c462e0800295cf 0x1f4c0ad89e5112d) (w 0x85c2d04b1b93ba 0x176c2ec846908d6 0x85e1eb82d5011a 0x16864af88c50656))) (q (q (w 0x23342d583990c8d 0x142c2998467159a 0x111c3d88507139a 0x6bc44b814b029a) (w 0x1f4c05488b31232 0x25ec36588d313ba 0x192c6064acd8d9a 0x1044242889712ca)) (q (w 0x1354269841908ee 0x40444385670b8a 0xf5c07c8837020a 0x1d458d881d035a) (w 0x2b34039807700f2 0x1fec36588d3129e 0x27743e980a91166 0x112c13685a88c97)))) (q (q (q (w 0x10442b286f904db 0x26e42e284d50832 0x3ec44387930ace 0x22cc0d686fd01f2) (w 0x20dc4ee87d30152 0xd5c591489787ae 0x159432c879312e6 0x21d420f86f9017a)) (q (w 0x1f4c05487fb1162 0xac4264435793ba 0x1fee44382b1820a 0x1714208826d06ae) (w 0xf7c4ee87d31166 0x1a2c4b583d7106e 0xd5e2098b1b112e 0x159c1ab84190ff5))) (q (q (w 0xf7c4ee87d30826 0x1a2c4b583d7106e 0x11942358b1b112e 0x1d440e83d7106e) (w 0x1f4c054807700f2 0xac21abc64b13ba 0x20dc345896b07be 0x6bc235841307ae)) (q (w 0x2a44ee87d31636 0x233440480ec8563 0x25cc57e8391134a 0x10442b28793069e) (w 0x221c20f84190df2 0x159c2e2826d0562 0x22cc1eb883708d6 0x16843b983570c96))))) (q (q (q (q (w 0x213c58d895f118a 0xcac05489dd0fa6 0x150457f88be8563 0x1ec41c885af0caa) (w 0x2bac61b83e9119a 0x2a445980030572 0xd5e42789dd0fa6 0x2d0c20585951879)) (q (w 0x232c2b386390c6e 0x233457e834706a2 0xabc41b8a7d0806 0x1cc1ab83d7055a) (w 0x16843b9864b0562 0x231442780a91166 0xaa420140a992be 0x2a445188648553))) (q (q (w 0xac62d78b028153 0x2d3a1abc4ed07d1 0x96420144ed83ea 0x16861a78b1684b3) (w 0x2ea325c1670339 0x25b416246f98402 0x15342844773820a 0x73c3c7454d8a0e)) (q (w 0x6123c9c7cf113e 0x2f843c587c9039a 0xfa44a48596830b 0x1dbc1d385b88f63) (w 0x1fee43088c30f5a 0x126a404c9271141 0x1aa41f4481d8966 0x1a6c3e4483790c6)))) (q (q (q (w 0x21962e088a0909f 0x21843e785b90edd 0x21d61eb88388b73 0x29fa443c0ff0991) (w 0xc4015489782ee 0x17842cb402b848a 0x25ec1c08031981a 0x56c34486bf131a)) (q (w 0x2d52122c5111232 0x166440c48a38b2a 0x206626d85568b33 0x2662144c5750511) (w 0x263c0af48b1955e 0x22fe121802a9167 0x232e1a3814508cd 0xb7616e836d07f1))) (q (q (w 0x1e8c3e081c50ec9 0x2d1c0af47598eb2 0x43e089810e924f 0xb722f9c60b0be5) (w 0x7a40b042018402 0xb762b8840e82c3 0x287a207c1cd0b41 0x844350457195ba)) (q (w 0x38607084d28b43 0x32a350c0051161 0x2ee42cd40cb87fe 0x28e0eb80a28b37) (w 0x94a0ebc56f0949 0x36407042538c4a 0x1e415c835681c3 0x129626d86fa86af))))))) (q (q (q (q (q (q (w 0xec61d883ad116d 0x2062458c9f10f79 0x1f241f38949928a 0x1604120495f8f82) (w 0x90406684ca8483 0x1ab419a82f50002 0x199c32f86db0e6a 0x92c18783a30446)) (q (w 0x2eb426083e707d6 0x1a2c46986690d96 0x2c2a000c351020a 0x5bc3d04241876e) (w 0x13bc285851f0a0e 0xd061a085f682df 0xe8e0ed89cf0f15 0x246a28fc75d09e5))) (q (q (w 0x69a2c0c3991842 0x14e0c0817b00a6 0x21420bdc2910341 0x602148c78306ba) (w 0xc3406446db80ae 0x1d7645887d4861b 0x231a090c1211045 0x22c641a886306a2)) (q (w 0x246e020829314c1 0x25ca4b2c35115f9 0x42c509498f8732 0x38e08580e2934b) (w 0x26843d083a710a5 0x14e02981a09343 0x273e2838aef0a11 0x1942357c3990d5d)))) (q (q (q (w 0xa242d449dd87b6 0x11245f542898b46 0x2d40fa803c93e3 0x16fc430403d816e) (w 0x16fc46140b590c6 0xe6417788cc943f 0x1f3a466c383070a 0x1db2530c833020a)) (q (w 0x77c3d4885b03ba 0x13164bc84c483bf 0x2a1406b821d0bf1 0x1aec22684d30a0a) (w 0x502226c501091e 0x16822fcc03303da 0xe041bf804b04ea 0xc4e21383128d77))) (q (q (w 0x192a4bcc3cd0309 0xcc594464b81d6 0x2b365a08c1894ff 0x25fa575c5c30f9d) (w 0xe9c5ab497f85de 0xf243ae4aef8f7e 0x1f045a38b1e9607 0x25fc3df8b030792)) (q (w 0x28643e3850b0f7a 0x1f5429b87990fae 0x1f4c3e6895b13a6 0x2ada4bfc7cf0dea) (w 0x159c25b841108c6 0xd9431b4ab78f9a 0x2a5430487be9607 0x1b3435e894f12f6))))) (q (q (q (q (w 0xd7c1f38b210d96 0x2e9c5868637068e 0x28643e38ab71606 0xe9c4bf85670fa6) (w 0x14dc3cc83cb0f82 0x2c2e3e6895b0fae 0x1f3c58585bf0fa1 0x1f3c2e1893c9617)) (q (w 0x2c6e2e1887c962f 0x265c39f4b1f8f9e 0xeec4ff86bd0d96 0x15840e08b1f0f7e) (w 0x2c5c3e08ab7074e 0x1f4c4bf8b0b0f7a 0x256c3eb8a190f8e 0x1f4e3e685370f32))) (q (q (w 0x85c3078bd50411 0x170c001893d159a 0x1f4c3e685370f9e 0xe7c577493d8ac2) (w 0x6542b8497f8c8e 0x1f5c285897e832b 0x15c42d585370f32 0x25fe3e6895b127a)) (q (w 0x2c7c3df839f14dd 0x1f1c285897f0e92 0x14dc3cc87d71432 0x1f4e3e987cd12b6) (w 0x24f43e984b70329 0x1f4e2b181958f9a 0x1eba163c5bf058d 0x2e041cb89a30b7e)))) (q (q (q (w 0x22bc2df88aa927b 0x14d629c853512b6 0x1e3c539814f185d 0x1f3c44987ad1106) (w 0x2a4451b8a729157 0x1ebc44288950f22 0x7c445585bf0fa2 0x23e423584390832)) (q (w 0x14f4285808d11ca 0x7c629a88d10a4e 0x1c0c34886fd0bb9 0x149c29e86b11522) (w 0x22142b081c111a2 0x256a472c5350832 0x1e443c6895b94d6 0x256e56e895a92ff))) (q (q (w 0x234447283db0fa1 0x1f424cbc43912b6 0x265a472c8e511f6 0x23944bf4a378b8e) (w 0x20ca472ca370872 0xfa437e893d07a2 0x13d438186d30d22 0x1f3c05a814f058e)) (q (w 0x220c3c788fb097a 0x23942df88930f5a 0x10e4293853d0a16 0x15840e0841903e2) (w 0x22aa472ca370a6a 0x4ac46885bf07b6 0x14d420c88e5132e 0x14f42858439146e)))))) (q (q (q (q (q (w 0x1cfc00048ab8a4e 0x25fc25e80b51162 0x231c41a8a6709be 0x1b2c462899307ae) (w 0x234c23e88e912d6 0x1ac4511851f0d16 0x1fdc44a88850fa2 0x142c31e87af115a)) (q (w 0x108c20985270a7a 0x25c03984310832 0x70446888ab08d2 0x26a2000c5350ac2) (w 0x12f405a82c706a2 0x20cc5308a671082 0x267c4c983d71182 0x220c3e7814f0a3e))) (q (q (w 0x42df88930f5a 0x1cc04b85610382 0x7c423484190862 0x14f428588d10a6a) (w 0x645584130a4e 0x204bc2ad0005 0x2b243e7400192b6 0x25a0f8c8930f5a)) (q (w 0x7040db81f10b86 0x100c21c80730ac2 0x14f4285846708d6 0x288a29ac0010a4e) (w 0x1ebc44a87d115e6 0x14f428581f10b7e 0x10e4468899b0a4e 0x4235807308ce)))) (q (q (q (w 0x502000cb470a6a 0x1e820f8c1470646 0xedc421814f0776 0xede54981ac8647) (w 0x28d212dc60b04b5 0x27b456a43bb89be 0x14d639586bf13fe 0x1cfe3c4834f10b1)) (q (w 0x210641281d10ec1 0x1eba407c80f1055 0x1dea455c7d1038e 0x155a462c7d509be) (w 0x1c241f483e70626 0x1a2446986810d96 0x177c2054313872e 0x103620687ba91cb))) (q (q (w 0x1cda3ddc2150821 0x23f412d8bb90642 0x70405b493d8082 0x256e24384d2816f) (w 0x1ea211bc53f046d 0x16143e4453f83b2 0x10ac06047a9905a 0x42c08a87e692ff)) (q (w 0x1d563aa83829327 0xb96201825905c9 0x260c24a81711415 0x265e04a80029307) (w 0x1f9a4cfc8610b86 0x267c505805702d2 0x28d6048865093db 0x267c4f684950fce))))) (q (q (q (q (w 0x1f9c24a8a0a93db 0x286251ac99f146a 0x57c5d38a2d159e 0x28de480885f0382) (w 0x219c145811f10d1 0x2fec3244a619032 0x216c4968a2d1432 0x25ec38480b514c2)) (q (w 0x30fc34488d30d7e 0x111c480850b146e 0x5d406880d7107a 0x52c02b87e7092a) (w 0x1cc4f687a3146a 0x1f04277899f10be 0x282a068c8611306 0x13be0688857091e))) (q (q (w 0x15c3f380d70a91 0x34442b899f09de 0x13be4d5853a81a3 0xab43dd874702f5) (w 0x219c305860d0c1e 0x13bc42d820b0d8a 0x2342fd878510be 0x11c40518482855b)) (q (w 0x263434082cb08de 0x6cc345867b0d12 0x158442d40a382b6 0xab43d182090146) (w 0x21742ef808d0eca 0x23a43c280bd097e 0x20f40ad81b30d16 0x1f0403980d110b2)))) (q (q (q (w 0x2c6c2e180b50006 0x33c08d85f7104a 0x3e408c8993150a 0x267c3f3849310c2) (w 0x267c3f3849309a6 0x33e06b84d28147 0x2443f380a301be 0x28e4308651133e)) (q (w 0x1f4208dc91b1279 0xab6431877103a2 0xbb2165c8410f79 0x1d5a176c76517a2) (w 0xbb40e681d117a2 0x207a176c759123a 0x17f456a44ef8896 0x21408681be8c1f))) (q (q (w 0xc1e58be68ca3 0x56c27b474787ae 0x220c228878e8eaf 0xe9c3d644518f9e) (w 0x1e43e843a79186 0xa44e448418ee2 0x217e2c988d090af 0xc1c306892d8822)) (q (w 0x257431c8637063e 0x44c1a289af000e 0xc1e1e8836507ae 0xc1c12183d70055) (w 0xf2c1ec81848057 0xf5c45f83448487 0x152a183c3650226 0x15842ac81f908be)))))))) (q (q (q (q (q (q (q (w 0x2ba42f98aa51272 0x18dc1838b4d0bde 0x24b2183c00706ca 0xf5c31c855908be) (w 0xc7e30685771272 0x1584044802313bd 0x183418f8631112e 0x8e18383cb0aee)) (q (w 0x1564104885f0a6d 0x22404a86330ac2 0x8c18383cb112e 0x31419f85f6863f) (w 0x102431b89390ab2 0x8e0118007063e 0x31657e88d511c1 0x20140e680fd068e))) (q (q (w 0x26bc3e682dd1122 0x8b411888490f1a 0x1d1c18380230466 0x1c3c36b402384fa) (w 0x1a244c6827d0152 0xb7437a845085bb 0x1f3c449874702b6 0xc2e183070046)) (q (w 0xf5c00188d907ae 0xf445c48c3907b2 0x1f3c39288928047 0x170c183cbf905bb) (w 0x170c16e431f91b2 0xf64145831e85bb 0xac00182431712 0x8c1e8874707ae)))) (q (q (q (w 0x118c0d1402397ca 0x106a015c06f052e 0x35c505406f8896 0xf2c493424381b6) (w 0x104c0398772852f 0x25c4369847a863f 0x105c2fb43458dee 0x2040df44178e7a)) (q (w 0x251457e416382c6 0x134c1a086368837 0x10441a0c4870c1a 0x9c2228c44b13f2) (w 0x16c41c385d9165a 0x58a138ca7d087e 0xee4007446383d2 0x28bc44f447b876a))) (q (q (w 0x6b403b81528aef 0xf4c05440778362 0x54e0cc81488153 0x16bc2018abf05c9) (w 0x17be21c8a4a85cb 0xcea054c0a90655 0x1a94391432b86aa 0x194131c2630b5a)) (q (w 0x62432382790086 0x10c032843a8be7 0x6241c184f504f2 0x10e34086bf131a) (w 0x11b2032c4df110d 0x111c13cc41f012a 0x13c22982628877 0x253c35784f504f6))))) (q (q (q (q (w 0xc62131cb010d96 0x16ac38185d90da6 0x1464400815109ea 0x2c6c3c741518732) (w 0x137e2e1877e8633 0x13fc3bd82ed15f9 0xf341ed82170f0a 0x1e0c36985c30006)) (q (w 0x1e1428589468c63 0x170c00183cd0ab2 0x1e3c3cb86310ea6 0x48a318c3190f06) (w 0x15842fb80d9036a 0x1a9624785491722 0xe7c3248a6f0e91 0x15c429b85ab0ef2))) (q (q (w 0x1e2428583190f06 0x2a42ac85fb0d4a 0x1e543cb86310bfa 0x1b9c3be43198f1a) (w 0x1a4c18c86499356 0x1e5c31885fd0152 0x1bd43c743198f2a 0x102a18cc3190c63)) (q (w 0x53c46b440b8c92 0x6d43c2877b1482 0xd1c07c81c107e6 0x12c425b84d30c6e) (w 0x8220a7c5610ab2 0x2b426f82d3143a 0x104461a8b1908d2 0x14dc3c48779029e)))) (q (q (q (w 0x1584349840b086e 0x1e343c783190ab2 0x42ac40ad8f2e 0x1e3a056c0ad029f) (w 0x2b605687910b7e 0x6d61cc8a8115f9 0x1e3a169cbc708d1 0xf6c18cc77f0b86)) (q (w 0x102e58280a887e7 0xfce3c583f313e5 0x2a218cc3cd0631 0x93405444df954e) (w 0x1e4407f8834849b 0x27e04f81348c93 0x1412056c0fb0159 0xf3c3de46a58a4e))) (q (q (w 0x14d42858c0e8daf 0x2f741b48af88a6b 0x24cc054436985be 0x2b60568a248deb) (w 0x84e11c823f0425 0xa387c56102bd 0xfcc3c247239146 0x1de613f86948e8f)) (q (w 0x1aea3bec15b0f35 0x1aee12782ef0692 0x2a2247c48f0151 0x185405442fb85f6) (w 0x184e30980a88c2b 0x2a22fac5f50151 0xbfc05445f78bee 0x17c62f880a885ff)))))) (q (q (q (q (q (w 0xc122f5c5eb0151 0x177c24d43058bbe 0x182e30580a88937 0x2a2243c4870151) (w 0x177c24c448b8916 0x12762ef849c8933 0x2a224ac4950151 0x183405444938926)) (q (w 0x1dfe50b80a88c1b 0x193a2b3c5df0acd 0x177c562464f8bbe 0x1e6e3fa80a88f1b) (w 0x2a23e6ca870151 0x2aec05447f5960e 0x21262ef8a5e9003 0x2a208bc1170151))) (q (q (w 0x177c2cd485f9552 0x221e2ef8b088b37 0x13ea326c5df0c99 0x1d4405444fb8bbe) (w 0x22465c880a88ea3 0x2a238ac5df0e29 0xd0c05448979672 0x22fe54780a88687)) (q (w 0x2a22a4c5490151 0x23f405440418082 0x23f652b80a891af 0xa1a308c6110151) (w 0x86c05442878bbe 0x140628080a88437 0x2a2496ca6f0151 0x2f74054493392ea)))) (q (q (q (w 0x18862ef86209273 0x273a40ec5df1039 0x246c054493d8bbe 0x1cde39b80a89237) (w 0x2332226c44d0151 0x96c05445df8bbe 0x16062c080a884b7 0x2a211bc2370151)) (q (w 0x105c05440d181a2 0x114622880a8882f 0x2a208dc11b0151 0x256c05443418682) (w 0x28e05180a8919b 0x2a24a2cbbd0151 0x1a5c3b240a99112 0x2226488884c8d2f))) (q (q (w 0x301a4a3cbcf1149 0x7bc096495b86a2 0xdfc4e88642825b 0x26cc0c081a283df) (w 0x1ef41e788248303 0x25d65bf882492bb 0x1d824c1c1c90dad 0x65c37c49ab91f2)) (q (w 0x1e7c4d880370292 0xfe41e787bd0392 0x257237cc1c106e2 0x25724d7c1cf03ca) (w 0x14f43cf81d90386 0x70e3c089af105a 0x7740ecc9ab1059 0x7140ec41dd83c2))))) (q (q (q (q (w 0x77441286d70392 0x25720eec1c303b3 0x14f441681d303ce 0x1f7a4aec1dd0f3e) (w 0x58e0b184ed01d6 0xe40b18a691629 0x13b20b1c8310a82 0x58c328810d0322)) (q (w 0x2c520b1c8310a82 0x6460df80b300ce 0x58c4bacc3112e9 0x1e7c29e895d0ec2) (w 0x58e0e081c303ba 0x17e20e1c8f912e9 0x19c255818d162a 0x77604580b30322))) (q (q (w 0x12ac40b887b1025 0x70c0ee8033006e 0x1e7a0e1c1630382 0x20b20e1c1c303b2) (w 0xf3c41281e516fa 0x7660e1878102c6 0x7643de81cf1041 0x58c0e081c30f02)) (q (w 0x1ef40e988208387 0x70c3b081630382 0x79c41041d9879e 0x58c0e081d9104a) (w 0x20b20b1c1c30ec2 0x17045fe41c39306 0x15840e1879e83b3 0x2dcc05d41c38382)))) (q (q (q (w 0x7845a3882c83bb 0x70e3cf81c3104a 0x25d20a9c1530ab5 0x4fe0e0813f162a) (w 0x2dcc0c88c311049 0x54c09f80f1031a 0x70405980b900ce 0x1944618413f8386)) (q (w 0x3ac1fc87df104a 0x19c0e08197031a 0x2143ef41918386 0xa43ef40858102) (w 0x5220cbc05701ae 0x2d7461845f98382 0x70c5b98825102f 0x2ec0a981909043))) (q (q (w 0x54e2fc81c30382 0x54c0e180f11041 0x4fc2fc80eb010a 0x3742fb413f8386) (w 0x63432887de82a7 0x70458a814101d6 0x209440b81c300ce 0x4fc0e1806b06c2)) (q (w 0x2c40cb819c8323 0xd9c1b68b731362 0x2c609c81c30382 0x2c540cbc5611861) (w 0x64405888250382 0x7040598083027e 0x64405940b18322 0x2140cb413f8382))))))) (q (q (q (q (q (q (w 0x2c40a080eb027e 0x2092042c1c30382 0x2c40f8808503ba 0xaa042c1c10322) (w 0x3ac20887df00b2 0x704418819d01e6 0x76441a402b8386 0x26c44128c310bb2)) (q (w 0xae0e1802b0526 0x2c6412808b1861 0x204c0788bed076a 0x188a015c1c30056) (w 0x253c1e285f7096e 0x25dc316873912e2 0x142c26984d1003a 0x69c415834706ce))) (q (q (w 0x5a406e89b107f2 0x209407580d701be 0x15c3de8c310fbe 0x70441c802b0956) (w 0xe40e181631076 0x29c05580370066 0x1be4058402b810a 0x214055882d0056)) (q (w 0x70a015c1c316ba 0x1fa440940ab96ba 0x2c639e85f70652 0x149436a8b5b07c9) (w 0x2c432686371072 0x142c298882b1656 0x41c00e816100ce 0x4ec09b8111162a)))) (q (q (q (w 0x30c425581bf01f2 0xe444d884a9104a 0x58c41d81c11062 0xdc01980390386) (w 0x2ac416802b010a 0x4dc5e48b148163 0x70c0e084ab037e 0x2c401580850066)) (q (w 0x20b2015c0ab12ea 0x209416581e711f6 0x1b5a042c02b0ec2 0x1d8425e882d03a6) (w 0x20b2015c0850056 0xac3c08b47135e 0x201a042c8e30057 0x2ae41983d30b86))) (q (q (w 0xb4a058cb6310f9 0xdd43658073129e 0x1ef40558823010a 0x20ec415856103d6) (w 0xac285853d0a52 0x15640d284ff104a 0x20cc2df8834810b 0x4de2d586ae8157)) (q (w 0x2bfc411813b8566 0x201c04283d3042a 0x156428585370b86 0x7e44128bab1076) (w 0x20cc015883103fe 0x190a042c5610156 0x4fe1cc8b010b96 0x214442281210949))))) (q (q (q (q (w 0x58e0f38be682c3 0x1dba0c8c5c3113d 0x6440b181978b86 0x70e5a1800282c7) (w 0x7661a886870c55 0x7761b3836d0019 0x7ae3f881c90e21 0xb2e3f881d30021)) (q (w 0x2284169c3cd1621 0xf160f2853e86c3 0x1d1c1e28b4910b5 0x76e0ed87c8878b) (w 0x1eba1f2c1c906c1 0xf961f282d385a6 0x227c43081e10f59 0x12a635288b283c3))) (q (q (w 0x217c26f80d90a91 0x123c4d38a0a8957 0x183a268c5491122 0xa3c3f344df9282) (w 0x149623a88a4851f 0x21a229fc35107cd 0x6d22e5c9a11436 0x252429f41b58e92)) (q (w 0x15cc2df8ae48bf3 0x8cc116889d0aea 0x5f4570422d8462 0xd4426d85cc8463) (w 0x3e405781b88467 0x12f452440af80e6 0x2fc43f841b98eb2 0x15d648e80830ae7)))) (q (q (q (w 0x2cc4326caeb0005 0x43c4e3865181b6 0x49642b8124821f 0x11aa087c0db021e) (w 0x43e08784cd0ca2 0x1b8a328c5611239 0xc343c5c30896 0x30e423383d70d4b)) (q (w 0x36c09246d781b6 0x265400141258dae 0x49408983d70daf 0x17c0cf411381b6) (w 0x112c089412580aa 0x1be440f86a08df3 0x1cc53141138226 0x104c23b84690996))) (q (q (w 0x2472265c27d0892 0x27c429484330f4a 0xf2c26581c1052e 0x3e41e88907045a) (w 0x43e08984cd021e 0x43c24b84090841 0x44c26680db005e 0x89424e8932821f)) (q (w 0x43c1148227099a 0x8b406d8113005e 0xf441eb8a3a852f 0xbc0878297043a) (w 0x4a2017c0db0226 0xbc06d810f90ae 0xa5e44588ce8227 0x125e2e589a11079)))))) (q (q (q (q (q (w 0x132e44a85bf1125 0x11ac23386870dc9 0x44c26680db1216 0x24410d8a888b97) (w 0x4542e5899901b6 0x13c2372c113099a 0x256421c86890a22 0xb2c39b85a90362)) (q (w 0x87411387f10fde 0x2cc40488219044a 0x11dc07c86e51332 0x4542e584cd01b6) (w 0x13c611680730226 0x36c278804d0451 0x11ac08984cd022a 0x36c2f68113099a))) (q (q (w 0x17b2278c113005e 0x172e08980db005e 0x67a2f6c3d31331 0x1444573419f83ee) (w 0x13bc3f889590fc6 0x17b62f68acb0006 0x1fbc27782e10005 0x112c54442e18bda)) (q (w 0x13436445ed88ce 0x1440cf404d85c2 0xb86225846d00ae 0x258c17082cb0d91) (w 0x27bc2f642cb923a 0x172c08a82cb009a 0x12d406d881d01f2 0x1334278878d0962)))) (q (q (q (w 0x27bc544404d8226 0x10e41c886708597 0x16942d4838f0b56 0xedc607814b0fc6) (w 0x1fbc16589590a22 0x1b2410e8a850fe2 0x11dc07c8115176a 0x1e3425880db103a)) (q (w 0xb2e08984cd09e2 0xb2c170c90b0245 0x13408980db005e 0x194c1f780b88597) (w 0x48c0c280250052 0x1c045f840258382 0x45436487f103d6 0x1cc4a64025804a))) (q (q (w 0xf2421c846b0fc6 0x2564288821d0b52 0x1b243f887ef17e2 0x9407c8115176a) (w 0x1e34258804d0596 0x44c278881d099a 0x36c17080db005e 0x2abc0268113005e)) (q (w 0x28b408984cd009a 0x57a012c113099a 0x2802026c1c1024a 0x20c355844100aa) (w 0xf4c3f14055845a 0x704101871f0132 0x119c3f784390ac2 0x44c2668477145a))))) (q (q (q (q (w 0x1b24017812300e6 0x11ac06d80250052 0x1a82012c113099a 0x13bc0898025099a) (w 0x9608984cd004a 0x215c093402f87b2 0x13344cd86a48227 0x44c01280db023a)) (q (w 0x24ca017c02f01b6 0x127411382250452 0x43406d84470896 0x8b4012802f0222) (w 0x940de8468805f 0x4e0098025805e 0x279a017c025099d 0x105c0ce410d8ace))) (q (q (w 0x104422880f3033e 0x15c028810d14fa 0xf240fb83cb00b2 0x2342028c469045a) (w 0x144468410d879a 0x48c0128013079a 0x112c1e580050252 0x44e116853a80a3)) (q (w 0x68a08ec22d15ad 0x2272034c069151a 0x89a091c3670b86 0xc091810f022a) (w 0x43e02883cb079a 0x2852091c22d0821 0x8b42974125845a 0x67e1168a28824f)))) (q (q (q (w 0x32007c22d001d 0x8b4004400d845a 0x6f611685308013 0x27da0f5c22d0a81) (w 0x8b41fb4203845a 0xb8611686348597 0x2cca1f7c22d1399 0x8b450c43f7845a)) (q (w 0x105e11685368823 0x10da220c22d1265 0x8b43dd4437845a 0x1036116840c88a3) (w 0xda2236c22d08f5 0x8b40ee4369845a 0x3fe07f832a83bb 0x8b60e381051859))) (q (q (w 0x1154099897f0269 0x2f4c1cf80428657 0xf6c3e144558a32 0xdf61be84c088f7) (w 0x68224ec40310f1 0x20fa25ac1bd02d2 0x2bf441f44cd87a6 0xf3442a44cf87a6)) (q (w 0xf0e1e183ea89df 0x10044fa44f186a2 0xff43ab452f87fe 0x27e40de43fd87fe) (w 0x14c624784471202 0x279441f890d10d9 0xfec3b9807307a6 0x279443643fb87fe))))))))) (q (q (q (q (q (q (q (q (w 0x1f0c1e9883f07fa 0x74c2b0886e87ff 0x7041ff808d0ece 0x1bc4348898d07f6) (w 0x1f0c082851d0dee 0x12721fdc86b07b6 0x7441f584cf0566 0x1c0c36982170ece)) (q (w 0x20fc42a87c307fa 0x2414067817887ff 0x33e24785311416 0xf341e983ff10da) (w 0xc721fdc3fb07b6 0xff423d431d888e 0x1cbc34e831d10da 0x13341fd85670a5e))) (q (q (w 0xfee2e1880c863b 0x21c218ec871063a 0xffe1e983fd87f6 0xbbc2d285ab16c9) (w 0x18dc2fd860d0ace 0x99c46e82e088f7 0x18e42c9812308f6 0xc741a384010732)) (q (w 0xf3442a83ff107e 0x99e451828b10f2 0x99c43b835109dd 0x10fc4774267863a) (w 0x21c41fd82670b62 0x111c08b820284cf 0x16fc4384117891e 0xb32101c26710e6)))) (q (q (q (w 0x2e2412942678b66 0x2c343fa88b6859b 0xf5c1fe431d870e 0x6b2101c203104e) (w 0x239c0d743fb952e 0xffe24884d287fb 0x134a200c4850245 0x24c4dc447b8926)) (q (w 0x1276223877e8127 0x134a266c4890c05 0x28f40d644018802 0x2eb4022830c899f) (w 0xbf437e82c5067a 0x133a186c2030d22 0x278c3c144ef82b6 0x1c4c369838b07d6))) (q (q (w 0x1434246451d930e 0x1dda246c2030a1e 0x73c0e588a70ebe 0x2132297c7d71716) (w 0x218c41a88c712ca 0xa6446845379192 0x6c435b89a88a77 0x7a60f4852a8a83)) (q (w 0x109c26b86070e51 0x234c4bd8709130e 0x14ae10185110d12 0x17d22e5c8d71191) (w 0x15dc44145ed8bf6 0x1f3c2ae87ac8aef 0x227c46188a90fe6 0x2024440455d8406))))) (q (q (q (q (w 0x17d645084bf0c92 0x1f4445586a91405 0x117434a46039192 0x18d60c4831508bb) (w 0x1a0435487f70c06 0x2904127868912f6 0x1b2c41b87af1192 0xf7c3e881af11a6)) (q (w 0x1b2c41b860304fe 0x1f441ef81af11a6 0xa0c3318bc484ff 0x31c00c84530092) (w 0x2ad427a81890c8e 0x253c340897b035a 0x146436586cd11a6 0x31c55642838406))) (q (q (w 0x31e28c8ab509ea 0x253c34287490c69 0x31e28c80c70e06 0x61c27a80bf08b1) (w 0x1d24342894f0312 0x146406386470ea6 0xc5422e8646817f 0x1a24340897b0312)) (q (w 0x1f403d80bf035a 0x93c1e98003056a 0x9fc1418a41106e 0x1fdc46486a90a32) (w 0x22543d787d107be 0x228447c877080f7 0x1f444b481c9038a 0x22244b940bf8f5e)))) (q (q (q (w 0x1cc51c40c790c6 0x16a412f8469070a 0x5a40a58447017e 0x213417781710fa2) (w 0x159c5f2883502ea 0x1a044bd85f2830f 0x41437e84cf0d12 0x1dc423d839f110a)) (q (w 0x52c2938afb1192 0x5d442687d101ae 0x23445f288350f5e 0x240428588bd0b86) (w 0x5a40c380bf01be 0xf34431418782e2 0x228445687f70626 0x2f2c61f41c58406))) (q (q (w 0x24042858187038a 0x37c0a580bf11a2 0x5d442681710fa2 0x282c0b8c1690f5e) (w 0x1dc5284175892a 0x23dc40c40778406 0x71638e8590830f 0x17d2127c41913f9)) (q (w 0x1dc40e98a3f1196 0x14a423488a1011a 0xf6c3e884f9037a 0x160c45e42b5865e) (w 0x1dcc344872b0bd2 0x24c44504315858a 0x5d418a82ad03a6 0x1f44248888508ee)))))) (q (q (q (q (q (w 0x202218ac77107b6 0x1e440e58a650ab2 0x11dc3b88315110a 0x22141ed87d1020a) (w 0x240c3b941cb8922 0x72c27c82b5017e 0x124444280d508ee 0x2bec06d83db0fa2)) (q (w 0x2fe2ee8bcb02e2 0xbbc06dc3d31099 0x5d405f83d7106a 0x279418f8a2c817f) (w 0x23420e5c47702eb 0x73425140bf817e 0x282a15ac34f01f6 0x1ee205fc171017e))) (q (q (w 0x255a0b8c9cb12aa 0x234218ac36d06ce 0x7b4256431f87b6 0xe7e085847a83db) (w 0x23541624459910a 0xd5c179445d8a7e 0xc7c3e8839906af 0x232429e891a895b)) (q (w 0x255c4268131095a 0x2fc1af836307a2 0x218c0e0831f0fa2 0x15840fe877103fe) (w 0x4c41c8897286bf 0x14f43058a9d0ca6 0x7fc43181f90f22 0x2134098898e86c7)))) (q (q (q (w 0xd8c46483d3095b 0x20d40568b630006 0xc7c3e880bf06be 0x7fc43181f90f22) (w 0xd1c2b081fd0ee2 0xaec03c83fc86bf 0x4c41b1c3d70006 0xd1c1af837707a2)) (q (w 0x70418f87d1017e 0x1dc40ff886303f2 0xd8a1afc56103fa 0x1dc43c888c706ba) (w 0x2fc18f87d10262 0xd5c1cc85ca86c7 0x2fc426813106c6 0x7e40e0831f0fa2))) (q (q (w 0x7f43b881ff10c6 0xd5e1e8835f0ac2 0x218c3c8834f0161 0x2b40fe877103fe) (w 0x15840fc8357106a 0x23221afc31f0fa2 0x20d41af84ad1756 0x7fc3c8886306ae)) (q (w 0x1f4405f856103f2 0x305442641f9863e 0xff21abc7d1112a 0x1f4400182bb1082) (w 0x21340988a9a8577 0x7f4058877086bf 0x7fc431834f06be 0x2b42b081c10f22))))) (q (q (q (q (w 0x7e45f2883517a2 0x2c605f831f0fa2 0x53c4648a9501b5 0x263435f87af112a) (w 0x1ac40d6868912f6 0xc7c3e880bf0162 0x4b20fccb4711a2 0x36c28c82ef1566)) (q (w 0x221407c88951192 0x1ebc468814f020a 0x1f440fc80bf0162 0x22ac1ab40db863e) (w 0xc7c1e588631192 0x36c41a83d1017e 0x2740c4412d8162 0x23e442082f2813b))) (q (q (w 0xedc28f80fd0f22 0xf2c43188ab0fa2 0x1ac444a8b1308fa 0x36c41a80bf0fa2) (w 0xfda07ec31f0162 0x221400580e50a72 0x4b406d883501fa 0xa0c29b40db8ab2)) (q (w 0x1aa41eb807b04fe 0x1ebc44a87f71192 0x249c43187d10d62 0x2fc28588d10002) (w 0x1ee058831f0ab2 0x20d41a3810507f5 0x11a2072cb030c6e 0x1d4c22f869114ea)))) (q (q (q (w 0x17ec30686450a96 0x225446486a901ca 0x3f628586b10f5e 0x39415d83d31111) (w 0x23e446b860b068e 0x249c358807b01fa 0x36c2ac845910c6 0x2fc18f87d10162)) (q (w 0xf4c063407b897a 0x1ac446883d7106a 0x1f4403d810d0f22 0x1ee18f80b1017e) (w 0x142c288811b1191 0x303c33040b1912a 0x1bd4187824b08ee 0x9cc17383e707d6))) (q (q (w 0x255c5d6858510c6 0x235c31f834706e2 0x41445687f704b6 0x234c365868b0cd2) (w 0x88429540c78dfa 0x1b7c39087330b5a 0x2324525844f062e 0x202426c84d7018e)) (q (w 0x25ec38480b10aae 0x1bf434488d3131a 0x22144508895115a 0x255a058c2030c4a) (w 0xdc40a48939006e 0x1ebc1b88a3101d6 0x72443187910ee2 0x7040ea81cf03a6))))))) (q (q (q (q (q (q (w 0x228405f80bd0162 0x1f445f2883500f6 0xdc0a440c7863e 0x2da206dc1f701d6) (w 0x261c28588c9077a 0x1bf446987090aae 0x16d43d7877103a6 0x150c06b814281cb)) (q (w 0xbec19686130c2a 0x39406d846d12ae 0x16d43d781f701d6 0x1ec45080c7179a) (w 0x2f9441a80bf112a 0x36e18f87d1110a 0x50c1fc80d70519 0x7dc07580db0772))) (q (q (w 0x31c5e685b50f5e 0x2fc44a807b1142 0x1f444428be5106a 0xc4424640db863e) (w 0x1c243168557130e 0x1a2c469842511d2 0x39637e8a670b0a 0xe425b81eb0c45)) (q (w 0x37406f80bb0bee 0xb5c03581a7033a 0x11b407281d30ee2 0xd1c1b68367062a) (w 0x231c45681f701b6 0x2f342da87af01d6 0x225403d88a1018e 0x22145f28835017e)))) (q (q (q (w 0x39206dc31f0fa2 0x22b443188b103aa 0x39206ec8c7106a 0x36c3c881cf06aa) (w 0x31c4638bcd01ba 0x2fc44a88ad110a 0x1ec450831f0fa2 0x1232063cbe5106a)) (q (w 0x155c4c383110852 0x23a4384862d0c5e 0x6b452d868b11a6 0x3f607c84d281b7) (w 0x228446380db0926 0x22b405f889500f6 0x2f9441a831f0fa2 0x3f40d6412d818e))) (q (q (w 0x7de08584d28313 0x4b41aa81f98f22 0x231c0638493106a 0xe7c063412d97ca) (w 0xc7c3e881cf0f22 0x4b6096807b1142 0x1ec09681f711bd 0x13d2096c0c70926)) (q (w 0x1a24241898d089e 0x13a428881ad076e 0x1e4446481cf09c6 0x3e406c810b0dea) (w 0x225445680bd09a6 0x1ec450831f0fa2 0x2fc0638493097e 0x25cc43140d9825a))))) (q (q (q (q (w 0x23240208391077a 0x1c242ab89870a16 0x6b42eb88d30f5e 0x3640fc81cf01f6) (w 0x20d40638493025a 0x1f4405f889517ca 0x31e03d88a1063e 0x198a06cc49301c5)) (q (w 0x80c36c412d8406 0x7e6101840483ef 0x25f20fec2030dbd 0x80c32c41ff8406) (w 0x96e10183168443 0x1f6213fc2030ad1 0x80c00f428d8406 0xaee101858c803f))) (q (q (w 0x83a17dc2031515 0x80c0c5420f8406 0xc3e10187288317 0x572064c2030191) (w 0x80c060415d8406 0xc5610186e08183 0x1fa18bc20314a1 0x80c189407f8406)) (q (w 0x84e10182128627 0x6ba101c2030655 0x26ec001432b91a6 0xd5e0488706865b) (w 0x9021b1c1a90745 0x6a419142418306 0x14600580508647 0x196a0edc36303b5)))) (q (q (q (w 0x1bac61f436380ae 0x1eb21bbc14d072e 0xddc46c439f8b86 0x249c5f3864d073e) (w 0x94c3ba43778006 0xacc15c84510eda 0x4dc2d3439f800a 0xe7c46c85c31186)) (q (w 0x344001806107a2 0xddc29485330aea 0x11a40398091087a 0xf2c005800514f6) (w 0x122c3bf83d907a2 0x1124283850b0a12 0x196c04888d080c3 0x2a7a030c36300c2))) (q (q (w 0x18603080918ace 0x4de082896d0df9 0xdde3ae895f0fa9 0x51c0ee8b9f11a1) (w 0x7045fa857503c6 0x10cc57a80610252 0x23c00284210016 0x29220eec65b0106)) (q (w 0x77207bc1c101ee 0x102421980f716ea 0x4a40e080830842 0x23c03080050016) (w 0x2dd207bc3890cb6 0x1b9c0de41dd8382 0x23c04189630a0e 0x3de22480f70cb6)))))) (q (q (q (q (q (w 0x3dc2af85290371 0x196c04780830382 0x2bac3b980aa81ef 0xe242098477003a) (w 0x196c039808f01ee 0x6e60308bf50006 0x26f41c7819b0289 0x17c41fa820907ba)) (q (w 0x6e42ed8a9f070e 0x12642b083890862 0x1640418bf50892 0x1bbc29184110a52) (w 0x184002800b0252 0x1124284865b011e 0x1124377841113f2 0x1124048877e8107))) (q (q (w 0x25dc26288188123 0x104c57a86331072 0x193400e846702ea 0x141c2858a9f0bd6) (w 0x2c49e850908ee 0x23c07b80830122 0x11240308bf50cb6 0x5d44164005800a)) (q (w 0x142423b864d000a 0x3dc0418091003a 0x184224865b011e 0x2c72002c36317ea) (w 0x1410e80050d3e 0x8840ff4061930a 0x20e19c85ff05e2 0x23e23d81f312b1)))) (q (q (q (w 0x74c3bb806d016d 0x24632e87d7114e 0xb8c1688b111191 0x13ec26940b790d2) (w 0x3ac23689b3033a 0x2ec044803712b2 0x23c0e080b70122 0x19740ea886900da)) (q (w 0x74c3bb81cf0f2e 0x23e3eb8b47114e 0x354091841d12b1 0x15944ac409181e6) (w 0x13b40a08123004e 0x197426a84d30122 0x9e25e808f0382 0x30440ea875f114d))) (q (q (w 0x1e5c3eb802710d2 0x12f445340278a5e 0x1ddc0e881d310d2 0x1f5c2978797004e) (w 0x16c42618270804f 0x2461a88aaa811f 0x1e2205bcbd10f2d 0x1e4205dc7970efa)) (q (w 0x7540e688a116ba 0x218c3e888ab055a 0x255c2cc812281ab 0x1c1a07bc63f0c2e) (w 0x50c0a380eb0066 0x34c1f4412983ea 0xd3c07d835e81a7 0x5d602385a0828b))))) (q (q (q (q (w 0x97c1f880f70c6d 0x4a207bc5670b6e 0x1b0c33681ad01f2 0x232413680f7070a) (w 0x213417783991112 0x5143c885670262 0xf7c19788b1068e 0xfc24487068337)) (q (w 0x1fc40884d30246 0x3e408088491376 0x1bf40d6801904fa 0x27fc361866d035e) (w 0x4c442687f70336 0xafc3b8809b0532 0xc35e86cb07ce 0x1b0c33681af053e))) (q (q (w 0x4c442680d313fe 0xb2403a818a8033 0xd341a480190cbe 0x6bc0d683e7053e) (w 0x1b0c35e866d0d96 0x1fdc45689ff01a6 0x1dc200cc131109a 0x62c01f80750252)) (q (w 0x1fdc0d781ad01f2 0x1e4407b88d0807f 0xfc34486bf070a 0xd1c1a688b10cbe) (w 0xbbc19787f7115a 0xe4c0a287910262 0x23241ef8889072a 0xfe42680190732)))) (q (q (q (w 0x1d61ce82810c8d 0x10ac00a850f0181 0x250c09a81330aae 0x296c02286b90cfa) (w 0x3ec0e7803b0672 0x540ac82028077 0x4d40d689250aae 0x73c33e866d1286)) (q (w 0x1784526401581f6 0x7e417a81590a1e 0x19d433b86ad0442 0x5c06184af01d2) (w 0x73c09a8133085e 0x20c06440178622 0x56400d850f0852 0x1c4c0d689250aae))) (q (q (w 0x5c33c867f11a6 0x1b14317833b0622 0xec00a87410d72 0x5627581cf01f6) (w 0x2e2400bc44700c1 0x153c1ed89788037 0xf3c326403b8256 0x21840e7803b008b)) (q (w 0xec00185c303ca 0x1161e680448077 0x170c02281d30edd 0xa022c3cd0006) (w 0x247203fc37f0542 0x65c001408387b6 0x20e2a780450106 0x20c0f389dd10c1)))))))) (q (q (q (q (q (q (w 0x20e2a78045123a 0x21a204dc10703d1 0x69a060c7d703aa 0xa22061c06b0782) (w 0x144437940e9916e 0xe0c4a9892081ef 0x4a65138002820f 0x296a095c57b0bc9)) (q (w 0xbbc1aa813381f6 0x27fc494853e832f 0x6e613380028337 0x73e42c815b1079) (w 0x74608a803303e1 0xc620f8c49117bd 0x64400141f58076 0xfe45188b9883f3))) (q (q (w 0x99e1e681f88407 0x76a0fac75f03ea 0xf3c0e081f50ac2 0x76c5a381e283b7) (w 0x14411241db879e 0xdb44d28147022a 0x78e0e081db006e 0xfe4029813d0171)) (q (w 0x3ac061800e83eb 0x9c620c81228187 0x1b6c26a81a300da 0x14c0fa80f30272) (w 0xef41fc83670186 0xd9c03588048187 0x2012144c3f90346 0x9a156c3b50772)))) (q (q (q (w 0xafe36d80570216 0xafc03589b303e9 0xfe41448367100a 0x76c0f180c3055a) (w 0x15c0fa42898382 0x1ac0d181811366 0xfe41b389fb00af 0xee402b418194b2)) (q (w 0x1444101836706de 0x76c5a382890302 0x15e28581e30382 0x69a0c0cc0b044d) (w 0x1da405741a78fd6 0x29c0c6814101f2 0x22dc33984ab034e 0xd9c1a383cb0302))) (q (q (w 0x29e0b6816907f2 0xf340878a210cc9 0x5a40ed8367116e 0x29fc11340af82da) (w 0x5a40b680a7015e 0x142c0f183cb0056 0x76c0e083f900ae 0x2be5088122814f)) (q (w 0x7ec03680f30272 0x76c1fc80a70346 0x1a52053c50b0382 0xd2c1a985c904f6) (w 0xdfc31686290c86 0x26dc33787390e92 0x2e1c38a89d90e62 0x11dc310863705de))))) (q (q (q (q (w 0x18dc2aa88868273 0x22720d1c3bd031b 0x1c5431485e50af2 0x23a41bc81a3170e) (w 0x14140a589ff0d82 0x8342a983ed0272 0xdbc28d84ab05de 0xab445b86730012)) (q (w 0xed41dc811d08da 0x15c0538391077a 0x2d1c1e5802b0a16 0xf3403f405783c6) (w 0x6ac17e866f067a 0x1fe36a8b850ea6 0x306a053c3710319 0x1fc5c3411d8542))) (q (q (w 0x19cc25582ef014e 0xee45b382ad116e 0x76c1c883bd076a 0x15c0f183cb0056) (w 0xf3445b80e680ff 0x1fc1fc836703c6 0x2ca2053c1db0382 0x4e611380330302)) (q (w 0x1ac09c816d0325 0x1fc1fc81db014e 0x2d4425a40a78382 0x1fc053810b01d6) (w 0x134a03fc1c103b6 0x3c0358bed01be 0xf2053c10b01d6 0x7ac03685430db6)))) (q (q (q (w 0x135427684b10246 0x22da01ec05309a6 0x7d43a886db0f0e 0x134c24d89e10186) (w 0xdc401e80f3027a 0xfe41b380a71036 0xd9c053810f0796 0x7040ed8b4707f2)) (q (w 0xa01ec07f03c6 0x19b40d983cd054a 0x27fc17786c31312 0x9445f405382b6) (w 0x22dc1e580f900a6 0x17b42cb40538ce6 0x253c337874913fe 0x56c45b8c0d0e06))) (q (q (w 0xdbc0298ab30ce6 0x11b452c873d055a 0xef41da83b916ce 0x15c03f803d0722) (w 0x78c5a383cb0056 0x45425d403d8792 0x3c4085814280a7 0x19c482819c80af)) (q (w 0x3c402980570452 0x1704515405386ce 0x7040ed805300af 0x14e01e82d10006) (w 0xc02983b500ad 0xdba01ec03d05a2 0x14e3d58b210392 0x15e5a381c904cd)))))) (q (q (q (q (q (w 0xc2e08a990f5d 0x14c16b8057079a 0x2d1c01e81db0402 0x170454c87d080af) (w 0x15c16b83cd0006 0x2d1c0ed820100a6 0x3bc39e4057807a 0x1fe57681490c22)) (q (w 0x2c5a053c5670e99 0x30e5a3803d07ca 0xf341e480a7078d 0x29e02b803d0186) (w 0x29c14982d70bb1 0x72416940a780ae 0xd840538b17007a 0x15a053cb47014e))) (q (q (w 0x3be06182e316c2 0xf1c01b836d00fd 0x29c1e480ef00a6 0x76c1e581c100ae) (w 0x10d201ecb47007a 0x8ac19483270c6e 0x76c1b382e307f2 0xf6061803d0382)) (q (w 0xf40228b4703f1 0x45401a403d879a 0x14e2e18c1a806b 0x276202bc49302a5) (w 0xf203fc4f31572 0x20a4180403d879e 0x10744e140a7867e 0x1b403581230012)))) (q (q (q (w 0xcc60580b28013 0xf40e086510382 0x15840c240b38126 0xf40e080b30187) (w 0x70406140b38126 0xd2061c093007a 0xd62ad84170332 0x51c0a080f30011)) (q (w 0xd448e803303a2 0x70405980c3022a 0x7043878093007a 0x227a004c093007a) (w 0x5a4281403597de 0x2d142b940938922 0xf40af80090126 0x2400285728127))) (q (q (w 0x13b40de40b3807a 0x24c059810b01d6 0xf448e815f030a 0x5a425480268127) (w 0x614005810b0922 0x229a013c03d02be 0x2fcc09140b38182 0x16c22280f30183)) (q (w 0x15cc2998067009a 0x240e080270166 0xf448e815f030a 0x14b406040278126) (w 0x704033805b088a 0xf448e815f030a 0x6f401c8c28809b 0x68418d817a8167))))) (q (q (q (q (w 0x3ac24880e30166 0x240e0804d0ae6 0xf448e815f030a 0x5a42b9404d8c7a) (w 0x24c013804d02da 0x9e004803d02be 0x23e43ac404d83ba 0x9c026803d174e)) (q (w 0x13608c83fe804f 0x443a38ac703d9 0x1fc43f381e703ca 0x2d1c0268009007a) (w 0x276a049c005004e 0x24c0b98165051e 0xf4013804d168e 0x242409140278012))) (q (q (w 0xf453683c4809b 0x7b4013817f01be 0xf41e2811103be 0x6fc02f8468804f) (w 0x4440ef80270102 0x9e01e81c1078a 0x1d1a02fc3db03f1 0x17c01e81110076)) (q (w 0x7a41ed86d68103 0x24045808108c6 0xf40b14027804e 0x2d1c01383db0006) (w 0x121c30685f6804f 0x4e0098a108103 0x24e01e81c10ca1 0x354059c2170005)))) (q (q (q (w 0xd404985bf0b86 0x9e01e8027168e 0x24e00183d70055 0x362060c4090ae1) (w 0x15cc17f816701d6 0x57c0c280270012 0x15d403140c3807a 0x9c0b5800b0012)) (q (w 0x24740af80c300ce 0xeac0ce400b807a 0x1f6c006406381e2 0x19c031826900b2) (w 0x57c061816b123a 0x704013803d030a 0x3cc138805480b3 0x341d7819d00d2))) (q (q (w 0x164005805b0fb6 0x30c0b5806700c6 0x57c0c280270382 0xe3a005c03d123a) (w 0x5ac13483d1060a 0x1ac1d7864b0ae6 0x9c00481c1045e 0xf448e815f030a)) (w 0xb8016 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16980386013),(1,1425454),(2,1794187),(4,14429511713),(5,1008924525642104865),(7,98967590600851),(8,657604719695413264),(9,1761481),(10,164713282907300581937537245383196120678425),(11,14765744262),(12,39881261899389527615105454636196429855),(13,1802459),(14,14362787926),(15,2332729673507802052770283804442656),(17,16711606407),(18,1728663),(19,14429929505),(21,12214255649),(22,837755300987322429),(23,14430027927),(24,517286689366230118061172669833153459150879),(26,1008911880251293729),(29,6509830169),(30,14429986849),(31,39881261899389527615105452986928988191),(32,1139547609687883890),(33,69287875487295499042946359508211023889),(34,106112536551457),(38,14228717710),(40,869281600038428811),(41,1581159),(43,1098996516981465202),(46,15167873163),(47,15033688160),(48,120960977551494),(49,56523960509000859153277068),(50,12618117929805699014681),(55,15839125643),(58,114859537981668596111482906),(59,47521929330456864863798118352574136337),(61,131956496031856),(63,309521584070553929409513275418),(64,1121514519010885746),(65,9664471073),(66,123707273224246),(67,6494042131851751071879),(71,16174915770),(72,7626953570371634206016490975977494),(73,3624255521),(75,11879440430),(77,5866771764703640297614),(78,5760432126539998129641394700165135),(79,693273020434023940974270619663),(81,968379482598424640),(83,3772978850558844670281758849253512),(84,136901345615986),(85,16107618358),(86,1013393482733314071),(87,118211728736406),(88,2776769485512112659190157602347036366623424530),(89,16174424110),(90,16107700288),(91,1135030811692597272),(93,6369300603218489616740098515394584),(95,131956093378672),(96,136355617013973),(98,309512515282083774287235506198),(99,1080944732324888602),(100,34456525915544701768908806),(101,2028471242300489109506482273075206),(103,986406528377667698),(104,986393881107906624),(105,284745856294081232413839851546),(106,1080969474289303585),(109,1349350269887736214376938461898709597021224982),(110,2765619107595204950145381918234197714673066010),(112,14429872275),(114,1349350269887736214376939605601358411091664922),(115,124259512303790),(116,111062755410088),(118,1139547061341454524),(123,309519770017737215563647942678),(126,14430126103),(127,11437526309087280939033),(131,284754017687187867269845041178),(134,1966273),(137,15101132957),(139,139102919516274),(141,139104932823154),(142,12952363047),(143,940929337986776363627123548186),(144,9150449853955188408377),(145,14228750536),(146,123709488201878),(147,139103053766856),(148,16174653486),(149,111829918476949987696984103),(150,1823976541990764550),(152,8855419042361449373723),(153,16926990841650492131721241),(155,26297162157928485549760538),(157,71635385522569407101362208),(159,940931148534666677368243314720),(162,39881261899389527615105451885873848345),(167,2072801),(168,596724881225056973188738842653),(174,14942272559708702466054),(175,1008911880251736097),(176,41210611604508806885528399841291878432),(177,1008911879311319073),(183,542278794823679445675146977338),(184,29318849468124207614500886),(186,30225064158939170161885199),(187,13490045063),(190,3383607),(194,1008911880251703329),(195,10588976087196683132960),(196,10552505999532616835098),(197,14351814606019314769930),(199,10588822942266880737311),(200,15033172015),(202,8892344074953620176926),(203,299616248301339463385859964953),(205,299616248522722925113529073690),(207,136905574187208),(210,15101075613),(218,1020159315623764066093530308640),(220,132504708554798),(222,121510733349021),(225,132506319167534),(226,15053047625036465766440),(229,8080624211638605840415),(231,8043645209524696244251),(235,856689871660317657048476237834),(236,36574286156377732552253472),(240,1008911880117076001),(245,139103053611165),(247,37783211994004011390222378),(248,120410952933523),(249,14429634695),(251,1787984033285242952),(254,1824012830304206920),(255,1747451636638908488),(258,111612644769846),(259,15101075601),(263,14942074387581001416719),(265,255045873415242229076319330314),(266,136905372541104),(267,16174669969),(268,94018043199622),(269,9150670508343744839794),(270,124804368777350),(272,1751918947952836614),(273,14905419600110310195234),(274,92918531571846),(276,99515601338502),(278,26296534919090934823247901),(280,15237528551280588808230),(281,36574175444400187866800160),(282,23757373539),(283,1139527816330846322),(286,5608057922228349820951),(288,981886975428763675),(289,14698078355),(290,2535585955985303143781221217329166),(291,963870386419859479),(294,1032479775902164654429017956383),(295,968389382095708307),(297,100614307520609),(298,136905372278937),(299,6826056503580221866120),(300,16980517033),(301,63140865398124028221031242144504447048),(302,8597011493599088656532),(305,170159794518617228824233075964402372706330),(306,1342104577746755594),(307,15033966688),(310,15168037003),(311,139104932987093),(312,118211728736455),(315,284755831075894770665110487071),(316,118211057410183),(318,14362820694),(319,36272091640008665385730100),(320,1414190210337841178),(321,436943330585774325228765961568513371095055),(322,1139543212044009646),(323,76473708761177622731669619),(325,16980582641),(326,14942272545964605792262),(328,9150422813657874776121),(330,132506990272657),(331,9298276029016866521177),(340,139104395583659),(341,8338914715200107380897),(344,1139543211641413789),(346,37783174906860529969782809),(349,299613227610234533879222730786),(350,9597493264),(352,123616834470152191827386402),(354,10551929453568162258958),(355,79172421034033),(356,2271877479334687806636249575604240),(357,995413728840712327),(358,120408805154913),(365,4442323119933164259420824033566753),(366,65892286903110273748820000),(367,139104932995265),(368,98967590625448),(370,9335137989766394790032),(374,864777999537676319),(377,1499182),(380,3514711),(381,4132561611054912176172),(382,3547447),(383,842271545871089778),(385,8892109854235006476430),(387,623987672086631186031477907488),(388,14631231578),(390,71946777681972486200700469567958466566),(391,940872213068901049325681541192),(393,47688082829932397421023843468236267546),(394,15052993577442018517068),(395,1747451637511389201),(398,9187564041025680236658),(399,1966239),(401,981886983817388059),(402,9187523489386238115992),(405,1860004240370647054),(406,14429511726),(410,931043344219167655751412285492),(416,1121514519010951282),(417,1017931727581429874),(418,849264650346164774728439889952),(427,8855225365589321105520),(431,39881261899389527615064919489227513878),(436,1121528812058190005),(442,309512515282083774287235506190),(443,41210611604507597074156980532410581022),(446,767549120744280908782603853851),(451,16174891181),(453,309514329630174497402702397472),(467,1134992874849968189),(468,2515266397298923014271456770277404),(472,1139535512979595432),(475,27808651527870649867649046),(477,124528251295933721028591641),(481,11807055750375351451680),(497,9150404801458388541468),(503,986399382491603098),(504,16980222122),(505,1008889883777048600),(509,19647258430245742634549270),(510,19647110820264355939172366),(512,986406529585971350),(513,16980517040),(517,1139547610090487922),(518,136905372647629),(519,2398324453952106733582),(520,123709890977992),(523,123709890822301),(525,13023964301730452537376),(539,15101288648),(541,120410953080967),(544,8043744285425212391538),(545,132506319544525),(550,120960977657970),(552,1121528812595151024),(554,567627212692017488465955875684262024028177),(558,299607786041985620508739362830),(560,15168282794),(562,11806208971389213605905),(570,9298276025712023183453),(579,118211795902578),(582,2515308503280075556285756197109812),(583,120410953375858),(585,118211661160562),(586,120410684416114),(587,1135012671697158205),(590,120410952908914),(592,284752808613717738307371589654),(593,309519768837001462063827255318),(594,36574286124867380379582496),(606,15101075609),(608,11437373169657520209951),(613,16107913306),(614,64987621918987124745617555),(616,986406528108871734),(623,2535600816705977789725482202652727),(630,7416298266895443984529),(631,27505276271257128777539606),(632,96723400707105666021908512),(638,7896102763995906252934),(639,1116998272919207993),(640,990912328974811250),(654,30908242676918713102727459530913218592),(658,9298276029017134923869),(664,120410952933490),(666,4650049758758457268843672161872494016852082710),(669,1966127),(671,11806461178467179749408),(672,160949132097927575430135726094),(674,1008927827197239452),(675,14362951880),(676,120410952876146),(678,76170591763467142023053466),(686,76170591488721169762705458),(689,16107421726),(690,118211795427475),(691,1859699),(693,206716307021912),(696,136355617013960),(697,67706930159792552986853409),(699,1008923974476546137),(704,309519467786282299260091490318),(706,26296202859679909463449626),(715,14020088509750865256508),(717,9298280541412453318771),(718,136355079848104),(720,30225064158939170161885194),(732,58034269161203918065491990),(733,136905372278929),(734,1135039062661095571),(738,16175087821),(742,4464621020978478514208),(745,86446239720617418101612566),(751,777502511240898437642916806682),(755,34758831188952601950732314),(757,134705409843314),(759,12766061198457352970266),(763,134154512908402),(764,299610809352780439751368302624),(771,13724918087124272185396),(772,132506319282349),(774,136905641074802),(775,916113412467674390415538610231),(776,1139528917520367730),(777,139104664068210),(780,2398324453952576544793),(782,13288988817),(783,8264979100320718872634),(792,12282167320),(807,9335169523761758765171),(811,12618469225971206258775),(815,14315123789751604543522),(816,2312442300355490579888528234397714),(818,1017924578943811722),(819,15089887040847405711394),(820,3449143),(821,3481903),(822,3514655),(823,3547451),(824,37782916774058281973399612),(825,837768498281513018),(829,3449113),(833,9150449852302700060736),(834,3547421),(835,111610229211183),(839,9150593972441799458873),(840,3547423),(841,1761415),(842,33853944681719847509622818),(843,9150449851753615007760),(844,596758430023459518457370312736),(845,9298140884736309698590),(846,3514715),(851,3383599),(855,37782916774043986778521632),(857,36573843362462369485094944),(861,52174531559270023069093006316749070382),(862,3383611),(863,3416379),(867,9150404784419448447030),(868,711649014735487006),(873,3547457),(878,11584821018158558404634),(881,80273610948710),(883,14430052491),(884,14362001441),(885,86742825904327641916506138),(886,12618090910408166268998),(890,1139547609016713330),(893,36574286124867380446691360),(894,10551929453568162258970),(907,13557424267),(911,27506087995559712257204238),(913,136905372278830),(914,37782289463144991374442527),(915,8043744286519219970071),(917,3416435),(918,544759813427198308464242081834),(927,8043645190834743615543),(930,9150593984536695742522),(933,4464548965583463874585),(938,37783211921946417352228890),(942,9150449851754554531870),(953,26297162157928485549760526),(956,33853944681719847845167138),(958,94905288935630121780789279),(969,1008893188150968353),(973,124259109585010),(974,11806479223652350337056),(980,4543710409148386094868209466605594),(984,309520072249192106574746091552),(998,118209782112370),(1001,1013431425616298014),(1007,819735405792378934),(1009,837749804301860922),(1011,864771402066083904),(1015,981864992377716826),(1016,1008886590141939808),(1020,123617277192009961460531234),(1021,623979813995205886171513348118),(1022,42920261207088902091038742),(1024,986399381619105906),(1029,122105197422654854925770786),(1031,8043618185727237677083),(1033,819754099772031030),(1034,132506990256273),(1036,12987052816778924843040),(1037,837771247731761298),(1060,119861197480051),(1063,9298167939323516395550),(1067,1237127),(1074,131956428505135),(1082,136351186878518),(1086,1531950),(1087,16643981359),(1088,542278793642921171429886263318),(1099,1139547610761625714),(1102,98967590600806),(1111,1080980472493310064),(1117,9150566931049000927325),(1122,9150296712869919252510),(1126,118211795402866),(1128,1966254),(1129,3383583),(1131,139104932528242),(1132,12482723887),(1133,1117015863091576921),(1134,136903493353653),(1136,10551947470165694996502),(1138,1135044011469906035),(1140,3449209),(1141,711654509541597217),(1142,72846488039983529633185824),(1144,8264979067335235330075),(1145,118211594346675),(1146,981886980193509403),(1147,2892063),(1148,15100747921),(1149,15100797081),(1150,1032495794575179479632694444058),(1151,113643491624268673533354039),(1156,1679502),(1157,14429593735),(1158,86441553801713007995387935),(1159,708131022280062442320593084447),(1160,8855301932278463569979),(1161,5239285192883954139162),(1162,309521584070535900715809177632),(1163,118210788794503),(1164,10551947470165694996494),(1166,1008911880251637793),(1167,11437526296992653131814),(1169,74960116241692341310070841),(1173,309514328670813196232205615135),(1174,1022612221130992629449635618845),(1175,16980517096),(1178,139104396001482),(1179,19647258394216945615552526),(1181,1589839395187032124),(1183,7859141725703172726934),(1185,3514721),(1186,121510330515570),(1187,9150593986731289845789),(1189,309521584070549411513952895005),(1191,3383643),(1192,240188176272918688670088126495),(1194,2580767),(1196,1134987379708313724),(1197,309521584070553915114050027549),(1200,19647073926779507122053142),(1202,96718677800160054364004384),(1203,1292563883072208918),(1205,3449175),(1207,26599578080260235488083990),(1208,3383639),(1209,2398346975798534291481),(1211,9150593984536427307062),(1213,3416445),(1216,29319845722916825407553568),(1219,12987070831177367224352),(1221,284753715345052498618726211606),(1222,3416411),(1224,14430052494),(1225,7932964726946336424000),(1227,9597673518),(1230,981847947531182163),(1231,105562713940032),(1233,837755299443515453),(1234,64986551913254707258335368),(1236,19647110820264355939139598),(1238,7896107292886918439060),(1242,16174678121),(1243,3383667),(1245,14429839495),(1247,37783211994006760236449824),(1248,37783211921949166198521888),(1250,708177872841491411418101317646),(1257,9298275992726473170974),(1258,16175169585),(1259,132506721984687),(1260,13651153631026661179442),(1262,1302631),(1266,1794190),(1268,139104396001450),(1269,1666466560019808306),(1276,14430060745),(1277,981883686357368922),(1279,11585073225236054728730),(1282,139104395583661),(1283,16980386011),(1284,72846488039968136470396960),(1285,14698561690),(1286,80274080784414),(1287,9298122867041077305433),(1289,55616380669045303061651592),(1295,16912449649),(1297,10551947455322220896270),(1299,16174669997),(1302,1794246),(1305,2312442301262406305528384630046738),(1311,26296202859679909463449614),(1313,27808651491856696322809878),(1314,37783396492986989851140125),(1315,10551803340134145040406),(1317,12765709902292852490266),(1319,1562812850090295378),(1321,16980394189),(1322,15167995979),(1325,16926990841650492131721238),(1326,14362935371),(1331,26599578080272879938953242),(1336,11585046203638290464813),(1339,309517654397557380915957006361),(1340,34760011924705551143452694),(1342,16174915754),(1345,12765561280205473407007),(1348,131951194357894),(1354,940939013525403965817992208413),(1360,9298140900131283918875),(1361,13651113095330674655303),(1366,4021727996733640753158),(1368,120960977551387),(1369,14429634643),(1374,29319845722916825407553565),(1376,11806208973588706598929),(1377,11806353092076122865689),(1384,132506721984657),(1385,15168397482),(1388,11409399883),(1389,37783211944481459865616416),(1391,1139543211306008777),(1392,11437499272096421175334),(1393,63475173277808086433841299),(1397,10603585566),(1400,1008906378531954727),(1402,128107467563142),(1403,68006689561794613394997280),(1405,14698274961),(1406,11806479192865622130720),(1407,136905372827849),(1408,11806479192865622065184),(1415,12617969311018801094687),(1417,1843293),(1419,12953305118),(1426,7896044216647773003834),(1427,120410079993883),(1430,129755929518255),(1431,1679558),(1438,1135028616763613340),(1439,7933045807684426907800),(1440,8892141388779454971934),(1443,1843233),(1445,8892141388778314014750),(1449,1139547610761617589),(1452,139104597450940),(1455,139104060145757),(1457,2398328957001978265617),(1461,139102986543292),(1463,12214255663),(1464,12953501750),(1468,9187293788211378331784),(1469,13490184327),(1470,123709823377553),(1472,16107651130),(1473,139103321694361),(1474,309521584070553912365539541018),(1475,1116991675178483832),(1476,1794183),(1478,134704604553366),(1479,6715326496793754263686),(1481,10552181674940316254239),(1482,3039519),(1483,132506721984681),(1485,14698594504),(1486,11437499272096421175318),(1488,15100797085),(1490,136905372475561),(1494,11437373169657520111647),(1495,981870487519322139),(1496,11843201538727830872090),(1497,11806208974138932191257),(1499,16107962464),(1501,711652310853885985),(1503,2892057),(1504,14697603155),(1509,1794063),(1510,9150666047630171045977),(1512,15100780697),(1513,981871590654828571),(1514,136905573703833),(1516,16643981425),(1517,16644964472),(1522,1966263),(1523,12885426223),(1524,1187979),(1527,864777996719628321),(1531,1302667),(1532,16912449583),(1534,1302574),(1535,132506990493897),(1536,132506990633161),(1537,64684873982270451391561862),(1538,124258371362959),(1540,14698160287),(1541,14429577351),(1543,27808651527885493341773846),(1550,75264524651112766155096154),(1551,11437526317883373985814),(1553,105564860842038),(1554,16913399932),(1555,16926990787607296603275286),(1556,7932820613957418115208),(1557,1010272715659251607974130942004),(1564,14429905031),(1565,1558296054712647757),(1567,10551803340134145040398)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3601e8be91239 0x3c01b82571349 0x342b9816700c6 0x61401380090382) (w 0x2c01e891d02be 0x3c17b84cc801b 0x3ac27680370246 0x15cc61481670216)) (q (w 0x2c006806700da 0x7040c2815f123a 0x2d1c0138009007a 0xcf2004c02707aa) (w 0x1282005c385023a 0x362a8846b0826 0x192007cbbf0269 0x2e5430740278826))) (q (q (w 0x160c13b4037921a 0x106c4c3403d826e 0x36c474856a80ab 0x166470815b0d16) (w 0x1bb202dc0dd0ac5 0x11f42fe801f1546 0x1c244db89710a22 0x244263401f930e)) (q (w 0x18e474866912d6 0x19e42180f710a5 0x1a623e8511181d 0x2232033c0671089) (w 0xf8435d406b91e2 0x2b6c1cc87e480db 0x7e26d85fd003e 0x24626d8bd91799)))) (q (q (q (w 0x262a061c5350d11 0x243442940d9820a 0x1e7a06ec89b1076 0xe64522819b010a) (w 0xc8c30f83b681bf 0x22641a8822c81c7 0x2432077c82b0f4e 0xd4407240f1830e)) (q (w 0x109401080ca81ef 0x5f42648b0f0676 0x1b2c1a2851b02ae 0xe644b285f907f6) (w 0xefc5ac402186a2 0x24ec40c40cb8c26 0x8626d8020821f 0x23f208ac18f0589))) (q (q (w 0x164c20b41198a16 0x233c1cc89fe823b 0x66a09ac8671072 0x195c23341398732) (w 0x1c7c345843912d6 0x1ea209ec47d1232 0x25dc26d82ef06a2 0x4f403989128283)) (q (w 0x11f40ad81a90282 0x36626d80d8827b 0x20ec17783510b09 0x11f40ad813d01be) (w 0x209401b886881bf 0x184201bc27d01be 0x261a06fc48711e6 0x1e0a09ec8450e8a))))) (q (q (q (q (w 0x94433041418776 0xe941f584c111fe 0x181436982fd11d2 0x1c4c38685f902aa) (w 0x4f428880e5094a 0x211c13e88450e8a 0xfea072c8510fc2 0x20ea0a1c323092e)) (q (w 0x22e414b88a701ee 0x41406240f7919e 0xeec05b8142828f 0x20ec4698351020a) (w 0xd5a05bc8cf01ba 0x4b43514149812a 0x54e093801a825b 0x18a0b2c50b0035))) (q (q (w 0x16bc3274063820a 0x34606889e482d3 0x1c34039800d1031 0xbbc0828063147e) (w 0x3626d89151076 0x27a2031c0c102d1 0x3062b382870552 0x1a74541850b00c5)) (q (w 0x97c0ad83850d86 0x24d42d7843913d2 0x5d2031c2ef0ace 0x1af448f83850472) (w 0x3045c0416982fa 0x2a24244812282db 0x23444dd884909a6 0x159c52988d104da)))) (q (q (q (w 0x56c1a88a5b01f2 0x36413e82ef0996 0x132c46883d70156 0x3040b68bdb176e) (w 0x5b65e581ae81b3 0x5ce05f814913c9 0x184248824f024d 0x236c13e843b1512)) (q (w 0x5cc2df85cd0466 0x234416680ab06a2 0x2edc223800517b6 0x9f2060c0c101b2) (w 0xc43be40d98dfa 0x1b3435e894f12f6 0x75a018c3990d96 0x165c0248427089e))) (q (q (w 0x250c3a48a83130e 0x4d436186bd0d3a 0x11d40ad824507ae 0x214446783991132) (w 0xe0c59386468093 0x1b2c36686bd12f6 0x10ec0a580d8824f 0x191c28580610a0e)) (q (w 0x1b0c35e866d0e92 0x2c041eb883900da 0x16ac12f812715fa 0x12422385a30b52) (w 0x233c2e183990006 0x159c45a88c110a2 0x13842e3830e8093 0x1b628886fb09ce)))))) (q (q (q (q (q (w 0x163c15d846f0591 0x1b43a788e90c56 0x1bec27085c30b8e 0x25ec187406d8a22) (w 0x139c03683eb0d9a 0x1bec1d083a509c2 0x14441eb81211382 0x17f43f088470b8e)) (q (w 0x1b642585c30006 0x140f8843b0fc5 0xd145e084c681b3 0x9f43a2810502c2) (w 0x1e8209ac1211046 0x10ec06c816f12b6 0x111c1668823026a 0x170c001806d1086))) (q (q (w 0x124429884b0bfa 0x1594091406d8182 0x86209ac5c513f2 0x9b42d4813504f2) (w 0x177c1258174826b 0xbf43378919123e 0xe541c982ef0d22 0x10e409a41618336)) (q (w 0xc0b087031506 0xfac0b486ca826b 0x1dda0b4c35107fa 0x7f411182c3042e) (w 0x143415d862f09ce 0x58409a87430a1e 0xe4c1ca879702d2 0xbbc1a8819b032e)))) (q (q (q (w 0xc1eb80371076 0x2a8445c88030b86 0x1242b3889b1186 0xc2201bc06d0182) (w 0x94c61c827d003e 0x1e741ad85a0826b 0x2704417804704ea 0x1ec409c87550062)) (q (w 0x17f40ad8511048a 0x15fc11840318732 0xd444b281d90d96 0xe642fe88931056) (w 0xc6392803082c3 0x12401b813502c2 0x66a01bc06d0182 0x7c450584970296))) (q (q (w 0x9f421d82190922 0x360028351001a 0xfbc08789f904f9 0x52c283854d0a16) (w 0x190c3a9866f0706 0x3441d86c70732 0x16a42d582cd04be 0x110c07384470b46)) (q (w 0x159c024806d006e 0xf5c416400d8182 0x22940358139006f 0xc42280c1114e) (w 0x126006889f0b86 0x49c57e83d70d1d 0x168c2d485ab04be 0xe640018049088e))))) (q (q (q (q (w 0x211444f88a70b86 0x360608567001a 0x94a024cadb0995 0xc4265406b9872) (w 0x12426d827d00d6 0xc65ed85fd0732 0x16f45c480051511 0x2e0461280310093)) (q (w 0xc600680c10ace 0xe6400181d9006d 0x229c43285fd0b16 0x2114452889f1142) (w 0x36060800d0062 0xde4678031829e 0x1ae3d68bd10f1d 0x492036c0ad1739))) (q (q (w 0x20ea060c469087e 0x5f4036812587ae 0x44a036cbd110a6 0x4d613e81278026) (w 0x1e5c1ae806d0776 0x66c092406d97a2 0x1b424b87b5029a 0x214c46185c30006)) (q (w 0xc600680370062 0x20d2036cb830f59 0x2f441eb8791028a 0x281c4688b811222) (w 0x4e65f280aa824b 0x5165c0815b032e 0x4942df806d0f1d 0x4e2036cb81072e)))) (q (q (q (w 0x56c0a2806d0336 0x30945c08a070996 0xc601b800d0062 0x21d200bc529002d) (w 0xde0018795056a 0x2a5403989e51131 0x253c35e88d3187e 0x1b6366897b0d96)) (q (w 0x170c42880370061 0x27461f40379182 0x191c3a986910d0a 0x17642d585590a16) (w 0x5340368ac10566 0x2f4447c87b30eea 0xc44288399006e 0x2c4c3204037801a))) (q (q (w 0x276366806d92f6 0x1624315806d0e75 0x2741f582b30bb6 0x17f414888ed0b56) (w 0x2761eb812080db 0x27447685ab137d 0xc0368bd1092e 0x3431e884b0b86)) (q (w 0x1b601880370bfa 0x2bdc1ae863109fd 0x191204ec3990bfa 0x2c04366897b1626) (w 0x1672092c3990bfa 0x2cf407c84b904ba 0x301209cc5d30a96 0x4e44f280e7088e))))))) (q (q (q (q (q (q (w 0x16c432187530d22 0x17642ac85db0b56 0xe642fe863d0ace 0x27409282b3068e) (w 0xdc006803100da 0xe6404e8bd115ee 0x3401b85fd00da 0x1fdc34a40378062)) (q (w 0x2761eb80aa80db 0x4964688bdb06a2 0x1c140ad814d0a41 0x10b417d81f70502) (w 0x1af4474862b0b92 0x1b2c367856d08b6 0x2bf44e089bf094e 0x2e041cc8125122a))) (q (q (w 0xc401b8bdb0bfa 0x308a006c00d0a9e 0xa1c223885900c6 0x21a441e8567126a) (w 0xc600680b5001a 0x2094209877304f9 0xfbc341846713f2 0x1e8c23b8073133e)) (q (w 0x53450589e5088e 0x3441e814b039e 0x40c0238aac806f 0x6bc1c28a4b0c82) (w 0x19bc34e8749035a 0x1cc439789b70d22 0xd4c2d040478a22 0xe14525862b009e)))) (q (q (q (w 0x1a2c35f898d11d2 0x109c187404f8d12 0x109c17d40638aae 0x15e40278188824b) (w 0x11dc24080470bca 0x2e1403f839b073a 0x9f41eb882505de 0x21743f28511003e)) (q (w 0x170c00185fd107a 0x1d24320401f90c2 0x1cb41c2850b0d7a 0x16ac166882505de) (w 0x111c2d485a304be 0x159c01b801f10b2 0x219c01885fd107a 0x5c3d1401f801a))) (q (q (w 0x20f40e7814d1712 0x1e8c23e8134806f 0x1cac4bd8a950bc6 0x17f441e86bf131a) (w 0x134c13e404790ce 0x13da027c47708fa 0x11a421c804f149e 0x6b40d780f900e6)) (q (w 0xc42fe80470d12 0x7c42d803710ce 0x114c17d4047801a 0x13943208a8300ea) (w 0x44c3c2850b0846 0x18a43d18bd10ab2 0x26344bd88e9152a 0x17f4344868b0d7e))))) (q (q (q (q (w 0x18ac0978628826b 0x1bfc5e888e90f0a 0x13c52284f70f46 0x3e403984690872) (w 0x15e409a81ad035e 0xc42fe883d008e 0xdc43085bf10ce 0x11e006801f10b6)) (q (w 0x142c24b825f0ea9 0x111c00d80170b52 0xdc02388591712 0x18f42fe801f10b6) (w 0x3441e88670062 0x8e448f400d8ace 0xc6035889e803f 0xde466808f015d))) (q (q (w 0x1bf407c804784fa 0x13c436588d3035a 0x2644091404f9046 0x4be56f857080d7) (w 0x4d626a84190099 0x37c10d86e70245 0x37e04787cd1872 0x15c209cc1770ae1)) (q (w 0x24bc23581458862 0x514497414d8b5e 0x233403541458b5e 0x4be2d7812e82c3) (w 0x20620b4c2950005 0x4642ac416582ca 0x9343be88a505ce 0xe6447086890d7e)))) (q (q (q (w 0x384571411982b6 0x132070c4930216 0x2f440a0404d919a 0x307c51983388283) (w 0x32400f865e82eb 0x5540ba81030316 0x202c1f4401f82b2 0x15bc2b686428193)) (q (w 0x1134285864482ef 0xe0417385f70bf6 0x5ee24786bf12f6 0x32c20182cf0ce5) (w 0x111c596840282ff 0xf5c027817f0646 0x214400685af140a 0x212c2e180031702))) (q (q (w 0x112c07087e2809f 0x6c403984690d26 0xe9400f417f8cda 0x1b4435c83e70f3a) (w 0x540bf8782803f 0xf5c41187e1108e 0x5642585c30006 0x134c0ff84771875)) (q (w 0x139c27080f90316 0x21142888987002a 0x208c3f08847024e 0x212c2e1800307ae) (w 0x564a1869d10a2 0x1e0c013c02708d5 0x4f41628bd100e6 0xbe44a1801504fa)))))) (q (q (q (q (q (w 0x9040ac801f0cda 0x1f8442388430646 0x170c00183d71046 0x560a588511096) (w 0x279424a80950fc5 0x52c00a80051416 0x5642585c30006 0xe94066866902e9)) (q (w 0xfec52d83b70d16 0xa0c195401f835a 0x125c3d083e70d96 0x13ca04ac8530fc2) (w 0x1444344898d1566 0x6bc0398134819b 0x7c07c88cd019a 0x21443f088470a22))) (q (q (w 0x7c0938844803f 0x1bf44698140803f 0x25400f827d01ca 0x48400a88230b7e) (w 0x212c2e1800307ae 0x13c42988511702 0x17ec02b401f801a 0x5e40b780579382)) (q (w 0x14c424e843b092e 0x396223800510a6 0x9f437e88f702c9 0x9f2072c1a901ca) (w 0x33c039849708ba 0x21145c48469002e 0x7c421844701ca 0xf5c4118121002a)))) (q (q (q (w 0x170c001804f10a6 0x340d488511096 0x7e07c8036802b 0x22d44a38313148e) (w 0x229444c815b0ffe 0x32c12c8b86809f 0x48602783e301cb 0x251c13e8313121d)) (q (w 0x1ffc45a88a50242 0x48644c815b1072 0x13c090822d04f9 0x2ffc0a9404f9072) (w 0x53c02784470243 0xf5c51380e50f66 0x2f6c2e185af0006 0x2062027c8c1119e))) (q (q (w 0x1bac384839116be 0x1cc09c40e591a6 0x56c12980e5035e 0x16bc449889f04fa) (w 0xf5c00185c301be 0x2b0206fc14f17ca 0xc4c3668a230142 0x3961cb85130086)) (q (w 0x4d606582591245 0x20bc3ee80e507c6 0x1a3c34b880f1056 0x85c502829906a2) (w 0x4e6006801501be 0x32c20182cf13f5 0x1e7a09ec15b0646 0x20bc3ee876101ca))))) (q (q (q (q (w 0x7e00f81ac81cb 0x7c46986cb0785 0x3400a8139027a 0x4d4072401f940a) (w 0xa641a8868f1056 0x13c2072c5af052a 0x39434c882d1762 0x5406f85af027a)) (q (w 0x7c13e8a05001a 0x5406f81a907ba 0x268a00fc14f001a 0x9c2072c9110b7e) (w 0x97c26a861107e2 0x1af41c0838305ce 0xf9c1fd86cb01f2 0xb042e78c2a826b))) (q (q (w 0x4e645487f3117a 0x11ac21f8419115d 0x31c0a4813d88d2 0x1b2c1f581390b7e) (w 0x234434588d311d2 0x7ac5b5413986a2 0x3e426a84190246 0x39411b8139035a)) (q (w 0x56c09a83910726 0x16a072c0ab06a2 0x39413e80910466 0x3402781a9176e) (w 0x53c00a815b0156 0x13c06f801f0996 0xcd200fc00d002a 0xacc3338735136a)))) (q (q (q (w 0x23a436583eb08ca 0x16e1a8868b11a6 0x6b403980f902c1 0x24655081a9138a) (w 0xf9c1c9839500b5 0x1ddc04888d30d96 0x200c45c808f042e 0xc1eb883b06a2)) (q (w 0x230c2df88c90b86 0x16c07b827c80b7 0xc1eb889b1542 0x24602788c30b86) (w 0x24405b805b04f9 0x170c464800307ae 0x13c00f88c30b7e 0x48200fc00d002a))) (q (q (w 0x7c02dc4470b5e 0x5cc119809c8123 0x45c13e8a07176e 0x54027809111a2) (w 0x6ba048c00d003e 0x279445380730626 0x1ed40a5850b0822 0x14c424e850113f2)) (q (w 0x27622388031172 0xd4429f837d0df9 0x1a4417e83d71076 0x2de0b287130da6) (w 0x1cc24b845d1075 0x2e24234801707ae 0x27413e80b7114e 0x230c2e184470006)))))))) (q (q (q (q (q (q (q (w 0x34027801f0122 0x10640264017802a 0x3e4039801f89aa 0x5c08c8581009b) (w 0x13e44c800d002a 0x9d422786950c8d 0x25ec1a6834904c6 0x1a2406284ef1486)) (q (w 0xf5c41c890d020a 0x56c001804f04fa 0x226445285250b86 0xe6431e87ff1182) (w 0x13e2e38015002e 0x2843aa82750591 0x1c2c58089870c4e 0x14442c0824d0d9a))) (q (q (w 0x203c415882f0fba 0xe641ad835106b2 0x1acc27080768123 0x5f4469833b0afe) (w 0x1b344bd81770d96 0x2ba03bc39915fa 0x1dc07c809d919a 0xc04782170ed6)) (q (w 0x93441587ed1126 0x171c0488afd0d9a 0x1de1cc81a905ba 0x312048c0f9003d) (w 0x22343478375009a 0xc02783d700ee 0x6a400a801705ba 0x114c3bc404d801a)))) (q (q (q (w 0x14441c5810f12a2 0xd441ac882b0fba 0x1de26d839906b6 0x223c41587270041) (w 0x136c03b80550fda 0x20b434781468043 0x13c1eb8021111a 0x5400b82dd0006)) (q (w 0x13413e85c70352 0x1a245c984688043 0x1dd40a880430872 0x2f4447c87b31176) (w 0x20e40ad89730f2a 0x6a416e83991132 0x167c38b821a809b 0xd0c10485710aca))) (q (q (w 0x4c165854b042e 0x23c09385590ac2 0x2cf452e8150809f 0xd445e885590f3e) (w 0x1d8203bc63d09fe 0x2f4447c879f08aa 0x3143668247020a 0x6a416e807715fa)) (q (w 0x1e244b8802680ef 0x11745e886cb00e6 0x1dc41580ef12ca 0xf5c026804f04fa) (w 0xc1cc863d001a 0x6a400a801705ba 0x7c13e40218042 0x31403980f9020a))))) (q (q (q (q (w 0xf5c055835106ea 0xc01084cb17b6 0x5400681a905ba 0x142c02b4021802e) (w 0x1344280821b06a2 0x111c002849d0876 0x6b40a58880804f 0x176c09d85d4809b)) (q (w 0x6c0678af50a16 0x542238b8908ce 0x6a40068021002e 0x12740a5817a80af) (w 0x9f45e5845c80ef 0x2ac4b286cd00ee 0x15c4688bdb07ae 0x5400b83990042))) (q (q (w 0x13ac06d4015801a 0x3e44c9878509fe 0x73c037885d006e 0x20942d7886710b2) (w 0x21842e1800307ae 0x18a200bc015001a 0x10942be8819091a 0x299c47487090696)) (q (w 0x41434588d300b2 0x5c13e890d09b6 0x170c00183d7104a 0x219c41e885d001a) (w 0x21a40e7885910c2 0x53c42d4017802a 0x5e00a8869002e 0x244010c5110ff9)))) (q (q (q (w 0x3c413e40378146 0xc1eb8825006e 0x218441e85110b86 0x2f443c2403790b2) (w 0x10242ac80650a96 0x15e23385470826 0x15c21c8b1309e9 0x1a24345898d12d6)) (q (w 0xf5c13e8825121a 0x23c2e18003009e 0x5c31e803710b6 0x2184433883d0352) (w 0x3400a81cf10b2 0x34200bc015016a 0x3600b8015001a 0x2e404384fd0c39))) (q (q (w 0x2edc00182d5011a 0xd40c2891d0b86 0x75400481c10352 0x2b643234015801a) (w 0x2d1c00a401789ea 0x2bec0014015801a 0x15e30e8002806f 0x2d42e180b305d9)) (q (w 0x6a4006801510c2 0x564728122801b 0x164c57f813b0bb5 0x13202cc50b037a) (w 0x183431b404d91ee 0x59426d804c80cb 0xa8c1c2404d888e 0x2c423f8c0e80ef)))))) (q (q (q (q (q (w 0x2460d28322810f 0x19b435f80770365 0x5b203bc6b90d6a 0x97c1c286c30cda) (w 0x111c2b382ef0b52 0x2c6484806a8147 0xc2e180e711e9 0x2e3431b40b78ace)) (q (w 0x17143c7812306e2 0x3ec07c88e50b86 0x159c142810504fa 0x34608683cd0006) (w 0x23042888ab300fd 0x170c07388931186 0x3e4082827d01a2 0x159c14282ef0006))) (q (q (w 0x1fe1e680b7021a 0x1a2419e86bf0db9 0x2dc03f81ad00ee 0x1de1e6800305de) (w 0x11a03fc59f0ae1 0x23d2023c0f9020a 0x2de0a585c3093a 0x23d4068c1cb1415)) (q (w 0x52c05b827d0b86 0x2de1e680770006 0x227206dc1a9019d 0x11441b48ba505b2) (w 0x14437140df8682 0xa446d802d0216 0x3344c38021049a 0x234c38486890352)))) (q (q (q (w 0x37c06d8893035a 0x11c05b85c3011e 0x43403b83cd0006 0x1460a284d48053) (w 0x960288025025d 0x170c06f80291186 0x4341e68003011e 0xe1c074402980ee)) (q (w 0x111c4608369174a 0xe6c13f404d809a 0x135c26c844f00c6 0x261c5258511049a) (w 0x171c31282df17f2 0x1c24344897b131a 0x230a028c1ad11a6 0x144c28887ad0562))) (q (q (w 0x14446080f10a16 0xa413e804d1126 0x2dc2e1808f1152 0xc0868077008e) (w 0xf340018b6f079a 0x2e6a014c2670796 0x2b4447a8a2d0862 0xc00480450b86)) (q (w 0x11e0868029079a 0x2e421880330841 0x1dbc1718ad108d6 0x13600481c10f26) (w 0x119c4c685ef1125 0x6cc57a8689145a 0x100c03980891186 0x170c1718ad1009a))))) (q (q (q (q (w 0xf340018047008a 0x41408681a903a6 0xa401580090dd2 0x212a014c2670796) (w 0xa6014802b80a6 0x48c20c802f015d 0x1160488028805f 0x81c21889d70131)) (q (w 0x2794516801b0822 0xa408680051712 0x2b45b840478352 0x13601484bd0796) (w 0x20ea005c2ef0015 0x1564000879f152a 0x2c41583cb034a 0x1afc4c6897b0cd2))) (q (q (w 0x1340d686890d16 0xac02283cb0052 0x2cfc4a2400b808e 0x1564000854b090e) (w 0x11625e83cb034a 0x459e8a5d1485 0x170c44985590a16 0x1140d283cd0006)) (q (w 0x12f401581a9015a 0x11c014800b011e 0x2e1e58b71021a 0x2c0e085610051) (w 0x12542b386648017 0x282c4f28a0d011a 0x2c5a014c005088e 0x97c00b400b8016)))) (q (q (q (w 0x212c0168baf0706 0x4ac315402b9126 0xb617785fd15c2 0xf72005c3cf0015) (w 0xabc00140458532 0x1365a08002808f 0xa1a028cb2d0005 0xa6407340538532)) (q (w 0x1de136800280c7 0xa044c29905c9 0x10ec001406f80de 0x2460a48002811b) (w 0xa027c04f0005 0x9c001409981b2 0x9e00486e88007 0x158a056c5930245))) (q (q (w 0x88a057c00b001a 0x8fc11c839502ba 0x2b841bf83850616 0x100c0be86bd009a) (w 0x1f1c48e84f10d96 0x1f2c3db805b02d2 0x97c17785af0f82 0x1efc2b380530b4a)) (q (w 0x343ae87cf0faa 0x2bc2d7832f0016 0x32c5a585d880a7 0x1f043e488eb123a) (w 0x13420140b78b5e 0xe5c021404d8196 0x1343cc8bd30a26 0x1b342e181690eb6))))))) (q (q (q (q (q (q (w 0x16c3e380b709e2 0x2c3e087c90f7e 0x1f5405780530b5e 0x10e005800d0f9e) (w 0x168c12f85ab03dd 0x9a026c4470b52 0x1f1c42789c109be 0x274c02687d70732)) (q (w 0x1f5c1cc82ef0ace 0x1d7402187c10f7e 0x2c00687d5065e 0xc0b2801c80a7) (w 0x2bf436885c31286 0x1efc1cc875d0faa 0xe005800d0f82 0x24740148b8905b5))) (q (q (w 0x1f24002800311d6 0x2c00687c10f9e 0x86c0a580e08007 0xbec3cc806f0502) (w 0x24b434985ab08ae 0x1f1435e897b0c8e 0x1b3427084e70bf6 0xb744e083770d96)) (q (w 0x1f443ae8afd00aa 0x1f543a5877b0f8e 0xa63e087c90732 0x2ca02dc45705f5) (w 0x213c014891d0b86 0x1efc3eb87cf0006 0x14c005800d0fa2 0xcbc3e780430b7e)))) (q (q (q (w 0x2d2001c00b001a 0xc7c00140298016 0x14e5fe80028087 0x1be029800b17cd) (w 0x9400e86990321 0xd4402985af065e 0x14c43f804300de 0x58c045814c815f)) (q (w 0x2bc02980030016 0x277400140af8086 0x1342cb8892816f 0x159c17785fd005a) (w 0x52c285811e809b 0x14c424e85010f5a 0x44404e40b9888e 0x2e4449898711b6))) (q (q (w 0x224a05cc01d011e 0x2e426d816500aa 0x23a44a185c3009a 0x5f435e89b712f6) (w 0x1b2c36686cf0da2 0x2fe446c89650732 0x2bc001832f00a6 0x13603783510086)) (q (w 0x14e07f857f0d65 0x136001804d00bd 0x48c053807f0f35 0x137c5bd88570066) (w 0x26c44986870a22 0x22c48489e508d2 0xe6404185c303c2 0x7040578bf911b2))))) (q (q (q (q (w 0x2ff40f283f3004e 0xc021804d00de 0xc02f800b065e 0xc05b88c08007) (w 0x2c067804e8007 0x2cf42d58c00804f 0x156428587d30c8e 0x14a021c7d717a2)) (q (w 0x74021877b118a 0x25ec474802d004e 0x1b3c3e8817d136e 0x25942df86cb0d9a) (w 0xc0a787d70732 0x1d743e087cf0f7e 0x2d1c197800b001a 0x343e785c30006))) (q (q (w 0xb65fe80278016 0x429d8b7d0111 0x9c001800b005a 0x224c28c802a8003) (w 0x2e843d685611812 0x1b3435e894f12f6 0x218446189650d96 0x401685c31096)) (q (w 0x2d1c01380030016 0x2ff43ea40018006 0x170c005800d0002 0x73a000c0011182) (w 0x2c37e82c51796 0x279402385a88007 0x9bc0918849088e 0x23d2013c56714a6)))) (q (q (q (w 0xae2c28a3f1796 0x111c05185331561 0x267406181ac805b 0x1eb401688f51126) (w 0x4013801d020a 0xfc1af4043865e 0x10c2df87af005a 0x2e04177810502e2)) (q (w 0xcbc0008027003a 0x11cc15e80b0804f 0x31c048813c805b 0xd04265815b005a) (w 0x2edc0138b81022e 0x265c234402d8002 0x10e223853300c2 0xfec28583910081))) (q (q (w 0x10c26588f5181e 0x1eb417386f508ee 0x2e04000822d0056 0xd1c46b4041820a) (w 0x10600080410087 0x14cc2658131010d 0x8b43d7811b0a16 0xcbc00e81051702)) (q (w 0x1042df80430002 0x158c013802d003a 0xa4000832f176e 0xd42df80d4804f) (w 0x2ff40058027005b 0x2c00187c0804f 0x10600580448007 0x9e0a7853b004d)))))) (q (q (q (q (q (w 0x132c0a5844707dd 0x13543be89ff0832 0x7436580f90d7a 0xac1cc8afd0946) (w 0x9c197855d1186 0x158c00580b505de 0x6412f8ad28057 0x16fc46483991256)) (q (w 0xbbc2b380270056 0x2c05a8bb71702 0x174406940198ac6 0x2d41cc85bf11ea) (w 0x12401f8a1f0016 0x2c05a85630032 0x2ff45c08567004e 0x2c01640198a76))) (q (q (w 0x6629d8bfd0032 0x1afc2df877d1185 0x6b452d8689007e 0x132c0ad82ef004e) (w 0x67c259859a8057 0x41400e884909a6 0x1242b1802b01f2 0x42b38027065e)) (q (w 0xae5fe8b810052 0xac0e085610031 0x152400e40198a76 0xae19780f9020a) (w 0x6b40f883130f59 0x14040a5821d0a16 0x14223849d011a 0x2c02016c8a90fe6)))) (q (q (q (w 0x6b446986cb0ba2 0xb400e80d10296 0xb619785bf0056 0x2fc01fc09113c9) (w 0x642b18049005a 0x72016c027184a 0x8437e80f9003e 0x160412680730d12)) (q (w 0xe6401684cb02b6 0xa45db8563184a 0x6419780271702 0x2f2c49b401f8a76) (w 0x1ec01f40298732 0xdc0158029058e 0x2c05a8b81003e 0x9c61280190ac6))) (q (q (w 0x11c2f584608053 0x304269809d033e 0x3e4082801d0026 0x4e0008019065e) (w 0x181c321813f00d9 0x145413a86670e6a 0x5c0bb8b010a2e 0x97c4c6897b0d96)) (q (w 0x234c1a683490422 0x238406284ef0d12 0xa4265815b0026 0x2d42b18c250732) (w 0x4312800b1702 0x11400f8019004e 0x4e5fe832f0016 0x4a00bc34f00a9))))) (q (q (q (q (w 0xc7c2b140138a76 0x2c5db80b503aa 0x4e0098b470026 0x1c431b83210339) (w 0x186c07a85650416 0x48c33987e30166 0x2c2e281c300ee 0x7e1a0802e8033)) (q (w 0x15343f180d70801 0x142238099011a 0x107c48b40278886 0xae2b287e30053) (w 0xd3c0a18b8f0031 0x1a4c3f1848909a6 0xac3c180fb0e46 0xcbc2e280770246))) (q (q (w 0x9c3df800b107a 0x4145884b0b86 0x1442ec40198026 0x62013c5b1087e) (w 0x4c2b3828b11ca 0xc5c3b140198002 0x26b420a80570442 0x3cc2a3843914f2)) (q (w 0x212c42387e10246 0xa2c4728b9a8057 0xde0948672805b 0x554015872306d6) (w 0x38c1db88e502b2 0x144423e8b2509ae 0x414016884300ce 0x170c0138019003a)))) (q (q (q (w 0x211442588530f7e 0x4009828b065e 0x86412184d28033 0x111c04684850b52) (w 0xa44ac402b800a 0xd3c099403f8aca 0x1f5c01f8aa10f2e 0x1f9a01fc00b10d2)) (q (w 0x2840694043865a 0x1b241cc815b048a 0xa400887ef0fe2 0x2952008c5650086) (w 0x3ec0108a43008e 0x216c42c87850a22 0x12636581b48087 0x2ec3c486bd0a22))) (q (q (w 0xbbc02182b50f16 0xbec35e8a708087 0x29dc365847108de 0x1dec1cc834f1586) (w 0x1f043e4869b0eb6 0x171c05980110086 0x48c015849f05de 0xac01f828b11ca)) (q (w 0xa2c00588e50246 0x4c013801905de 0x462b380770002 0x226c550847d0079) (w 0xf617787d71186 0xfe42d806910b1 0x10e48689550ef9 0x169421c85ab0ce1))))))))) (q (q (q (q (q (q (q (w 0x41401f404d8b52 0x186c60e403f8f82 0x10c00a86370c72 0xbbc08284a3068e) (w 0x10e35e8048802b 0xdfc024c25f0099 0x213c3e3847d0086 0xfc1cc81c3002a)) (q (w 0x4400e802d007a 0xa2c197800b004e 0xbbc00080130ace 0xc1c43040118032) (w 0x6400885c300c6 0x4c2b3828b0016 0x492008cbfd0002 0x260435784570c02))) (q (q (w 0xdfc14d82610f62 0xbbc1cc85110086 0x218444f88c31126 0x442e180631096) (w 0x171c00585670516 0x1142008c0010026 0x27945cd80970812 0x2a42204015811e)) (q (w 0x10e450781b90e46 0x6644d8a830aae 0xb603280ad0c71 0x161c333831512dd) (w 0xfec61382e9072a 0xb201ec1050b0a 0x143c01e803f868e 0x1b2c38484650032)))) (q (q (q (w 0x2a8434488d3131a 0x230c44d80dd0eee 0x22e43eb8803114e 0x4c005885310d2) (w 0x66197801d0002 0x2a40168373006d 0x3a01bc0010026 0xd3c4c3851d014a)) (q (w 0x41401b8783164a 0x20f43df88430ec6 0xcbc00e800b108a 0x13041098bac801f) (w 0x1b2c0ab827302fa 0xdcc57e83fb13f6 0x223c054802d068e 0xb1201bc1050732))) (q (q (w 0x1b3c469867b013e 0x1cfc26e8bb30d96 0xe6408280370f12 0x1f1c44688930ed6) (w 0xbec12d403790b2 0x11c42378075130e 0x1afc4bd870908f2 0x1a244698105181e)) (q (w 0xc3e081cf0eca 0x171c312800b10ba 0x4c047801f003a 0xe288832f0002) (w 0xdcc01ec1290881 0x82021c0a9005a 0x152026c58100e6 0x1343bd834f09ba))))) (q (q (q (q (w 0x740018043048e 0x7c00a80b317fa 0x4009832f011e 0x41401f80c48007) (w 0xdc001885b0f92 0x2cc00a8019001e 0x74145800b17fa 0x4c008808f003e)) (q (w 0x1532001c32f0002 0x6c4f280590376 0x191a007c28b088e 0x109c139897b00b6) (w 0x15422086cd09ae 0xb41a3837315fa 0x14441cc85c70152 0x1e3c2bb80168033))) (q (q (w 0x227c00788930032 0x1142e1884b10c2 0xa2c00e800317f2 0x2c008808f003e) (w 0xe0008013065e 0x3e0598bfd1239 0x4600585c30069 0x2274371803316f1)) (q (w 0x7841f983030136 0xec2dd808b10c2 0x2fdc0e080830b86 0x4c000800f0022) (w 0x3c0c880030016 0xe00580130006 0x1c8c21b82ab0429 0x19b42e9400f8ac2)))) (q (q (q (w 0x27fc0ca86c3020a 0x210a008cbd3167a 0xc8c005883d012a 0x296c07e801c802f) (w 0xd1c00b82ef0022 0xc8c25b84b10c6e 0x6540898123092e 0xa2c2e3832f11ca)) (q (w 0x9c2b081c10ab2 0x4c0018567001e 0x465fe800b0002 0x5e104811d0649) (w 0x5400b80a90079 0x445fe801f0166 0x9c39185610ab2 0xc000832f0016))) (q (q (w 0xb7443040118026 0x23645fc80178b86 0x4c145800b0033 0x442b380630002) (w 0xd3c14e85e68037 0x21845d7878f01a6 0x125c46c88fb0b86 0xa2c031801b1742)) (q (w 0x2d1c008800b0ace 0x6e00080130006 0x2514003881b0c6d 0x11ac2a584210c1a) (w 0x30240db8ba1167a 0x158414580450ab2 0x4400d808f003e 0x4c197800b0006)))))) (q (q (q (q (q (w 0x1fe40e240018002 0xbcc00080aa8007 0x134c24487de800f 0x20ac01080f903e6) (w 0x12408340118056 0x20ac407847d0a22 0xe64008827d13ca 0x1dc41288231076)) (q (w 0xa2c47281230ace 0x2c00680270002 0x8142d44011800e 0x440398047048a) (w 0xa2c41d83990ace 0x208c00387bd001a 0x4416800b104a 0x10c123804c8023))) (q (q (w 0x4400f80151056 0x20ec4118825105a 0x1ef400680270516 0x4600080070016) (w 0x204c2a5836b11b9 0x1c8c14581c3001e 0x9c2b082090ab2 0x2c3de800d0166)) (q (w 0x40088085000e 0x2a40948812801f 0x1584104800f0ace 0x2cc00880850e46) (w 0x1c00587bd001a 0x48a003cbfd0002 0x1a007c8e511ba 0x1e000809305e6)))) (q (q (q (w 0x2bac00340118a76 0x2dba006c00b001a 0x61ec80070002 0x104003400d801a) (w 0x300c59781228027 0x284c075893f0072 0x8c5f485730212 0x24740af80090382)) (q (w 0x1a004c18506ca 0x2fe4003401591b2 0x5c00680110516 0x1c0058063002a) (w 0xa2c00840158ace 0x111c18e4017801a 0x4c006800700c6 0x1c00580190022))) (q (q (w 0x22003c015002e 0x1c00680130016 0x60008007168e 0xf24000400786f6) (w 0x2e1d680008013 0x2006c26b0001 0x5ac000401185fe 0x560b380008027)) (q (w 0x200bc38f0001 0x1c13240198766 0x7e1e880008037 0x2010c87d0001) (w 0xe34000402387aa 0xae4008000804f 0xea2019cb530001 0xec40004035800e))))) (q (q (q (q (w 0x63048000806f 0x8a2003c0070619 0x452009c013002a 0x14ec010401586a2) (w 0xbac1a483368073 0x27a412c82e08077 0xf601c85670002 0x1dba01fc2550f1d)) (q (w 0x259c0d840418b76 0x10b4001404381f6 0x1c6414688928007 0x179423b82351416) (w 0x1b2c19989b713b2 0xa741f589a907fa 0x17f42e187f30476 0x302c10c404586a2))) (q (q (w 0x2b4c4f280050922 0xc31640479416 0x1b2c39c853f0c56 0xe944e0400386a2) (w 0xc40c585110cbe 0x288c01d815901f6 0x11c44981af0362 0x159c0228015003a)) (q (w 0xc0be88d306a2 0x1fcc45488c30bfa 0x562e380210b86 0x242c03584cd0dc5) (w 0x7407c878f17d2 0xcec30c876f05ce 0xee03c891f175a 0x5403982a5053e)))) (q (q (q (w 0xd44124800302fa 0x230c430889d0bfa 0x17143f988a91182 0xf42e380210b86) (w 0x2401c85670002 0x845b7802115d6 0x1262e18020808f 0x8f2020c0790081)) (q (w 0x27ac31d404d84aa 0x16e43fc871b046a 0xce41a38b9710c2 0x165412488a90fe6) (w 0x1a2c33486890e56 0x13e01080410362 0xcc44d48b9710c1 0x165414e804d009e))) (q (q (w 0x13601080410b76 0x5a01fc0fb007d 0xae41c882a704be 0xb9c00488610b72) (w 0x1a34334866b067a 0x13401f81b10d16 0x227402085bb0ede 0xf401080491186)) (q (w 0x159c01c80470002 0x845b7802115d6 0x71c0e68030802f 0x2401ec86117de) (w 0x8457580170092 0x3e1b5800e802f 0xa94207803f8f1e 0x842e288610f9e))))))) (q (q (q (q (q (q (w 0x186401f40478ace 0x5c02385670b8a 0x2401c88610f9e 0x1e3c1a78042807f) (w 0x1714228861b17aa 0xacc2b3829d053e 0xe400b803f0042 0xfe00488610f9e)) (q (w 0x5c01f85af0065 0x11415340338072 0xd441f586cb0d4e 0x1cc152803a807f) (w 0x1b2c0be80210f9e 0x6a01dc35107d6 0x404081804b025a 0x6c41fe803f043e))) (q (q (w 0x1714469803b002a 0x159c01083eb0d96 0xd443e787f30072 0x2443080331182) (w 0xa7c00a401b9186 0xe4010801b056e 0x230400488610f9e 0x17ec47640158066)) (q (w 0x5400585af16b2 0x218401988c106a2 0x170c0048039002e 0x2e0108b6f0042) (w 0x8400ac5c30079 0x2400bc02115d6 0xa7419d400b8016 0x6e07d834f081e)))) (q (q (q (w 0x18ac001825107d5 0x3c46085fd06a2 0x19a4365801b0f1e 0x6bc34588d311d2) (w 0x230c45487f30b8e 0x842e2800910c2 0x3e2b3800b0296 0x322019c99d026d)) (q (w 0x1eb41d3820f0506 0x242c3718013017a 0x224c2098033003a 0x1e43b789e508d6) (w 0x171c185800f00e6 0x22a43f9856700ba 0x8400488611186 0xa007c00b0296))) (q (q (w 0x95446040038bfa 0x19a400d878f0006 0x171c0d7868b11a6 0x218446188a90fe6) (w 0x4e124814b0042 0x292c07d894b0061 0x224c21c81ad053e 0x279423488d3129e)) (q (w 0x1cc02088c10006 0x3c44e82490026 0x1fcc45488c310c2 0x159c00085c70012) (w 0x170c005814b0042 0x2dbc0108aeb0042 0x6010853b0042 0x14ec2b3802713d1))))) (q (q (q (q (w 0x7c000800b0042 0x60048021002a 0x4001caeb0041 0x96401b40018046) (w 0x3e14580248017 0x16bc3e486990fa9 0x8a411280e88027 0x111c1c3802b1712)) (q (w 0x82002c001000a 0x2cfc040401597ce 0x1cc2a0401b890e 0x1e3c05880fb069e) (w 0x6c2e18aeb1066 0x54000801f0042 0xa7c15289608037 0x1e3c1a780258a82))) (q (q (w 0x8457580210b86 0x6c5b7801f048e 0x6e00f8021002a 0x20cc3c780fb0049) (w 0x5427f80210b86 0x6e001801f0036 0x6c01085c31775 0x6e0048023002a)) (q (w 0x225a002c0050071 0x16bc000840b0016 0x2eb434c8af08017 0xd4427886cb02fa) (w 0x9cc01a40258b5e 0x26041ad83591246 0x19542858a0904b2 0x43cf80cb0032)))) (q (q (q (w 0x1f7400585af0c7a 0x151432a4019905e 0x144c55e839101da 0x20b42d780190306) (w 0x2c00789771056 0x7443f802513aa 0x16bc0108015001e 0x6601c800b000a)) (q (w 0x1d74009800f0039 0xe400580190f82 0x112c00880808017 0x29f42d38029005e) (w 0x170c44e800d0b66 0x6c01082550152 0x1dba006c0390002 0x11042d988150092))) (q (q (w 0xd1c1b9836b16c6 0x742068105005a 0x5400d8021001a 0x2dbc00280010072) (w 0x360108aeb0042 0x242c05885650435 0x15043b7807317d2 0xd44000801b16c6)) (q (w 0x3e01085c31182 0x27420385b10ae1 0x2dbc000800f01f2 0x3401c8021002a) (w 0x1f41528006801f 0x136c4c385410e26 0x227c44988c306a2 0x8408280491182)))))) (q (q (w 0x7400a8b6f0002 0x2c0028021001e 0x600f8003001a 0x2f4447c80490ff5) (w 0x53c007801d020a 0x2dbc000801b0042 0x7c0108aeb0042 0x48023002e)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  intro h40 h55 h59 h61 h95 h97 h103 h108 h115 h117
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u104 := (R u40 Z2011 40)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4014,(R u1 Z9 1),(R u1 Z9 1)⟩,Z820,(R u34 (R u1 Z1669 1) 34),Z2971⟩,⟨⟨Z328,Z4117,Z328,Z328⟩,(R u18 Z1094 18),Z2083,Z3452⟩,⟨Z524,Z1282,(R (R Z2323 u111 111) u125 125),Z3739⟩,⟨Z670,(R (R Z1470 u31 31) u61 61),Z2604,Z3923⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4033,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z894 18),(R (R Z1796 u97 97) u115 115),Z3016⟩,⟨⟨(R u40 Z363 40),Z4137,(R u40 Z363 40),(R u40 Z363 40)⟩,(R u55 Z1142 55),(R u34 Z2119 34),Z3521⟩,⟨Z558,(R u82 Z1325 82),Z2351,Z3816⟩,⟨Z720,Z1513,(R u117 Z2736 117),Z3945⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4054,(R u1 Z195 1),(R u1 Z195 1)⟩,Z940,(R u103 Z1882 103),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u1 Z411 1),(R Z4156 u115 115),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1197,Z2174,Z3593⟩,⟨(R Z613 u108 108),Z1370,Z2375,Z3863⟩,⟨Z777,Z1546,(R u63 (R u55 Z2815 55) 63),Z3966⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4073 u115 115),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1025,(R u98 Z1937 98),Z3324⟩,⟨(R u65 Z452 65),Z1227,Z2235,Z3641⟩,⟨Z645,Z1426,(R (R (R (R Z2486 u104 104) u108 108) u111 111) u128 128),Z3901⟩,⟨Z793,Z1617,Z2922,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4018,(R u65 Z26 65),(R u65 Z26 65)⟩,Z824,(R u98 Z1736 98),Z2990⟩,⟨⟨(R u103 Z333 103),Z4122,(R u103 Z333 103),(R u103 Z333 103)⟩,(R u82 Z1109 82),Z2094,Z3462⟩,⟨Z541,Z1287,(R (R Z2328 u111 111) u125 125),Z3758⟩,⟨Z695,(R u95 Z1475 95),Z2647,Z3930⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4039,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z903 82),(R u40 (R u34 Z1811 34) 40),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z382,(R Z4141 u115 115),Z382,Z382⟩,(R u95 Z1157 95),(R u34 Z2131 34),Z3540⟩,⟨Z564,(R u82 Z1332 82),Z2359,Z3833⟩,⟨Z724,Z1525,(R (R (R u117 Z2752 117) u119 119) u125 125),Z3952⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4058,(R u1 Z207 1),(R u1 Z207 1)⟩,Z970,(R u103 Z1893 103),Z3220⟩,⟨⟨(R u1 Z423 1),Z4164,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1205,(R (R Z2195 u47 47) u59 59),Z3613⟩,⟨(R Z617 u108 108),Z1395,Z2379,Z3873⟩,⟨Z781,(R u127 (R u95 Z1583 95) 127),(R u55 Z2860 55),Z3972⟩⟩,⟨⟨⟨Z282,Z4078,Z282,Z282⟩,Z1057,(R (R (R (R u103 Z2008 103) u104 104) u111 111) u119 119),Z3333⟩,⟨(R Z484 u2 2),Z1236,Z2241,Z3670⟩,⟨Z651,Z1433,(R u34 (R u18 Z2551 18) 34),Z3907⟩,⟨Z805,(R (R Z1630 u31 31) u64 64),(R (R Z2938 u59 59) u61 61),Z3995⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4024,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 (R u1 Z836 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2997⟩,⟨⟨(R u103 Z342 103),Z4126,(R u103 Z342 103),(R u103 Z342 103)⟩,(R u82 Z1119 82),Z2103,Z3467⟩,⟨Z545,(R u18 Z1297 18),Z2332,Z3763⟩,⟨Z704,Z1500,Z2670,Z3936⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4043,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z912 82),(R u98 Z1828 98),Z3112⟩,⟨⟨Z400,Z4147,Z400,Z400⟩,(R Z1178 u119 119),(R u98 Z2148 98),Z3560⟩,⟨Z587,Z1343,Z2364,Z3841⟩,⟨(R (R Z749 u31 31) u47 47),Z1535,(R u117 Z2782 117),Z3958⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4063,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z983 18),(R u34 Z1910 34),(R (R Z3225 u125 125) u128 128)⟩,⟨(R u65 Z437 65),Z1216,(R (R Z2218 u108 108) u111 111),Z3618⟩,⟨Z628,Z1401,(R u40 Z2446 40),Z3878⟩,⟨Z785,(R u127 (R u95 Z1592 95) 127),(R u55 (R u40 Z2869 40) 55),Z3977⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4091 u115 115),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1070,(R u40 Z2029 40),Z3341⟩,⟨Z497,Z1251,(R (R Z2297 u47 47) u61 61),Z3718⟩,⟨Z657,Z1439,(R u98 (R u82 Z2577 82) 98),Z3914⟩,⟨Z812,(R u95 Z1637 95),Z2958,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4028 u115 115),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 (R u65 Z862 65) 82),(R u103 Z1777 103),Z3004⟩,⟨⟨Z347,Z4131,Z347,Z347⟩,Z1129,(R Z2114 u97 97),Z3493⟩,⟨Z551,(R u82 Z1316 82),Z2339,Z3773⟩,⟨Z715,Z1504,Z2693,Z3940⟩⟩,⟨⟨⟨Z185,Z4048,Z185,Z185⟩,Z926,Z1852,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨(R Z404 u104 104),Z4151,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1190,(R u98 Z2161 98),Z3578⟩,⟨Z594,(R (R Z1364 u31 31) u59 59),Z2369,Z3858⟩,⟨Z761,Z1540,Z2793,Z3962⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4069,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1009 82),(R u40 (R u34 Z1918 34) 40),Z3317⟩,⟨(R u65 Z446 65),Z1223,Z2228,Z3633⟩,⟨Z633,Z1407,(R (R (R (R Z2482 u104 104) u108 108) u111 111) u128 128),Z3896⟩,⟨Z789,(R u127 (R u95 Z1598 95) 127),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3981⟩⟩,⟨⟨⟨Z308,Z4101,Z308,Z308⟩,(R u18 Z1082 18),Z2065,Z3432⟩,⟨Z512,Z1268,Z2307,Z3730⟩,⟨Z665,Z1445,(R u55 Z2595 55),Z3918⟩,⟨Z816,(R Z1658 u128 128),(R (R Z2964 u123 123) u125 125),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4015,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z821,(R u34 Z1719 34),Z2972⟩,⟨⟨(R u103 Z330 103),(R Z4118 u115 115),(R u103 Z330 103),(R u103 Z330 103)⟩,(R u18 Z1095 18),Z2088,Z3456⟩,⟨Z529,Z1283,(R Z2324 u111 111),Z3741⟩,⟨Z671,(R (R Z1471 u31 31) u61 61),(R u55 Z2606 55),Z3924⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4034,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 (R Z900 u2 2) 18),Z1799,Z3017⟩,⟨⟨(R u40 Z366 40),Z4138,(R u40 Z366 40),(R u40 Z366 40)⟩,(R u55 Z1145 55),(R u34 Z2122 34),Z3524⟩,⟨Z559,(R u82 Z1328 82),Z2356,Z3817⟩,⟨Z721,Z1514,(R (R (R u117 Z2747 117) u119 119) u125 125),Z3946⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4055,(R u1 Z200 1),(R u1 Z200 1)⟩,Z951,(R u117 Z1886 117),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u1 Z414 1),(R Z4157 u115 115),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1199,Z2185,Z3595⟩,⟨(R Z614 u108 108),(R u95 Z1379 95),Z2376,Z3864⟩,⟨Z778,Z1547,(R u63 (R u55 Z2824 55) 63),Z3967⟩⟩,⟨⟨⟨Z244,Z4075,Z244,Z244⟩,(R Z1046 u53 53),(R u98 Z1948 98),Z3325⟩,⟨Z455,Z1228,Z2236,Z3649⟩,⟨Z646,Z1429,Z2488,Z3902⟩,⟨Z795,(R Z1627 u31 31),(R (R Z2933 u59 59) u61 61),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4019,(R u65 Z28 65),(R u65 Z28 65)⟩,Z828,(R u98 Z1737 98),Z2992⟩,⟨⟨(R u103 Z335 103),Z4123,(R u103 Z335 103),(R u103 Z335 103)⟩,(R u82 Z1113 82),Z2096,Z3463⟩,⟨Z542,Z1288,Z2329,Z3759⟩,⟨Z701,(R u95 Z1484 95),Z2652,Z3931⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4040,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z907 82),(R u40 (R u34 Z1812 34) 40),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z385,(R Z4142 u115 115),Z385,Z385⟩,Z1158,(R u34 Z2132 34),Z3546⟩,⟨Z565,(R u82 Z1334 82),Z2361,Z3835⟩,⟨Z725,Z1532,Z2753,Z3954⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4059 u115 115),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z971 18),(R u117 (R u103 Z1894 103) 117),Z3221⟩,⟨⟨(R u1 Z424 1),Z4165,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1212,(R (R Z2196 u47 47) u59 59),Z3614⟩,⟨Z618,Z1398,Z2380,Z3874⟩,⟨Z782,(R u127 (R u95 Z1586 95) 127),(R u55 Z2863 55),Z3973⟩⟩,⟨⟨⟨Z287,Z4081,Z287,Z287⟩,(R u117 Z1058 117),(R (R (R (R u103 Z2009 103) u104 104) u111 111) u119 119),Z3335⟩,⟨Z486,Z1239,Z2242,Z3690⟩,⟨Z652,Z1436,(R u34 (R u18 Z2557 18) 34),Z3908⟩,⟨Z807,(R (R Z1631 u31 31) u64 64),Z2946,Z3996⟩⟩⟩,⟨⟨⟨⟨Z88,Z4025,Z88,Z88⟩,(R u18 (R u1 Z838 1) 18),Z1746,Z2998⟩,⟨⟨(R u103 Z344 103),(R Z4127 u115 115),(R u103 Z344 103),(R u103 Z344 103)⟩,(R u82 Z1120 82),Z2106,Z3488⟩,⟨Z546,(R u18 Z1302 18),Z2333,Z3764⟩,⟨Z705,Z1501,Z2690,Z3937⟩⟩,⟨⟨⟨Z172,(R Z4044 u115 115),Z172,Z172⟩,(R u82 Z914 82),(R u98 Z1829 98),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨(R Z401 u104 104),Z4148,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1182,(R u98 Z2151 98),Z3572⟩,⟨Z588,Z1355,Z2365,Z3848⟩,⟨(R (R Z750 u31 31) u47 47),Z1536,(R u117 Z2783 117),Z3959⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4064,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z997 82),(R u34 Z1911 34),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u65 Z440 65),Z1217,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3619⟩,⟨Z630,Z1403,Z2448,Z3879⟩,⟨Z786,(R u127 (R u95 Z1594 95) 127),Z2898,Z3978⟩⟩,⟨⟨⟨Z300,Z4095,Z300,Z300⟩,Z1076,(R u40 Z2031 40),Z3385⟩,⟨Z498,Z1259,(R (R Z2299 u47 47) u61 61),Z3719⟩,⟨Z659,Z1440,(R u98 (R u82 Z2583 82) 98),Z3915⟩,⟨Z813,(R u95 Z1638 95),(R (R Z2959 u123 123) u125 125),(R Z4005 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4030,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 (R u65 Z864 65) 82),(R u103 Z1779 103),Z3007⟩,⟨⟨Z353,Z4132,Z353,Z353⟩,(R u55 Z1133 55),(R Z2115 u97 97),Z3495⟩,⟨Z554,(R u82 Z1319 82),Z2343,Z3774⟩,⟨Z716,Z1507,(R Z2696 u115 115),Z3942⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4049,(R Z190 u66 66),(R Z190 u66 66)⟩,Z934,(R (R Z1875 u39 39) u53 53),(R (R Z3123 u108 108) u128 128)⟩,⟨⟨(R Z405 u104 104),Z4152,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1191,(R u98 Z2163 98),Z3579⟩,⟨Z599,(R (R Z1366 u31 31) u59 59),Z2370,Z3859⟩,⟨(R u95 Z764 95),Z1541,Z2794,Z3963⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4070,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1011 82),(R u34 Z1922 34),Z3318⟩,⟨(R u65 Z447 65),Z1224,Z2229,Z3635⟩,⟨Z634,Z1412,(R (R (R Z2483 u104 104) u108 108) u111 111),Z3897⟩,⟨Z790,(R u127 (R u95 Z1599 95) 127),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3982⟩⟩,⟨⟨⟨Z314,Z4114,Z314,Z314⟩,(R u18 Z1083 18),Z2070,Z3434⟩,⟨Z518,Z1271,Z2309,Z3733⟩,⟨Z667,Z1447,Z2598,Z3919⟩,⟨Z817,(R u34 (R u1 Z1663 1) 34),Z2965,Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4016,(R u65 Z24 65),(R u65 Z24 65)⟩,Z822,(R u34 (R Z1729 u2 2) 34),Z2978⟩,⟨⟨Z331,Z4120,Z331,Z331⟩,(R u82 Z1103 82),Z2091,Z3458⟩,⟨Z531,Z1285,(R (R Z2325 u111 111) u125 125),Z3745⟩,⟨Z693,(R (R Z1473 u31 31) u61 61),(R u55 Z2607 55),Z3925⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4035,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z901 82),(R u40 (R u34 Z1800 34) 40),Z3071⟩,⟨⟨(R u40 Z372 40),Z4139,(R u40 Z372 40),(R u40 Z372 40)⟩,(R u55 Z1148 55),(R u34 Z2125 34),Z3525⟩,⟨Z560,(R u82 Z1329 82),Z2357,Z3820⟩,⟨Z722,Z1515,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3950⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4056,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z966 u115 115),Z1887,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4162,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1200,(R (R Z2191 u47 47) u59 59),Z3596⟩,⟨(R Z615 u108 108),(R Z1391 u123 123),Z2377,Z3866⟩,⟨Z779,Z1548,(R u55 (R (R Z2829 u39 39) u53 53) 55),Z3970⟩⟩,⟨⟨⟨Z262,Z4076,Z262,Z262⟩,(R Z1048 u53 53),(R u98 Z1950 98),Z3327⟩,⟨Z472,Z1229,Z2239,Z3651⟩,⟨Z648,Z1430,(R Z2511 u53 53),Z3903⟩,⟨Z796,(R (R Z1628 u31 31) u64 64),(R (R Z2934 u59 59) u61 61),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4020,(R u65 Z29 65),(R u65 Z29 65)⟩,Z830,(R u98 Z1739 98),Z2994⟩,⟨⟨(R u103 Z336 103),Z4124,(R u103 Z336 103),(R u103 Z336 103)⟩,(R u82 Z1114 82),Z2100,Z3464⟩,⟨Z543,(R u18 Z1290 18),Z2330,Z3760⟩,⟨Z702,(R u95 Z1487 95),Z2655,Z3933⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4041,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z909 82),(R u34 Z1813 34),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z387,Z4145,Z387,Z387⟩,(R u95 Z1163 95),(R u34 Z2135 34),Z3553⟩,⟨Z571,Z1337,Z2362,Z3837⟩,⟨(R (R Z747 u31 31) u47 47),Z1533,(R Z2776 u53 53),(R Z3955 u115 115)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4061,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z974 18),(R u117 Z1898 117),Z3222⟩,⟨⟨(R u1 Z426 1),Z4166,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1214,Z2211,Z3615⟩,⟨Z621,Z1399,Z2381,Z3875⟩,⟨Z783,(R u127 (R u95 Z1588 95) 127),(R u55 (R u40 Z2865 40) 55),Z3974⟩⟩,⟨⟨⟨Z288,Z4083,Z288,Z288⟩,(R u117 Z1065 117),(R (R (R u103 Z2010 103) u111 111) u119 119),Z3337⟩,⟨Z488,Z1247,Z2247,Z3697⟩,⟨Z653,Z1437,(R u34 (R u18 Z2560 18) 34),Z3909⟩,⟨Z808,(R u95 Z1633 95),Z2947,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4026,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 (R u1 Z840 1) 18),Z1766,Z3001⟩,⟨⟨(R u103 Z345 103),Z4129,(R u103 Z345 103),(R u103 Z345 103)⟩,(R u82 Z1121 82),Z2109,Z3489⟩,⟨Z547,(R u18 Z1303 18),Z2335,Z3765⟩,⟨Z713,Z1502,Z2691,Z3938⟩⟩,⟨⟨⟨Z176,Z4046,Z176,Z176⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1841 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z402 u104 104),Z4149,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1184,(R u98 Z2152 98),Z3574⟩,⟨Z590,(R Z1362 u31 31),Z2367,Z3849⟩,⟨(R u95 Z756 95),Z1538,(R u117 Z2787 117),Z3960⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4065,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1000 82),(R u40 (R u34 Z1916 34) 40),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u65 Z441 65),Z1218,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3620⟩,⟨Z631,Z1404,(R u40 Z2453 40),Z3881⟩,⟨Z787,(R u127 (R u95 Z1595 95) 127),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3979⟩⟩,⟨⟨⟨Z302,Z4097,Z302,Z302⟩,(R u18 Z1077 18),(R u40 (R Z2034 u39 39) 40),Z3412⟩,⟨Z504,Z1260,(R (R Z2300 u47 47) u61 61),Z3722⟩,⟨Z663,Z1441,(R u98 (R u82 Z2586 82) 98),Z3916⟩,⟨Z814,(R u95 Z1640 95),(R (R Z2960 u123 123) u125 125),(R Z4006 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4031,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 (R u65 Z866 65) 82),Z1781,Z3013⟩,⟨⟨Z356,Z4134,Z356,Z356⟩,(R u55 Z1136 55),(R Z2116 u97 97),Z3496⟩,⟨Z556,(R u82 Z1322 82),Z2344,Z3800⟩,⟨Z718,Z1509,(R Z2697 u115 115),Z3943⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4050,(R Z191 u66 66),(R Z191 u66 66)⟩,Z935,(R u103 Z1880 103),Z3177⟩,⟨⟨Z406,(R Z4154 u115 115),Z406,Z406⟩,Z1192,(R Z2166 u108 108),Z3589⟩,⟨Z605,(R (R Z1367 u31 31) u59 59),Z2371,Z3860⟩,⟨(R u95 Z767 95),Z1542,Z2805,Z3964⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4071,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1012 82),(R u34 Z1924 34),Z3321⟩,⟨(R u65 Z449 65),Z1225,Z2230,Z3637⟩,⟨Z637,Z1413,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3899⟩,⟨Z791,(R u95 Z1600 95),(R (R Z2911 u104 104) u128 128),Z3983⟩⟩,⟨⟨⟨Z317,Z4115,Z317,Z317⟩,(R u18 Z1088 18),Z2076,Z3437⟩,⟨Z519,Z1277,Z2311,Z3735⟩,⟨Z668,Z1453,(R u55 Z2600 55),Z3921⟩,⟨Z818,(R u34 (R u1 Z1666 1) 34),Z2966,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4017,(R u65 Z25 65),(R u65 Z25 65)⟩,Z823,(R u98 Z1735 98),Z2989⟩,⟨⟨Z332,Z4121,Z332,Z332⟩,(R u82 Z1107 82),Z2093,Z3460⟩,⟨Z539,Z1286,(R (R Z2326 u111 111) u125 125),Z3756⟩,⟨Z694,(R u95 Z1474 95),(R u55 Z2613 55),Z3929⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4036,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z902 82),(R u40 (R u34 Z1810 34) 40),Z3087⟩,⟨⟨Z380,Z4140,Z380,Z380⟩,(R Z1150 u31 31),(R u34 Z2128 34),Z3536⟩,⟨Z562,(R u82 Z1331 82),Z2358,Z3823⟩,⟨Z723,Z1516,(R (R (R u117 Z2750 117) u119 119) u125 125),Z3951⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4057,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z967 u115 115),(R u117 (R u103 Z1892 103) 117),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u1 Z421 1),Z4163,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1202,(R (R Z2193 u47 47) u59 59),Z3602⟩,⟨(R Z616 u108 108),Z1394,Z2378,Z3868⟩,⟨Z780,Z1551,Z2859,Z3971⟩⟩,⟨⟨⟨Z275,Z4077,Z275,Z275⟩,(R u117 Z1053 117),(R (R (R (R u103 Z2005 103) u104 104) u111 111) u119 119),Z3328⟩,⟨(R Z483 u2 2),Z1235,Z2240,Z3661⟩,⟨Z650,Z1432,(R (R Z2538 u97 97) u115 115),Z3904⟩,⟨Z797,(R (R Z1629 u31 31) u64 64),(R (R Z2935 u59 59) u61 61),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4023,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 (R u1 Z833 1) 18),(R u98 Z1742 98),Z2995⟩,⟨⟨(R u103 Z341 103),Z4125,(R u103 Z341 103),(R u103 Z341 103)⟩,(R u82 Z1115 82),Z2102,Z3465⟩,⟨Z544,(R u18 Z1293 18),Z2331,Z3762⟩,⟨Z703,(R Z1498 u125 125),Z2656,(R Z3934 u115 115)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4042,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z910 82),(R u34 Z1815 34),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z391,Z4146,Z391,Z391⟩,(R u95 Z1169 95),(R u34 Z2137 34),Z3559⟩,⟨Z575,Z1341,Z2363,Z3840⟩,⟨(R (R Z748 u31 31) u47 47),Z1534,(R u117 Z2781 117),Z3957⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4062,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z981 18),(R u40 (R u34 Z1906 34) 40),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u65 Z434 65),Z4167,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1215,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3616⟩,⟨Z622,Z1400,Z2435,Z3876⟩,⟨Z784,(R u127 (R u95 Z1589 95) 127),(R u55 Z2866 55),(R Z3975 u115 115)⟩⟩,⟨⟨⟨Z293,Z4085,Z293,Z293⟩,(R u117 Z1069 117),(R u40 Z2026 40),Z3339⟩,⟨Z489,Z1248,Z2276,Z3716⟩,⟨Z654,Z1438,(R u34 (R u18 Z2561 18) 34),(R Z3912 u115 115)⟩,⟨Z810,(R u95 Z1634 95),Z2948,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4027,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 (R u65 Z859 65) 82),(R Z1769 u39 39),Z3003⟩,⟨⟨(R u103 Z346 103),Z4130,(R u103 Z346 103),(R u103 Z346 103)⟩,Z1126,(R Z2112 u97 97),Z3491⟩,⟨Z548,(R u18 Z1306 18),Z2337,Z3767⟩,⟨Z714,Z1503,Z2692,Z3939⟩⟩,⟨⟨⟨Z184,Z4047,Z184,Z184⟩,Z917,(R (R Z1850 u104 104) u108 108),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨(R Z403 u104 104),Z4150,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1187,(R u98 Z2160 98),Z3575⟩,⟨Z593,(R (R Z1363 u31 31) u59 59),Z2368,Z3854⟩,⟨(R u95 Z758 95),Z1539,(R u117 Z2788 117),Z3961⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4068,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1007 82),(R u40 (R u34 Z1917 34) 40),(R Z3229 u128 128)⟩,⟨(R u65 Z443 65),Z1222,Z2224,Z3632⟩,⟨Z632,Z1406,(R (R Z2458 u47 47) u64 64),Z3895⟩,⟨Z788,(R u127 (R u95 Z1597 95) 127),(R (R Z2907 u119 119) u128 128),Z3980⟩⟩,⟨⟨⟨Z305,Z4099,Z305,Z305⟩,(R u18 Z1081 18),Z2064,Z3417⟩,⟨(R Z510 u66 66),Z1267,(R (R Z2302 u47 47) u61 61),Z3724⟩,⟨Z664,Z1443,(R u98 (R u82 Z2587 82) 98),Z3917⟩,⟨Z815,Z1643,(R (R Z2961 u123 123) u125 125),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4032,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z890 18),(R u103 Z1790 103),Z3015⟩,⟨⟨(R u40 Z360 40),(R Z4135 u115 115),(R u40 Z360 40),(R u40 Z360 40)⟩,(R u55 Z1139 55),Z2117,Z3498⟩,⟨Z557,(R u82 Z1323 82),Z2345,Z3813⟩,⟨Z719,Z1510,(R u117 Z2732 117),Z3944⟩⟩,⟨⟨⟨Z194,Z4051,Z194,Z194⟩,Z937,(R u117 (R u103 Z1881 103) 117),Z3196⟩,⟨⟨(R u1 Z408 1),(R Z4155 u115 115),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1196,Z2170,Z3591⟩,⟨Z612,(R u95 Z1368 95),Z2374,Z3861⟩,⟨(R Z772 u111 111),Z1545,(R u63 (R u55 Z2811 55) 63),Z3965⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4072,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1023,(R u98 Z1936 98),Z3323⟩,⟨(R u65 Z450 65),Z1226,Z2233,Z3639⟩,⟨Z638,Z1424,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3900⟩,⟨Z792,Z1606,Z2912,Z3984⟩⟩,⟨⟨⟨(R Z323 u39 39),Z4116,(R Z323 u39 39),(R Z323 u39 39)⟩,(R u18 Z1089 18),Z2077,Z3439⟩,⟨Z522,Z1280,Z2320,Z3737⟩,⟨Z669,(R (R Z1469 u31 31) u61 61),(R u55 Z2601 55),Z3922⟩,⟨Z819,(R u34 (R u1 Z1668 1) 34),Z2968,Z4013⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
