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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 3342701) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 35736342732817) (lf 12550758555) (lf 1843420)) (node (node (lf 112710479126669) (lf 100066027552796) (lf 112710479126669) (lf 112710479126669)) (lf 3288670217) (lf 630857) (lf 7584161841)) (node (node (lf 117108257235091) (lf 105565330604086) (lf 117108257235091) (lf 117108257235091)) (lf 11745419407) (lf 13557612686) (lf 139104664527069)) (node (node (lf 50031738707987) (lf 16643981413) (lf 50031738707987) (lf 50031738707987)) (lf 12685058197) (lf 53332287348761) (lf 3424567))) (node (node (node (lf 4765048839) (lf 3449251) (lf 4765048839) (lf 4765048839)) (lf 123705863938201) (lf 68723570810909) (lf 2007269)) (node (node (lf 11745239183) (lf 102265185058846) (lf 11745239183) (lf 11745239183)) (lf 1400875) (lf 1761479) (lf 134706483716275)) (node (node (lf 47830836371463) (lf 12483076154) (lf 47830836371463) (lf 47830836371463)) (lf 132503030849709) (lf 102158438020455122562727954) (lf 3326211)) (node (lf 120409073868939) (lf 100617327796375) (lf 1558295504352788506) (lf 3522881))) (node (node (node (lf 110511187370119) (lf 95667175669776) (lf 110511187370119) (lf 110511187370119)) (lf 1466531) (lf 7084401006900703232156) (lf 16712016041)) (node (node (lf 6493974569610265067656) (lf 12482723875) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7315234859) (lf 15638012041) (lf 139104933028083)) (node (node (lf 7895918115861830975622) (lf 14362001475) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 63225878470707) (lf 6241820755) (lf 3522841)) (node (lf 8117288054694580748428) (lf 66524816023577) (lf 51133398229021) (lf 3211601))) (node (node (node (lf 10403029131) (lf 95667712540696) (lf 10403029131) (lf 10403029131)) (lf 1368103) (lf 35738222010417) (lf 13429734148748914294828)) (node (node (lf 12013707411) (lf 16912449571) (lf 12013707411) (lf 12013707411)) (lf 1433647) (lf 6241755211) (lf 66528305946681)) (node (node (lf 828750302635278484) (lf 14630559834) (lf 828750302635278484) (lf 828750302635278484)) (lf 1482805) (lf 48934106587159) (lf 3162407)) (node (lf 10671546511) (lf 136901614182553) (lf 139103322218709) (lf 3375457)))) (node (node (node (node (lf 1204363) (lf 3359091) (lf 1204363) (lf 1204363)) (lf 53328528744465) (lf 35738222026805) (lf 1843360)) (node (node (lf 1171471) (lf 117658213859356) (lf 1171471) (lf 1171471)) (lf 89464347826477860678582280) (lf 1745097) (lf 132506990739632)) (node (node (lf 117108525703317) (lf 123157516910646) (lf 117108525703317) (lf 117108525703317)) (lf 35737416622121) (lf 6510157841) (lf 139104597410012)) (node (node (lf 87421711769739) (lf 133057014022256) (lf 87421711769739) (lf 87421711769739)) (lf 1499191) (lf 66526963769429) (lf 3359035))) (node (node (node (lf 11208302727) (lf 3219847) (lf 11208302727) (lf 11208302727)) (lf 106113677861009) (lf 103916399665309) (lf 15235342503)) (node (node (lf 11745222791) (lf 119857371365406) (lf 11745222791) (lf 11745222791)) (lf 11745468587) (lf 1646665) (lf 134156727894194)) (node (node (lf 100615582834835) (lf 136351925076026) (lf 100615582834835) (lf 100615582834835)) (lf 132503030849681) (lf 133605361361107) (lf 3514795)) (node (lf 51129237069845) (lf 35737953558581) (lf 120410684874907) (lf 3227973))) (node (node (node (lf 900812294115631238) (lf 9664225296) (lf 900812294115631238) (lf 900812294115631238)) (lf 434221) (lf 1581243) (lf 9150666052578913616040)) (node (node (lf 792721505079361672) (lf 1335363) (lf 792721505079361672) (lf 792721505079361672)) (lf 7315365933) (lf 1486229663507824650) (lf 139104664576181)) (node (node (lf 31338296188951) (lf 16241279043) (lf 31338296188951) (lf 31338296188951)) (lf 133602945179827) (lf 5973385237) (lf 3490077)) (node (lf 8117414157133615890572) (lf 136901614297269) (lf 53332555702301) (lf 3408215))) (node (node (node (lf 11476787339) (lf 10201096216) (lf 11476787339) (lf 11476787339)) (lf 11745435815) (lf 1441187618913386528) (lf 16980484301)) (node (node (lf 14161207443) (lf 105564793733166) (lf 14161207443) (lf 14161207443)) (lf 3288719375) (lf 7315628109) (lf 1693419987324829752)) (node (node (lf 1269787) (lf 136354072559706) (lf 1269787) (lf 1269787)) (lf 4094107701) (lf 1540278906820018198) (lf 3244331)) (node (lf 18144022470673) (lf 1531963) (lf 139103322218653) (lf 3514795)))) (node (node (node (node (lf 1105927) (lf 3539315) (lf 1105927) (lf 1105927)) (lf 88521357631633) (lf 68723570860085) (lf 1990883)) (node (node (lf 25840603750411) (lf 131951865233436) (lf 25840603750411) (lf 25840603750411)) (lf 15637749927) (lf 1876181) (lf 132506990739632)) (node (node (lf 17044108140563) (lf 133053121708086) (lf 17044108140563) (lf 17044108140563)) (lf 35737416605713) (lf 50033618231379) (lf 1139544861982818492)) (node (node (lf 102814874558603) (lf 138554706460786) (lf 102814874558603) (lf 102814874558603)) (lf 1396146674501828646) (lf 66526963769369) (lf 3506491))) (node (node (node (lf 13355835527) (lf 3441021) (lf 13355835527) (lf 13355835527)) (lf 7084274890716363292816) (lf 139100906021021) (lf 15570878630)) (node (node (lf 3288473615) (lf 131951999451166) (lf 3288473615) (lf 3288473615)) (lf 12550791339) (lf 4899528713) (lf 68727597867123)) (node (node (lf 118208171548823) (lf 119859653066816) (lf 118208171548823) (lf 118208171548823)) (lf 106114751733905) (lf 133605092909203) (lf 3293449)) (node (lf 86322065875085) (lf 66524816023607) (lf 120410617757850) (lf 3162439))) (node (node (node (lf 2885787659) (lf 15369109520) (lf 2885787659) (lf 2885787659)) (lf 1482915) (lf 1532087) (lf 15235375275)) (node (node (lf 3422724115) (lf 14631067738) (lf 3422724115) (lf 3422724115)) (lf 15906218155) (lf 14698520779) (lf 136905641074869)) (node (node (lf 84628054252200188107194376) (lf 123159664394326) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 133603213631667) (lf 14832804051) (lf 3490079)) (node (lf 1288047087694594062) (lf 136901614297257) (lf 123709890977997) (lf 3293529))) (node (node (node (lf 13624500363) (lf 10201374744) (lf 13624500363) (lf 13624500363)) (lf 11745419399) (lf 12953526449) (lf 139104396091565)) (node (node (lf 7748434236364146507923) (lf 123156980039726) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11142049619144025096206) (lf 13758980237) (lf 16712106168)) (node (node (lf 50029725442067) (lf 131956428636256) (lf 50029725442067) (lf 50029725442067)) (lf 7852236853) (lf 14430126230) (lf 3457327)) (node (lf 35736342749209) (lf 1414163272303001642) (lf 8265136760400524181660) (lf 3228003)))) (node (node (node (node (lf 2617368583) (lf 3252619) (lf 2617368583) (lf 2617368583)) (lf 123705863954577) (lf 68723839311925) (lf 958565)) (node (node (lf 9731956875) (lf 10603487262) (lf 9731956875) (lf 9731956875)) (lf 12416524425) (lf 14430052551) (lf 1666395641519816754)) (node (node (lf 30238650327059) (lf 12482797626) (lf 30238650327059) (lf 30238650327059)) (lf 62126769446929) (lf 50033618214931) (lf 3227907)) (node (lf 120407194820755) (lf 12416639155) (lf 51133398278171) (lf 3375425))) (node (node (node (lf 7305658333200028598407) (lf 83572547584016) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 417827) (lf 139101174472877) (lf 16712081641)) (node (node (lf 97316511015049) (lf 11677319203) (lf 97316511015049) (lf 97316511015049)) (lf 1417261) (lf 7047159881) (lf 68727597867061)) (node (node (lf 118208171532435) (lf 131954281152576) (lf 118208171532435) (lf 118208171532435)) (lf 7084346957107568115856) (lf 1089990970819895442) (lf 3326229)) (node (lf 103914386137229) (lf 35737953542169) (lf 68725987057755) (lf 3162443))) (node (node (node (lf 2885902347) (lf 138548129792016) (lf 2885902347) (lf 2885902347)) (lf 1482925) (lf 1499295) (lf 15839346858)) (node (node (lf 3422773267) (lf 16241279011) (lf 3422773267) (lf 3422773267)) (lf 12684992653) (lf 1663115) (lf 9150688575524852891828)) (node (node (lf 101715094446217) (lf 133055269191766) (lf 101715094446217) (lf 101715094446217)) (lf 8929061901273753084066) (lf 14832803989) (lf 3227941)) (node (lf 10805829783) (lf 136901614280857) (lf 121510733455517) (lf 3490139))) (node (node (node (lf 86321394720907) (lf 138548666662936) (lf 86321394720907) (lf 86321394720907)) (lf 3288670247) (lf 581699) (lf 1974385)) (node (node (lf 10182981059645284720658) (lf 133052584837166) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 11879702671) (lf 13624729743) (lf 1711436585663037532)) (node (node (lf 50029859659795) (lf 16107044965) (lf 50029859659795) (lf 50029859659795)) (lf 16443154611) (lf 66526426882133) (lf 3277107)) (node (lf 53330676293663) (lf 12685107379) (lf 6510321753) (lf 3309929))))) (node (node (node (node (node (lf 1138823) (lf 3211631) (lf 1138823) (lf 1138823)) (lf 53328528777233) (lf 102816351084699) (lf 15101296800)) (node (node (lf 112711552966797) (lf 102265050841116) (lf 112711552966797) (lf 112711552966797)) (lf 7046832169) (lf 696393) (lf 925745)) (node (node (lf 99516339626131) (lf 12214362166) (lf 99516339626131) (lf 99516339626131)) (lf 792729753094504590) (lf 7584096333) (lf 139104664527037)) (node (node (lf 50031738707979) (lf 16644874360) (lf 50031738707979) (lf 50031738707979)) (lf 16443220149) (lf 66526426882121) (lf 3506487))) (node (node (node (lf 79187223900077411688054791) (lf 3506553) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 106113677893777) (lf 68723570745373) (lf 15638225095)) (node (node (lf 10671480971) (lf 105563719991326) (lf 10671480971) (lf 10671480971)) (lf 32438747504683) (lf 14430036103) (lf 134706483585203)) (node (node (lf 47832447049751) (lf 15369453626) (lf 47832447049751) (lf 47832447049751)) (lf 97318524493969) (lf 120410953392339) (lf 3350935)) (node (lf 6862900449933387776138) (lf 12282290327) (lf 121510733439179) (lf 3547567))) (node (node (node (lf 92919001391241) (lf 100065222246416) (lf 92919001391241) (lf 92919001391241)) (lf 1859747) (lf 9298023808194401697964) (lf 136905372803273)) (node (node (lf 720655664502898824) (lf 12483584058) (lf 720655664502898824) (lf 720655664502898824)) (lf 4094042157) (lf 127556839325832) (lf 136905641320661)) (node (node (lf 7896026202252887867526) (lf 14630469699) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 63225610002451) (lf 7852433491) (lf 3244315)) (node (lf 8117414157133615939732) (lf 66524279021593) (lf 68725718605853) (lf 3162451))) (node (node (node (lf 11476770955) (lf 100065759117336) (lf 11476770955) (lf 11476770955)) (lf 30239724216359) (lf 11806208974138999439392) (lf 16980517101)) (node (node (lf 14161191059) (lf 16912769148) (lf 14161191059) (lf 14161191059)) (lf 26941189349415) (lf 761933) (lf 1693419988130267224)) (node (node (lf 828746454143238280) (lf 15369715802) (lf 828746454143238280) (lf 828746454143238280)) (lf 3825639475) (lf 1540279456911474758) (lf 3211559)) (node (lf 720663361889681550) (lf 7084382990303170461848) (lf 123709890928797) (lf 3408225)))) (node (node (node (node (lf 1335435) (lf 3391859) (lf 1335435) (lf 1335435)) (lf 53330676293657) (lf 35738222026797) (lf 15101296800)) (node (node (lf 17043571204107) (lf 119857237147676) (lf 17043571204107) (lf 17043571204107)) (lf 11879653543) (lf 1876169) (lf 132506990739632)) (node (node (lf 117110136348821) (lf 12214640694) (lf 117110136348821) (lf 117110136348821)) (lf 35737416622097) (lf 7584096273) (lf 139104597409980)) (node (node (lf 120407194837147) (lf 136355548954736) (lf 120407194837147) (lf 120407194837147)) (lf 31339772796967) (lf 53332287332377) (lf 3391803))) (node (node (node (lf 13355786375) (lf 3375485) (lf 13355786375) (lf 13355786375)) (lf 123705863905425) (lf 139100906021045) (lf 15571108038)) (node (node (lf 11745353871) (lf 123155906297886) (lf 11745353871) (lf 11745353871)) (lf 102815948431499) (lf 598087) (lf 134156727763122)) (node (node (lf 118207768879251) (lf 138550948364346) (lf 118207768879251) (lf 118207768879251)) (lf 106114751766673) (lf 120410819158163) (lf 3547567)) (node (lf 85837127663781805736280084) (lf 66524279136309) (lf 120960977617098) (lf 3260741))) (node (node (node (lf 900812294652502150) (lf 117657408552976) (lf 900812294652502150) (lf 900812294652502150)) (lf 10773348927599370633250) (lf 1581239) (lf 15906660555)) (node (node (lf 1204243) (lf 14362001443) (lf 1204243) (lf 1204243)) (lf 11879686315) (lf 14698520779) (lf 134706483601589)) (node (node (lf 48932092911641) (lf 16643981379) (lf 48932092911641) (lf 48932092911641)) (lf 102816485367955) (lf 7852499029) (lf 3359007)) (node (lf 1302559) (lf 106115288719513) (lf 68725987057693) (lf 3424599))) (node (node (node (lf 13624270987) (lf 117657945423896) (lf 13624270987) (lf 13624270987)) (lf 12282306727) (lf 1441187618644951072) (lf 16980484269)) (node (node (lf 12013756563) (lf 11677491246) (lf 12013756563) (lf 12013756563)) (lf 3154468903) (lf 7315496973) (lf 136905641238713)) (node (node (lf 32437673631771) (lf 138553095848026) (lf 32437673631771) (lf 32437673631771)) (lf 3825639445) (lf 118211661586583) (lf 3309867)) (node (lf 35736342749213) (lf 33539064487979) (lf 139103053717661) (lf 3539297)))) (node (node (node (node (lf 1006706695) (lf 3277173) (lf 1006706695) (lf 1006706695)) (lf 123705863954589) (lf 33539064438813) (lf 827491)) (node (node (lf 25840603750407) (lf 133051376877596) (lf 25840603750407) (lf 25840603750407)) (lf 12416589993) (lf 125358554317000) (lf 1990771)) (node (node (lf 30238650343447) (lf 136351656640566) (lf 30238650343447) (lf 30238650343447)) (lf 62126769446957) (lf 63227757764691) (lf 3162371)) (node (node (lf 120407060603019) (lf 138555109113976) (lf 120407060603019) (lf 120407060603019)) (lf 1396146674501828630) (lf 66526426767385) (lf 3522875))) (node (node (node (lf 11208417415) (lf 3506557) (lf 11208417415) (lf 11208417415)) (lf 8265006124671624741008) (lf 106115557138589) (lf 15168225446)) (node (node (lf 79724190736521) (lf 133051511095326) (lf 79724190736521) (lf 79724190736521)) (lf 11745452171) (lf 729161) (lf 66528306159701)) (node (node (lf 100615582834823) (lf 123158187999296) (lf 100615582834823) (lf 100615582834823)) (lf 132504104607913) (lf 133605361344659) (lf 3244303)) (node (lf 103914386186389) (lf 31339772715033) (lf 1810525) (lf 3211591))) (node (node (node (lf 1812062219) (lf 131951059927056) (lf 1812062219) (lf 1812062219)) (lf 1417385) (lf 1532079) (lf 15839543498)) (node (node (lf 1812127763) (lf 15033720928) (lf 1812127763) (lf 1812127763)) (lf 12685025453) (lf 13758980235) (lf 139104664330421)) (node (node (lf 84122774184073) (lf 14362124374) (lf 84122774184073) (lf 84122774184073)) (lf 133602945163411) (lf 16443416787) (lf 3522847)) (node (lf 1288047087694561294) (lf 136901614297241) (lf 139103322218715) (lf 3359067))) (node (node (node (lf 7453250302387237781643) (lf 131951596797976) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12282290311) (lf 12953526433) (lf 9298240007367613317292)) (node (node (lf 1220629) (lf 11677769774) (lf 1220629) (lf 1220629)) (lf 97318524510375) (lf 15906611405) (lf 16712007864)) (node (node (lf 32437539397643) (lf 133055940280416) (lf 32437539397643) (lf 32437539397643)) (lf 12416622771) (lf 14430027926) (lf 3522863)) (node (lf 53328528793625) (lf 1414163272303001626) (lf 9298154428528259072156) (lf 3309923)))) (node (node (node (node (lf 4764852231) (lf 3375481) (lf 4764852231) (lf 4764852231)) (lf 123708011454623) (lf 35738221912093) (lf 1876195)) (node (node (lf 87420906365063) (lf 10940039198) (lf 87420906365063) (lf 87420906365063)) (lf 15637881001) (lf 1646791) (lf 1666395641519685682)) (node (node (lf 47830836371475) (lf 117660227125306) (lf 47830836371475) (lf 47830836371475)) (lf 91882494582086001678942224) (lf 63227757748243) (lf 3260675)) (node (lf 102815008776331) (lf 12416639143) (lf 1558296054712647754) (lf 3408193))) (node (node (node (lf 22541666230281) (lf 85771570872336) (lf 22541666230281) (lf 22541666230281)) (lf 811043) (lf 139101174472861) (lf 16175145161)) (node (node (lf 97317584773263) (lf 11678277678) (lf 97317584773263) (lf 97317584773263)) (lf 3288703019) (lf 7047028745) (lf 112434528969722038816768052)) (node (node (lf 118209782145171) (lf 133053792796736) (lf 118209782145171) (lf 118209782145171)) (lf 1466419) (lf 1089990970954113170) (lf 3375385)) (node (lf 121506572181645) (lf 66524816023605) (lf 53332555816989) (lf 3195211))) (node (node (node (lf 5033385995) (lf 85772107743256) (lf 5033385995) (lf 5033385995)) (lf 1876141) (lf 1433759) (lf 15168258218)) (node (node (lf 5570256915) (lf 16241680498) (lf 5570256915) (lf 5570256915)) (lf 15906349229) (lf 14698504331) (lf 9298262528114529304756)) (node (node (lf 101715631349897) (lf 136353804124246) (lf 101715631349897) (lf 101715631349897)) (lf 8929043885775664726162) (lf 16443416725) (lf 3260709)) (node (lf 10805829775) (lf 106115288604825) (lf 139103053766861) (lf 3539291))) (node (node (node (lf 112709673787531) (lf 86871887822876) (lf 112709673787531) (lf 112709673787531)) (lf 3825541159) (lf 614467) (lf 925805)) (node (node (lf 10182981059645553156114) (lf 136351119769646) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 11745452199) (lf 1654982) (lf 1711436585663037500)) (node (node (lf 32437673615371) (lf 16108003440) (lf 32437673615371) (lf 32437673615371)) (lf 12685090997) (lf 48934106603545) (lf 3309875)) (node (lf 18143888220177) (lf 103916399648939) (lf 6510321697) (lf 3342697))))) (node (node (node (node (node (lf 1204359) (lf 3244399) (lf 1204359) (lf 1204359)) (lf 53330676293661) (lf 846779546229620890) (lf 15101296800)) (node (node (lf 918828891648401546) (lf 105563585773596) (lf 918828891648401546) (lf 918828891648401546)) (lf 3825541129) (lf 11953940565911115726914) (lf 132507057856689)) (node (node (lf 117108525670547) (lf 117659958689846) (lf 117108525670547) (lf 117108525670547)) (lf 1450033) (lf 6510190609) (lf 139104664395965)) (node (node (lf 85232590957988797898440714) (lf 16912449637) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 16443154581) (lf 48934106505241) (lf 3522871))) (node (node (node (lf 9597689991) (lf 3539321) (lf 9597689991) (lf 9597689991)) (lf 123705863938193) (lf 95509714816837451367415836) (lf 15638225063)) (node (node (lf 11745222795) (lf 10603749406) (lf 11745222795) (lf 11745222795)) (lf 32438747488267) (lf 1630343) (lf 133605898215603)) (node (node (lf 47832446984199) (lf 131953878499386) (lf 47832446984199) (lf 47832446984199)) (lf 132503030849705) (lf 133605092925651) (lf 3449251)) (node (lf 8043618172539877081226) (lf 828762948696850582) (lf 121510733439131) (lf 3178821))) (node (node (node (lf 110511187435657) (lf 102264245534736) (lf 110511187435657) (lf 110511187435657)) (lf 368681) (lf 9298023808194401697948) (lf 136905372803241)) (node (node (lf 792721505079378060) (lf 12885426211) (lf 792721505079378060) (lf 792721505079378060)) (lf 3288702989) (lf 1663051) (lf 136905641320629)) (node (node (lf 7896026205551422750854) (lf 15033172035) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 92487031301390908245950482) (lf 6241853525) (lf 3375389)) (node (lf 8117414157133615939724) (lf 94298575369917379513745432) (lf 68725987057749) (lf 3342675))) (node (node (node (lf 13624254603) (lf 102264782405656) (lf 13624254603) (lf 13624254603)) (lf 30239724199943) (lf 1441187618913452080) (lf 16175177933)) (node (node (lf 10403111059) (lf 100067235512366) (lf 10403111059) (lf 10403111059)) (lf 3288719403) (lf 893005) (lf 1693419988130267192)) (node (node (lf 828750302635278472) (lf 131956025983066) (lf 828750302635278472) (lf 828750302635278472)) (lf 4094074931) (lf 1540279456911474710) (lf 3309863)) (node (lf 1318945) (lf 9150449853405433594008) (lf 139103322218701) (lf 3440993)))) (node (node (node (node (lf 1335443) (lf 3424627) (lf 1335443) (lf 1335443)) (lf 53330676293649) (lf 35738222026781) (lf 1859683)) (node (node (lf 17043571204103) (lf 123155772080156) (lf 17043571204103) (lf 17043571204103)) (lf 12416524455) (lf 1745101) (lf 16175169712)) (node (node (lf 954862087519248530) (lf 15369420854) (lf 954862087519248530) (lf 954862087519248530)) (lf 62126769446959) (lf 1513271052548505616) (lf 139104597278908)) (node (node (lf 102814874558611) (lf 138554572243056) (lf 102814874558611) (lf 102814874558611)) (lf 31339772698647) (lf 66526963769417) (lf 3440955))) (node (node (node (lf 10134610055) (lf 3391869) (lf 10134610055) (lf 10134610055)) (lf 123708011454617) (lf 103916399599773) (lf 15571108006)) (node (node (lf 6420178585566483398790) (lf 10604027934) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 12550774955) (lf 5973286983) (lf 133605831098546)) (node (node (lf 87421443301511) (lf 12885450816) (lf 87421443301511) (lf 87421443301511)) (lf 132504104607917) (lf 133604958691475) (lf 3383707)) (node (lf 85837127663781805736280076) (lf 35737953558569) (lf 120960977617050) (lf 3293509))) (node (node (node (lf 1138699) (lf 119856431841296) (lf 1138699) (lf 1138699)) (lf 1384611) (lf 1581231) (lf 15906660523)) (node (node (lf 1543675923) (lf 14362632278) (lf 1543675923) (lf 1543675923)) (lf 12684992683) (lf 1679563) (lf 139104933028053)) (node (node (lf 84628054252200188107210772) (lf 16912449603) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 133603213615283) (lf 6241820693) (lf 3408159)) (node (lf 18144022454295) (lf 136902151184567) (lf 105181121531399715324264476) (lf 3490135))) (node (node (node (lf 11476885643) (lf 119856968712216) (lf 11476885643) (lf 11476885643)) (lf 11342766215) (lf 12953559225) (lf 15906480301)) (node (node (lf 14161240211) (lf 117659421818926) (lf 14161240211) (lf 14161240211)) (lf 3154468879) (lf 14832738507) (lf 16712106216)) (node (node (lf 50029859676187) (lf 15033213024) (lf 50029859676187) (lf 50029859676187)) (lf 7852204085) (lf 14430126278) (lf 3326251)) (node (lf 53328528793629) (lf 33539064487963) (lf 139103053652125) (lf 3162467)))) (node (node (node (node (lf 2617319431) (lf 3309941) (lf 2617319431) (lf 2617319431)) (lf 88521357598865) (lf 68723570860077) (lf 860261)) (node (node (lf 9961448974183116652550) (lf 136349911810076) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 11879653513) (lf 1630279) (lf 64329148424243)) (node (node (lf 47830836387863) (lf 138550679928886) (lf 47830836387863) (lf 47830836387863)) (lf 35737416572945) (lf 63228026200147) (lf 3187075)) (node (lf 120409073885339) (lf 1396146674501730326) (lf 103972048106303450790821912) (lf 3277117))) (node (node (node (lf 13355901063) (lf 3539325) (lf 13355901063) (lf 13355901063)) (lf 319523) (lf 139101174472885) (lf 1908841)) (node (node (lf 97316511015053) (lf 136350046027806) (lf 97316511015053) (lf 97316511015053)) (lf 12550758539) (lf 860233) (lf 68727329415253)) (node (node (lf 118207768879239) (lf 12885729344) (lf 118207768879239) (lf 118207768879239)) (lf 132503030800529) (lf 981902380739747986) (lf 3178773)) (node (lf 121506572230805) (lf 66524279136297) (lf 53332555817045) (lf 3293511))) (node (node (node (lf 2885804043) (lf 133050571571216) (lf 2885804043) (lf 2885804043)) (lf 1482921) (lf 1532063) (lf 15839543466)) (node (node (lf 3422740499) (lf 16107044899) (lf 3422740499) (lf 3422740499)) (lf 11879686285) (lf 1794251) (lf 9298276040563618513108)) (node (node (lf 101715094462613) (lf 15369683030) (lf 101715094462613) (lf 101715094462613)) (lf 133603213598867) (lf 14295916693) (lf 3178789)) (node (lf 1288046537603203086) (lf 106115288703129) (lf 123709890977949) (lf 3391835))) (node (node (node (lf 1155085) (lf 133051108442136) (lf 1155085) (lf 1155085)) (lf 6715398561535624495238) (lf 12953460897) (lf 925743)) (node (node (lf 15944596496403) (lf 15369355310) (lf 15944596496403) (lf 15944596496403)) (lf 11879702699) (lf 14832738445) (lf 2072701)) (node (node (lf 50031738724379) (lf 136354475212896) (lf 50031738724379) (lf 50031738724379)) (lf 12685058227) (lf 118211594469526) (lf 3244337)) (node (lf 35736342749201) (lf 1414163272302936090) (lf 9298167940976408625308) (lf 3342691)))) (node (node (node (node (lf 2617434119) (lf 3408249) (lf 2617434119) (lf 2617434119)) (lf 88521223381137) (lf 68723839311917) (lf 1908965)) (node (node (lf 9731956871) (lf 95668115193886) (lf 9731956871) (lf 9731956871)) (lf 15637749897) (lf 13490512007) (lf 1666395090623021106)) (node (node (lf 47832446984211) (lf 119859250413626) (lf 47832446984211) (lf 47832446984211)) (lf 106114751783085) (lf 102157552558725185994768402) (lf 3285391)) (node (lf 120407194820747) (lf 12282388647) (lf 1558296054712647706) (lf 3440961))) (node (node (node (lf 9740205152083657228297) (lf 86871082516496) (lf 9740205152083657228297) (lf 9740205152083657228297)) (lf 1368227) (lf 139100905971869) (lf 16175145129)) (node (node (lf 97316510998665) (lf 12214255651) (lf 97316510998665) (lf 97316510998665)) (lf 4094009387) (lf 15638012103) (lf 112434676543674628493180980)) (node (node (lf 118209782145159) (lf 136352327729216) (lf 118209782145159) (lf 118209782145159)) (lf 32439284441139) (lf 1744981) (lf 3424537)) (node (lf 121508719730837) (lf 35737953443865) (lf 68725718605909) (lf 3244363))) (node (node (node (lf 5033517067) (lf 86871619387416) (lf 5033517067) (lf 5033517067)) (lf 1876149) (lf 864793395251757214) (lf 1941613)) (node (node (lf 5570453523) (lf 16643981347) (lf 5570453523) (lf 5570453523)) (lf 15906218125) (lf 1679437) (lf 9298276040562678857908)) (node (node (lf 6789122479188201341064) (lf 138552827412566) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8929061900174174208146) (lf 1098999269653364884) (lf 3309861)) (node (lf 87421577519247) (lf 136902151184553) (lf 121510733389981) (lf 3244381))) (node (node (node (lf 112710479093899) (lf 10940022812) (lf 112710479093899) (lf 112710479093899)) (lf 7046766631) (lf 680003) (lf 7584194609)) (node (node (lf 86321931657363) (lf 138550143057966) (lf 86321931657363) (lf 86321931657363)) (lf 96218744414351) (lf 1654926) (lf 1711436585662906428)) (node (node (lf 50029859659787) (lf 16241279077) (lf 50029859659787) (lf 50029859659787)) (lf 12416622741) (lf 53332287348809) (lf 3359031)) (node (lf 35736342732825) (lf 12550824107) (lf 6510288929) (lf 3244397))))) (node (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (lf 35736342700049) (lf 1548349) (lf 15101296800)) (node (node (lf 918828892453707914) (lf 10469531676) (lf 918828892453707914) (lf 918828892453707914)) (lf 7046897705) (lf 1679561) (lf 16175169768)) (node (node (lf 99516339658901) (lf 119858981978166) (lf 99516339658901) (lf 99516339658901)) (lf 35737416622125) (lf 7584096329) (lf 139104127525053)) (node (node (lf 87421711769747) (lf 16913309820) (lf 87421711769747) (lf 87421711769747)) (lf 9002857885867424759956) (lf 66526426882073) (lf 3211577))) (node (node (node (lf 10134560903) (lf 3187075) (lf 10134560903) (lf 10134560903)) (lf 123708011454621) (lf 106115557187741) (lf 15637995687)) (node (node (lf 10671480967) (lf 117658348077086) (lf 10671480967) (lf 10671480967)) (lf 10994466657705893576714) (lf 14430036103) (lf 134156727894226)) (node (node (lf 87421443301523) (lf 133053390143546) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607919) (lf 118211795902611) (lf 3482023)) (node (lf 1286173) (lf 1515577) (lf 121510733373595) (lf 3195205))) (node (node (node (lf 756688309946753158) (lf 105562780467216) (lf 756688309946753158) (lf 756688309946753158)) (lf 434217) (lf 9298023808194401632412) (lf 132506789159081)) (node (node (lf 792721505079378056) (lf 12886237248) (lf 792721505079378056) (lf 792721505079378056)) (lf 7315267629) (lf 1486237360156401730) (lf 139104664576213)) (node (node (lf 1253401) (lf 16107044931) (lf 1253401) (lf 1253401)) (lf 92487031319405306755432466) (lf 7852466261) (lf 3391773)) (node (lf 8117414155484147122316) (lf 101717107974297) (lf 68725987057741) (lf 3359063))) (node (node (node (lf 10403045515) (lf 105563317338136) (lf 10403045515) (lf 10403045515)) (lf 10846892702916925472774) (lf 1441187618913452064) (lf 16175177901)) (node (node (lf 12013723795) (lf 102266258800686) (lf 12013723795) (lf 12013723795)) (lf 3288719399) (lf 630797) (lf 1693419988130136120)) (node (node (lf 828750302635262088) (lf 133055537627226) (lf 828750302635262088) (lf 828750302635262088)) (lf 7852171315) (lf 1540279456911376406) (lf 3408169)) (node (lf 18144022470681) (lf 9150449853405433495704) (lf 123709890863261) (lf 3490145)))) (node (node (node (node (lf 89070240874630) (lf 3506547) (lf 89070240874630) (lf 89070240874630)) (lf 88521357631641) (lf 68723839311931) (lf 1594329250314862626)) (node (node (lf 25840603766799) (lf 15369207836) (lf 25840603766799) (lf 25840603766799)) (lf 11342766217) (lf 1876173) (lf 16175136944)) (node (node (lf 1237015) (lf 131953610063926) (lf 1237015) (lf 1237015)) (lf 62125695688721) (lf 1728595) (lf 139104060407996)) (node (node (lf 120407060603027) (lf 136355683172466) (lf 120407060603027) (lf 120407060603027)) (lf 11437233557518980268054) (lf 53332287234073) (lf 3473723))) (node (node (node (lf 11208351879) (lf 3416479) (lf 11208351879) (lf 11208351879)) (lf 123708011454609) (lf 139100906021037) (lf 127558517047462)) (node (node (lf 1187857) (lf 15369224222) (lf 1187857) (lf 1187857)) (lf 11611234443) (lf 7047028807) (lf 2007157)) (node (node (lf 100615985504407) (lf 117660629778496) (lf 100615985504407) (lf 100615985504407)) (lf 132503030833297) (lf 120410953375891) (lf 3522823)) (node (lf 121506840682651) (lf 35737953558553) (lf 120960977551514) (lf 3342661))) (node (node (node (lf 1006739467) (lf 123154966773776) (lf 1006739467) (lf 1006739467)) (lf 1417379) (lf 1581215) (lf 15906463915)) (node (node (lf 1812111379) (lf 14630469667) (lf 1812111379) (lf 1812111379)) (lf 11611234445) (lf 13758980235) (lf 139104933028021)) (node (node (lf 84628054252200188107210760) (lf 119861129461846) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 133602810945683) (lf 7852433429) (lf 3440927)) (node (lf 1288047087694594070) (lf 101717107875993) (lf 123709890978005) (lf 3539287))) (node (node (node (lf 13624369291) (lf 123155503644696) (lf 13624369291) (lf 13624369291)) (lf 12282355879) (lf 12953559217) (lf 139104396091597)) (node (node (lf 14161436819) (lf 119858445107246) (lf 14161436819) (lf 14161436819)) (lf 3154436111) (lf 15906480331) (lf 136905574121656)) (node (node (lf 32437539397651) (lf 15369764960) (lf 32437539397651) (lf 32437539397651)) (lf 4094074901) (lf 118211594469526) (lf 3440943)) (node (lf 18144022437905) (lf 33539064422427) (lf 9298167940976811344076) (lf 3195235)))) (node (node (node (node (lf 1543626759) (lf 3342709) (lf 1543626759) (lf 1543626759)) (lf 123705863954585) (lf 68723570860061) (lf 893029)) (node (node (lf 87420906365067) (lf 138548935098396) (lf 87420906365067) (lf 87420906365067)) (lf 15637815465) (lf 1468213065706651654) (lf 1666395641519816786)) (node (node (lf 47832447000599) (lf 105565599039546) (lf 47832447000599) (lf 47832447000599)) (lf 62126769446953) (lf 63228026216531) (lf 3195139)) (node (lf 102815008776339) (lf 1396146124410372118) (lf 1794139) (lf 3350935))) (node (node (node (lf 13356032135) (lf 3383707) (lf 13356032135) (lf 13356032135)) (lf 352291) (lf 106115557073053) (lf 13282160193960214593576)) (node (node (lf 88520417992841) (lf 138549069316126) (lf 88520417992841) (lf 88520417992841)) (lf 6862972516324592599178) (lf 598025) (lf 68727329415221)) (node (node (lf 118209782161559) (lf 15369502784) (lf 118209782161559) (lf 118209782161559)) (lf 132504104607889) (lf 1089988771796639890) (lf 3277077)) (node (lf 103914386186381) (lf 66524279136281) (lf 53332555817037) (lf 3342663))) (node (node (node (lf 5033287691) (lf 136349106503696) (lf 5033287691) (lf 5033287691)) (lf 1876137) (lf 1499311) (lf 129757540335786)) (node (node (lf 5570224147) (lf 16107462768) (lf 5570224147) (lf 5570224147)) (lf 15906250925) (lf 14698504331) (lf 9298276040563618513076)) (node (node (lf 101715094462601) (lf 131955757547606) (lf 101715094462601) (lf 101715094462601)) (lf 6863008549520194945170) (lf 16443482325) (lf 3195173)) (node (lf 10805829787) (lf 136902151184565) (lf 139103053766869) (lf 3440987))) (node (node (node (lf 42333143965709) (lf 136349643374616) (lf 42333143965709) (lf 42333143965709)) (lf 1384489) (lf 869298094524989600) (lf 24562761774)) (node (node (lf 46731190542357) (lf 131953073193006) (lf 46731190542357) (lf 46731190542357)) (lf 11879702695) (lf 15906480269) (lf 68727329235005)) (node (node (lf 32437673615379) (lf 138553498501216) (lf 32437673615379) (lf 32437673615379)) (lf 12148170901) (lf 53332287348821) (lf 3162419)) (node (lf 53328528793617) (lf 1414162721943142426) (lf 1843297) (lf 3211625)))) (node (node (node (node (lf 4764917767) (lf 3424633) (lf 4764917767) (lf 4764917767)) (lf 106113677893785) (lf 68723839311901) (lf 1941733)) (node (node (lf 10671497359) (lf 100066161770526) (lf 10671497359) (lf 10671497359)) (lf 8560118009301034123400) (lf 14430052551) (lf 134706483716307)) (node (node (lf 30238650327047) (lf 123157785346106) (lf 30238650327047) (lf 30238650327047)) (lf 97318524526737) (lf 102158438002440724053245970) (lf 3293443)) (node (lf 120409073868947) (lf 12282388631) (lf 1558296054712582170) (lf 3506497))) (node (node (node (lf 84122371432583) (lf 10939924496) (lf 84122371432583) (lf 84122371432583)) (lf 1400995) (lf 139100905906333) (lf 16712016073)) (node (node (lf 97317584773257) (lf 12215148598) (lf 97317584773257) (lf 97317584773257)) (lf 3020251149) (lf 13490512009) (lf 112434676557187076642734132)) (node (node (lf 6715326495144419672198) (lf 138551351017536) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 63225878454323) (lf 5973385299) (lf 3490073)) (node (lf 6936696433977169445004) (lf 66524816023593) (lf 68725718605901) (lf 3342667))) (node (node (node (lf 9597722763) (lf 10200834072) (lf 9597722763) (lf 9597722763)) (lf 1026919682631073954) (lf 1581121) (lf 68726792233005)) (node (node (lf 10403094675) (lf 16644333688) (lf 10403094675) (lf 10403094675)) (lf 8707709976289488486540) (lf 630859) (lf 2039929)) (node (node (lf 720660063086346376) (lf 123159932829786) (lf 720660063086346376) (lf 720660063086346376)) (lf 8929061901273685835922) (lf 1761367) (lf 3326245)) (node (lf 10671579279) (lf 136902151184537) (lf 139103053766813) (lf 3318163))) (node (node (node (lf 95118293082253) (lf 95667980976156) (lf 95118293082253) (lf 95118293082253)) (lf 3825606697) (lf 811075) (lf 925801)) (node (node (lf 99516071190675) (lf 102266795671606) (lf 99516071190675) (lf 99516071190675)) (lf 11745452175) (lf 1622158) (lf 1711436585126035516)) (node (node (lf 50031738740763) (lf 16242221170) (lf 50031738740763) (lf 50031738740763)) (lf 16443187381) (lf 66526963769431) (lf 3408183)) (node (lf 53328528777241) (lf 12550824091) (lf 1585320401323098144) (lf 3309933))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc3e187831911d1 0xc3c420830d108d 0x265641b874a861f 0x26660e789978f32) (w 0x13f23b7c8210edd 0x20dc3cc499b80d2 0x25c42c88872933b 0x5fc0e7499f9316)) (q (w 0x268e03480ac9343 0x1e824d2c0a109f9 0x1ca43cf47a18e56 0x207a4d3c75108d6) (w 0x26ae3ce89a99042 0x26be23589ad8dca 0x247a4d8c02d09fd 0x184431549b382fe))) (q (q (w 0x26de41087e4936b 0x26543f0481f903e 0x26ee41b881a9373 0x1e224dec08909f9) (w 0x1f7c3ae49bf906e 0x12144e0c24b0f5a 0x27161a9800e9387 0x16aa4ddc9bb0ef9)) (q (w 0x125427d49c789aa 0x272e25084fa9393 0x208a4e6c2910c91 0x19c27e49cf8e52) (w 0x274e26b85af13a3 0x1d4a4eac4cd09f9 0x142c42b47538e56 0xbc27f49d792ea)))) (q (q (q (w 0x25942dd889093b3 0x277609189a093b7 0x13fa4efc40d1121 0xac445049e1892a) (w 0x27c27f49e3913a 0x279e04489e093cb 0x7e44f4c17f03a1 0x7e40fa884e93d7)) (q (w 0x9041aa800e93db 0x1dde413877693df 0x27c612583450eaa 0x11924f9c3b10721) (w 0xdfc36e49f5881e 0x7cc08981d293ef 0x27ee1b9835693f3 0x27f616682d10e15))) (q (q (w 0xfc44ffc9bf0f31 0x7e420784671403 0x87c11089329407 0x24cc2e9893e940b) (w 0x198c3434a079262 0x282e11686069413 0x12143ee88190f51 0x2836137862c8fbb)) (q (w 0x74a507c6c10d55 0x24aa508c469132e 0x245a213c93f084e 0x109e213843b0862) (w 0x284e416882f0fc5 0x2856227844d1139 0x3a50bc2211155 0x1cb44154a19919a))))) (q (q (q (q (w 0x1f9e3f487e69437 0x1c943c04a1d8f3e 0x1d2a50fc3950e4b 0x20bc3cd474b9436) (w 0x288e2348a21905a 0x1f84512c8370fa5 0x28a63948790944f 0x1d343c5c82f0f15)) (q (w 0x28a651487d89457 0x20aa468c8d1001d 0x238c0074a2d944a 0x231e463800e945f) (w 0x3a469c8d3001d 0x178424948c39186 0x132c2d74a318bca 0x1c9c3b84a338bb6))) (q (q (w 0x1dc641b877c8e4f 0x1b9a3bec9cf0dcd 0x1dc43cc49cf9356 0x1e0a51bc395146b) (w 0x1d441ca8a398e52 0x187c31087089477 0x28fe41087ca947b 0x290e2b38a418e9e)) (q (w 0x206c3e3c8370f8d 0x291e392874e948b 0x29263a88a39072d 0x1dca45fc8bf001d) (w 0x1df43e647738e56 0x24141d8895a8efb 0x176c2494a4b925e 0x24142bf8912949b)))) (q (q (q (w 0x20bc4164a4f9212 0x1ca6394875094a3 0x242449983b112e9 0xd1c38e87788ea3) (w 0x233412f471d8eb6 0x1e9424248cd92aa 0x187c310870a94a7 0x261c471825e94ab)) (q (w 0x295e33a863691c7 0x1c8e12587230ebd 0xdae242836b1381 0x1bc23afc4d70b5d) (w 0x287423449c18d82 0x296e05188c694b3 0x1dfa52ec0eb001d 0xe5c1f98a5f8f16))) (q (q (w 0x298e36086a894c3 0x1952532c06d001d 0x6640074a678c22 0x29ae41787d494d3) (w 0x18e44c64a6d8f92 0x29c625084fe94df 0x1a32539c63912ad 0x1dbc3c04a758cde)) (q (w 0x15640de810c8edf 0x1ac056410d8702 0x74a0dec4ff09f6 0x227447683819486) (w 0x103c20688968f03 0x224c206892694ef 0x21fc20f88fc94f3 0x29f64d381d294f7)))))) (q (q (q (q (q (w 0x1a9a53fc8bb001d 0x195a540c61b0c42 0x195e26682a90cda 0x1a3a541c5270ae1) (w 0x1bba542c28b0522 0x23ea543c61d0c42 0x257a544c8ed0afe 0x2a2e44689770b86)) (q (w 0x2a3616682db0cb1 0x1a3a547c4a509fd 0x9541f24a918c6a 0xc2c23543e587ce) (w 0x2036410880c87cf 0x20dc4044a938f1a 0x1a3254bc799152b 0x128c27f4a998cba))) (q (q (w 0x2a7614983389537 0x1bf454fca2108cd 0x2a8e417877e9543 0x286c4044aa59016) (w 0x2a9e28589569437 0x13fa554c9bf1035 0x294440e4aab806a 0x2abe37286f9155b)) (q (w 0xe42558c9ff07e5 0x209c389476f8ede 0x92c00087551567 0x2ade31a86e4956b) (w 0x1b9a55cc6b30dcd 0x1ac445a4abb8b22 0x202e417880a957b 0x1a6255fca951035)))) (q (q (q (w 0x22da404c72d1012 0x1c4c0004abd957a 0x1ac434d47138e2a 0xe544dd86e88e2b) (w 0x17d62a885f49377 0x2b061d783b110ed 0x23a2561c9ff07e9 0x1e4a562c8e50762)) (q (w 0xedc55d472b8e56 0x2aee4df882a8f27 0x2b1e036806f0cb5 0x13f2564c4d50a01) (w 0x1ac32d4acb89aa 0xec42354acd80d2 0x2b463318654959f 0x1c32569c6af0d31))) (q (q (w 0x1c2256ac6af080e 0x142c4584ad78cc6 0x2b6e1d888a295b3 0x1a7256ecaa71095) (w 0x175c5264adf8682 0x2b8651a8392949b 0x1c2252fca5f07e1 0xfca571c70f0706)) (q (w 0xcc40604ae58682 0x2ba624d84fe95cf 0x1a3a575c63b0d0d 0x155c3874aed860a) (w 0x1f0e41387c295df 0x209c3dc4af18f4a 0x29a653489688f73 0x16c2579c5d30c01))))) (q (q (q (q (w 0x18d43174af589aa 0x23dc185885295ef 0xedc49e4af9861e 0x2bf624c857295f7) (w 0x124c57fc5510c01 0x2c0e25085009603 0x2212582c5d10925 0x2ac27e4b07882e)) (q (w 0x296e0538a5a9613 0x1f52585c4cb0925 0x15442494aa39546 0x1bcc1bf86da961b) (w 0x173c5824b0f8dda 0x2c462c386e6960b 0x1cb6396882b0dfd 0x12140008ab30f49))) (q (q (w 0x1c141c186dc9567 0x936126800e9627 0xfca58ac4070e1d 0x5d44444b178e56) (w 0xebc4304b19929e 0x29642ff4b1b91ca 0x78c037850094b3 0x155c3534b1d8146)) (q (w 0x2c8629485ad163f 0x1bc2591c4d509f5 0x210a592c6ed0536 0x1c741254b27811e) (w 0x2ca64dc85fe8e3b 0x4540e74b2b839e 0x2cbe417874c965b 0x7d41f98a2b03a1)))) (q (q (q (w 0x18443534b31881e 0x2cd651583f49667 0x2cde1c98a4703a5 0x1c241bd82db04bd) (w 0x119a59cc6f1164a 0x273c2334b3b883e 0x166c39687d2939f 0x2cf619986888e5b)) (q (w 0xae01584bf0095 0x1f5259fc6390d1d 0x167c4d08b2f965e 0xc145484b4182fe) (w 0x2d0e0b581ce9523 0x2cb408a85811485 0x20e40f4885a968b 0x314012804a968f))) (q (q (w 0x12842ba404b8192 0x2d2e2dc859e9693 0x17fa4e8c06f13a1 0x203a513c59d144e) (w 0x2d363ec86970fd2 0x132439087970f7d 0x19a43294b4f8002 0x2d4e285884096a3)) (q (w 0x1b0c12f86670c91 0x7942334b558d96 0x28e651c87cc96af 0x291c1c94b598726) (w 0x17fa5adc1cf148f 0x74a3e5c7cb136e 0x2d762b289b79482 0x48c521ca43039d))))))) (q (q (q (q (q (q (w 0x2d8631e862c96bf 0x1e40614b6384d6 0x7b443f4b65812e 0x101c0e3887e96cf) (w 0x2da637c86fb0b86 0x16ec47e843110fd 0x1ebc2424b6b8b72 0x7940b088608f5f)) (q (w 0x17fc2b383a70292 0x20743f187c90dce 0x16e437c882d105e 0x1abc363855b11fa) (w 0x19cc1368b608293 0xdc3164b6d84be 0x2db41298b550c56 0x184435386cb0d8e))) (q (q (w 0x4dc4304b6d891a 0x2dbe51086fe826f 0x13f25b8ca1511d1 0x8b43044b738132) (w 0x23a420788e696eb 0x1f363f487cc96ef 0x182215ac2b513dd 0x155c3004b798456)) (q (w 0xd5c00482b696f7 0x2dfe10b860896fb 0x22725c0c4d9001d 0x1e8459d4b8388aa) (w 0x1e8c3c24b858fd6 0x15b401a85708f0b 0x13f401884fa970f 0x285422a8b769713)))) (q (q (q (w 0x112c5bb4b8b913a 0x2c5e0bf8b1696ef 0xada5c6c41707e5 0x2d8c1ab44038806) (w 0xb4415a867304be 0xe5c4724b8f8c22 0x18b41d082749723 0x2e421d0c61116aa)) (q (w 0x18f4316839f04c2 0x1dfc1d082530ce6 0x1bc5b4882d105e 0x3c5c7865b00ca) (w 0x19742b8810f01ce 0x22ec47a8b6d091a 0x155c2ad86cb0d5e 0x1b1c47e86ad0676))) (q (q (w 0x27121cfc6110d4e 0x196c316827509b2 0x184412982d116aa 0x20d43c283968743) (w 0x16e40a486f9021e 0x180447288f11512 0x18b424a826104d6 0x19cc12f863d0c56)) (q (w 0x23bc1cf88ed0742 0x23d45b6848d0cba 0x155c36586af1176 0x1b0c47d86ad0676) (w 0x184435386c711fa 0x16ac0378a5c8293 0x1ab42ab81491642 0x22ec3088b6d0d4e))))) (q (q (q (q (w 0x27c44e414991ea 0x2d4a1d0c841073f 0x13f45c4800f0132 0x112c47449c59176) (w 0x1a415a82b694bb 0x100e036840296a7 0xdc13582b516f9 0x1b74320862b0c5a)) (q (w 0x1ab432d837904be 0x19a433686110d4e 0x22ec0a4849309de 0x48c0e7414991ea) (w 0x2da6279860096ab 0x2df62928b6d8926 0x12143f688270f49 0x170c262872c8f4b))) (q (q (w 0x2e3e43f8a7b0cb6 0x7940f681c110fd 0x2e4e3ef88149723 0x2e5624286bd0f5a) (w 0x1f945cbca3f0ac9 0x2e6e27789ca9733 0x1904316828d0de5 0x124c336825e973b)) (q (w 0x1bc45cfc5530d8a 0x196a5d0c611173a 0x13bc3368009056e 0x18b25d1c4930a6a) (w 0x1aa25d2c64104d6 0x1c325d3c6c50692 0x1b0424985511672 0x3244204b398cd2)))) (q (q (q (w 0x1f8c2ff850b03ca 0x16e437c882d105e 0x14cc53285ae9753 0xa3c1458ba911de) (w 0x13dc316865b04da 0x23f432084ef09e6 0x154c3608b9f0926 0x197447a88bb0d5e)) (q (w 0x14d2532c6110292 0x23d45cdc4931736 0x184453286a901de 0x2e4c3da4ba98292) (w 0xdc400f84970d76 0x1be42b185650a0e 0x20dc417882b0f92 0x166c39687d30faa))) (q (q (w 0x23b4168865b098a 0x123429e85250ce6 0x23ac2cb85b91752 0x197434988f511e6) (w 0x23dc30881490a1e 0x16ba3dac6f50dbe 0x13cc336865b0806 0x1844294849309de)) (q (w 0x1ed435488ef0807 0x23f447b861114ca 0x22ec47a81491672 0x48c04487808f6b) (w 0x227424a81e509fa 0x115431588e50c0e 0x19045d284ef09e6 0x154c5cf84931746)))))) (q (q (q (q (q (w 0x23b42cb86111176 0x1f5647a814916fa 0x21fc53d85c30e59 0x196c4748221098a) (w 0xb44239839907c6 0x18145ce8ba104b2 0x14d424685510ce6 0x165c3ea86a901de)) (q (w 0x23f4308850f0cba 0x23c45be88bb1672 0x1ed647a81490f6a 0x16bc0368401056d) (w 0x13bc279866d0cb6 0x1ed447785290926 0x18440a488f51176 0x1ea63d484848803))) (q (q (w 0x5243088b9d173d 0x2e6a3dac8bb11ea 0x52407788f50b2e 0x1eac28184848fab) (w 0xdc435d8813100e 0x1f4c41b882b0df2 0x196c262859b0e5a 0x19cc47682d10afa)) (q (w 0x1f54246853d0a4a 0x23ac2dc87b50d52 0x143c32e869311e6 0x100436f88f70c22) (w 0x23d40a48b3911fa 0x71c5c744019176 0xff41fc82dd11d2 0x15542a8844907fe)))) (q (q (q (w 0xdcc29a835704be 0x2e7c35480ef0732 0x23c45be8b9d1742 0x143c32e85970802) (w 0x52459c88fd0c22 0x3a1ccc8bb11ea 0x1904036862d04da 0x13cc5cf865b0b5e)) (q (w 0x100c24986a909de 0xe6447785290a66 0x18440a488f51176 0x2e441cf84fc8733) (w 0x167428581691082 0x20dc3f187d30bfe 0x1be4416882b105e 0x23d435786dd070a))) (q (q (w 0x14d21cfc8fd0b72 0xe7c35480ef1396 0xe7e30885970a1e 0x13dc1cf89cb1511) (w 0x124c277866909e6 0x23dc0a4865d11ea 0xdc5c0439f8732 0x192432d862b0c5a)) (q (w 0x9d21fcc25305a2 0x18ac3168349094a 0x23da200c64904be 0x12943194403938a) (w 0x1364007826d0f6b 0x154c35484010806 0x5241cf852d07f2 0x22ec47a86110732))))) (q (q (q (q (w 0xe7e5a984fc8733 0xfe631589cd0c65 0x16bc0368b89001d 0x13bc32d84f30a66) (w 0x23bc30885290926 0x23d40a488bb0732 0xe645b688f08733 0x23c40a48aff11ea)) (q (w 0x18e437643998732 0x13641cf865a8803 0x18ca1cfc611001e 0xe7c201c4a513b2) (w 0x1aa433388bb0c22 0x1994249852d0aa6 0x18440a488f50732 0xe660bf8b8a8293))) (q (q (w 0x2dc21cfc6c10e11 0x19623eac1f7041a 0x2716150882d898a 0x2736473817f07ed) (w 0x167a4ecc6af0df9 0x1eb42424a6582fe 0x1ab41bc86dc8f5b 0x2b142334aff8d4e)) (q (w 0x7cc1058b709673 0x7e410683a096a7 0x2db6165868c8743 0x2392578caf10909) (w 0x23a25b8c8e708a2 0xcdc4204b7d88d2 0x2e060fc81f711d2 0x16c25c7c7e90fb1)))) (q (q (q (w 0x2e0c4734b918342 0x2db65b686589707 0xe4a3e9c99d0fa5 0xff44e6499d8246) (w 0xfc24e6c33b0542 0xff44e688e71716 0x2e0a4e6c33b0542 0x17fa5c1c16d02ea)) (q (w 0xf0409b4b85970a 0x1c2209bc8e9158a 0x23f25c9c6c70bc2 0x48c4724b9b8e12) (w 0x2e865c0868c973f 0xfee1fd82cd056d 0x124a5bdcb7b0d4d 0x23d45bd8ba3899a))) (q (q (w 0x2dee0a486110ca6 0x2d2a5d4c6350dc5 0x20ac3ec86fd0732 0x1e243c888370fd2) (w 0x16e41fe89cd11ce 0x1e26250856c8733 0x23f426a839911dd 0x1ab43578a670d8e)) (q (w 0x184432984c50d4e 0x1f665bd88f10292 0x23f241bcabb0df9 0x13b4477870f0732) (w 0x23c43ec849309a2 0x1a9c35788f516f6 0x194c03883fb098a 0x52453386110d5a)))))))) (q (q (q (q (q (q (q (w 0x18e434343999176 0xd76120835c8fb3 0x1b5213ac23d04e9 0x188436c46d58c42) (w 0x1b6e31086da8db3 0xada1adc24106b5 0x9041af42b7847e 0x1b5e31086d686bf)) (q (w 0xd5a1acc24106b1 0x18844fb43578482 0x1b7631086dc9177 0x19ca324c61d0c91) (w 0x9044fd46738c3e 0x27de22f8af8939b 0xfea4fdc5571625 0x8dc15343fb8482))) (q (q (w 0x18de30a8636854f 0x131a35ec6190d79 0x11ec26444c788f6 0x1afe30c86be8993) (w 0xd1a35dc6190d75 0x8e41a243478472 0x198630b8660868b 0x1472290c47d0a41)) (q (w 0x11f428f451d88fa 0x99e11a82668a3f 0x183a24bc479092d 0x185452b460f8476) (w 0x2a0e0958a8294af 0x27c2534c8df14d1 0x11ec5a749f18472 0x1c7e38f800095f3)))) (q (q (q (w 0x2390c7210001 0x1c6400047178e2e 0x638d80008e33 0x92a011c72f0045) (w 0x1d5c125471b8eaa 0x1d563ac824a8e5f 0x92a3abc75b0495 0x1d9c144424b8eba)) (q (w 0x1d663d384848513 0x19da242c7ab0909 0x200c33b475b900a 0x1d1e41787468cef) (w 0x1cfa39ec8210e79 0x1fa43a4473f8fd2 0x1d063d187408e93 0x1fb2011c7a30045))) (q (q (w 0x209c3d8475d904e 0x1d8641387608ecf 0x1eea3d1c8290fdd 0x20a438b47a79052) (w 0x1cbe414872e8e2f 0x1fc23acc8290eb1 0x206438c47ab9032 0x1d5640c87548e33)) (q (w 0x23d4c8190f51 0x201c3ab4001900e 0x121640384848eaf 0x1f42398c7df0e61) (w 0x1f7c38f47b18fbe 0x1eb63ef87ac8e3f 0x1db239cc7970e71 0x1e5c390476d8f2e))))) (q (q (q (q (w 0x8f611e800e8e43 0x3a128c251001d 0x8fc00742438486 0x906120800e847f) (w 0x3a127c24f001d 0x226c00747979192 0x1f4646d800e8f77 0x3a3efc8d7001d)) (q (w 0x237c00747e990fa 0x3e41f800e8fdb 0x97a003c00704bd 0x3412f400b8016) (w 0x184c23f860e801b 0x183e31089fa84bf 0xd5a3f7c1f31689 0x133458047f184e6))) (q (q (w 0x184432988f50732 0x1e2c1f948038292 0x201e0ba8b8c900b 0x206600580070481) (w 0x2cea410c40d08cd 0x3bc35448278782 0x1e8423448298a6a 0x20fe22c889c905f)) (q (w 0x1dea43ecb2f03a1 0x103c1f9489b8e3e 0x1b9c52285649193 0x236e0b583f291af) (w 0x20143a648df881a 0x27ee3c28392900b 0x2c7a580c16d16a9 0x154c3564b138aa2)))) (q (q (q (w 0x74444e4b1f8d52 0x2d3e20e8722968b 0x167a5bdc4c509f9 0x170c0ba86ff145a) (w 0x12541fc4b8d882e 0x103c1e084669757 0x2ebe5b78468975b 0x181a5d8c7210fe9)) (q (w 0x1d2c0e84bb3844a 0x26ac374474b8dfe 0xc1431a8bb588d6 0x29fa5dbc68d0d0e) (w 0x2ee6005800d000e 0x1a3c32e8305175d 0x2e5a5ddc6390d0e 0x2e7a5cbc74f0b0e))) (q (q (w 0x29fa5cfca150896 0x1be25dec13b027a 0x1be25dfc6971436 0x28b42ce4bc18cba) (w 0x167453685649787 0x2f1628b8587022a 0x119a5e3cb830b39 0x145c4768571026e)) (q (w 0x20ac3d08a25178e 0x23a453d86fd106a 0x105c41586fc826f 0x11242ce88e7144a) (w 0x1e244764bc79706 0x79409b8bc70a2e 0x23f4358887f0c12 0x200c47c88fb0b66)))))) (q (q (q (q (q (w 0x173c47785e30aa2 0x4de47a84930bc2 0x167246bc11711ad 0x23a45c18b3b0fa6) (w 0xe9c30481e508e6 0x266459d47d38a2e 0x11cc0ec88e9113a 0x182408781e51706)) (q (w 0xe9c3e988ed0ae2 0x16cc40188f90de2 0x23f42e788ef0aa2 0x155c2f1887f0bc2) (w 0x4de09b88f50926 0x23d41eb83dd1771 0x11ce597859c83b3 0x2274430816d165a))) (q (q (w 0x17860f2821b045a 0x1bf23e9ca990dfd 0x2a6620b81751786 0x1a325e1c99708cd) (w 0x4dc3004bc78cce 0x2f261a08b5a826f 0x170c20f8a230df9 0x10c43864a238d62)) (q (w 0x2f3616886729797 0x2f463298bcf8cb6 0x8ac3d0882710c1 0x288c37e830f106a) (w 0x1ac447485c3083e 0x4545cb430f83ca 0x2e5e08b8564904f 0x1a5a46bc3b711ad)))) (q (q (q (w 0x2f563068bd38d5e 0x1b9a5ebc7ad0ff1 0x1e8440d846715aa 0x1ffa5ecc7cf0f8e) (w 0xb245edc6610f5a 0x1cbc3fb863697bb 0x2ec65d8825e8fef 0x29fa5efc06b14fd)) (q (w 0x16a62d489d11712 0x2f861c986950dcd 0x2ee254cc5c31531 0x1c24386866b06f6) (w 0x23d43668b250de2 0x2f960b485ac97c7 0x2f425f3c6cd0e11 0x5a45aa4bd189aa))) (q (q (w 0x2fae287857097d3 0x2fb60b685c30b39 0x2e6e35786b11735 0x1b625f7c3830e1d) (w 0x20343eb4bf18706 0x2d365a6859a97e7 0x2fc63848bf10e1d 0x29625dcc8f51771)) (q (w 0x2bc428f4bf5840a 0x16cc5b5870e8a3f 0x2fde143863696d7 0x124a5fcc1310ae1) (w 0x1c3c5fdc5eb0bda 0x21fc474843b17fb 0x2ffe47a81ed03f2 0x1a72600c6230d0d))))) (q (q (q (q (w 0x143c2cd4c038c1a 0x301e262859a980b 0xe64308850f0ca6 0x1a34169870e9813) (w 0x30365a985fe9817 0x119a607c20b10c1 0x3a429c4c118416 0x127c609c5730ada)) (q (w 0x1ff63fe8660982b 0x167260bc63b0c55 0x97c34c4c198a1e 0x307624f862a9837) (w 0x23a260fc4bd0d0d 0xcdc3474c2188d6 0x30963088afe9847 0x1af2613c6110ca5))) (q (q (w 0x1a9a614c6e906da 0x1b8a615c6c70a4a 0x127c3184c299852 0x30be36486a8985b) (w 0x158c2b380d70a41 0x124c294839881af 0x2fdc3734c3191ea 0x10f45dc4bf78dc6)) (q (w 0x1a5c06e851c9867 0x134432940dd8d32 0x10cc0054c358cca 0x30e63318c1e986f) (w 0x17fa41fc83f1589 0x30ee37e8a139426 0x30f62338a1d0bfd 0x23d461284890731)))) (q (q (q (w 0xe6424f856c987f 0x2bc657880dc9883 0xa7a621c2cd056d 0x1d94133429f8086) (w 0xb442438672988b 0x1844613865b0292 0x18cc25e862c988f 0x2e665cc85fe9893)) (q (w 0x31a5fac40d17e9 0x18d46114c4b860a 0x129e2538572989b 0x313e364834d0d51) (w 0x314609a812b14fd 0x314e2d780ed0a6d 0x27d262ac2270c0d 0x301262bc317077e))) (q (q (w 0x30166238c3f098a 0x30525e0cbc10d0d 0x43c5f54c158912 0x30fe12f869697d7) (w 0x2eda5f5cbeb0b39 0xa841f84c598cc6 0x17742ec849298b7 0x196c2798bcc8bb3)) (q (w 0x1da415345dd8ca6 0x198c3ec47698eaa 0xd0420683f2979b 0x116447488e711ca) (w 0x9d262ec44f08aa 0xde316862b006e 0x18b45ce86f30736 0x3186332868698bf))))))) (q (q (q (q (q (q (w 0x18aa631c6650ca5 0x18fc60e4c658c7e 0x319e2ab8b0e983b 0x2c3a634c6390802) (w 0x2ee2635c4890c86 0x1b3c37982d30526 0x2b5c31c870f0d12 0x314c2d54c6d8cc6)) (q (w 0x19ac546870e98a7 0x31be1ef86f2951b 0x16b2638c40f08cd 0x103c2344c73831e) (w 0x31de31c8c5e98eb 0x2d4263cc43b0e1d 0x10bc3874b5189a2 0xa4c3474c7b8cd6))) (q (q (w 0x1a1c3338bb918fb 0x2fae5f581ce98ff 0x20b2640c3830db5 0x18345dc8b4d0596) (w 0x317c35786cf0526 0x100434485b30de6 0x145c3318c6d0c72 0x31b621f870e905b)) (q (w 0x97c5e94c838cd6 0x1c345928c3297a7 0x32161e886f29867 0xa4c3794c878c82) (w 0x322633186450d12 0x1802607cc0f11d1 0x123409b4c8b8b66 0x188c3294c8d8912)))) (q (q (q (w 0x10f421f8bb8991f 0x29662078a589923 0x16cc2dd8c8310fd 0x3256205871a9927) (w 0xda5d0cba10bfd 0x184462f4c97973a 0x524526839e9933 0x103c5dd4c9b91ea)) (q (w 0x1c34648887e993b 0x1c3264fc5b30b76 0x8144744ca185b6 0x32445dc887f0872) (w 0x44c0e74ca386f6 0x329e2d986fe994b 0x2f062dc882b1781 0x2ee40ec83d9181d))) (q (q (w 0x303e03f80c083b3 0x1bb437986c518fd 0x32a6338870a98ff 0x3072414c8290d4d) (w 0x133427d4cab8c22 0x2722657c4a1195b 0x1ad43ac4cb1898a 0x140c24b86f90f66)) (q (w 0x13ea659c4ab0cf6 0x32c42cd4cb5898a 0x32de3e38a250ac6 0x2f442ee848d18a5) (w 0x135427d86390c46 0x32ee33284929973 0x16c40b481df1689 0x1d4c3e385630a1e))))) (q (q (q (q (w 0x2242ff87eb0fc2 0x2d16250862a83bf 0x125a265c4cb1395 0x1c8457c87b70902) (w 0x167400f805b01a6 0x34e2b285630b36 0xada65ec4d909f5 0x9e44e14cbf85a2)) (q (w 0x31445de813e9387 0x13fc293802d03c2 0x305425084930ae6 0x1a3209fc8f50f12) (w 0x26c42b94bbd8c9e 0x136409f49b18946 0x4fe2cb8caf1396 0x124c660c5eb17c5))) (q (q (w 0x27404c8a7e9987 0x294c3dc84c8998b 0x1afa664c4df198f 0x332e34b869d06ce) (w 0x15f42bb805b1991 0x289465b859b0b3a 0x145c47588f30fc2 0x30362c08c0c9993)) (q (w 0x141c3d486b5177d 0x1eac33b825f0cf6 0x16c26487bd0f4e 0x23cc2cd859d09be) (w 0xf7c61046b591d6 0x1be435786f1074e 0x2f4a3d3c67b0d06 0x23dc33b84010f46)))) (q (q (q (w 0x159400f8cb28f53 0x1ea43d385fd0ac6 0x1e8451f880d1056 0x1ad43ed87d7144a) (w 0x23cc6648c0d10c2 0x330a2fec51711d6 0x331c43f849b09ba 0x131402d8b8309f6)) (q (w 0x16742be85770d6b 0x23d45128cb70b36 0x16723d3c8eb11e6 0x23cc47a859b0d6a) (w 0x19ac38546b591d6 0x7660ec8ca30f53 0x124c44e866917fd 0x13f42ff849b013e))) (q (q (w 0x131429e857709f6 0x1ad647a859b0d6a 0x204c3f9825f1995 0x23a23dec4850f5a) (w 0x12545cf84ff0742 0x15dc2ff85630aca 0x1f5c51f880d0f7a 0x141c28588410d6a)) (q (w 0x23dc3d387e10a06 0x23cc2fe88fd105a 0x23e428b86df11d6 0x4fe478813f11da) (w 0x23b42fec4a11645 0x29345f18c528d6b 0x154c4e347a791ea 0x32e43768b0f0aae)))))) (q (q (q (q (q (w 0x23d427d849b0f4e 0x16045cb47a789aa 0x1ad42af87a6905b 0x331209fc13f11de) (w 0x13f462985ab0a56 0x29345f384928d6b 0x26c45ef84fe8f4f 0x331a5cbc4a11396)) (q (w 0x74c44e405b80b6 0x29ee53d8bae977f 0x332a5d7c5d90b5d 0x7c24b48139026) (w 0x28fc00fc5650ac6 0x2f4e262859b0fae 0x12845cb80e90ae5 0x5fc0ea4b978f12))) (q (q (w 0x2e7c224875311ce 0x158c474889d0f9e 0x125404483a1013e 0x1ecc5e984fb09fa) (w 0x210437186b30eb2 0x142c28385030cfe 0x32dc3f0881b0bfe 0x2e5c4768a890a2e)) (q (w 0x23ec47888eb11e6 0x2efa359c8f9027e 0x2efe044810f03c2 0x2f4e249866917e1) (w 0x23ba069c51701a5 0x2f02359c8f70d66 0x266c32d4ba99752 0x2ea25efc4d91783)))) (q (q (q (w 0x1e8c61f4ba99036 0x1ac45d48677152a 0x2b125d4c5170cf2 0x1ba444e8a1508b2) (w 0x1f8440d86351742 0x23f43318cb71412 0x23b454485171752 0x23c447786b3172e)) (q (w 0x1ace47c813f11f6 0x2d9a562c49b09f5 0x23a435a8a150bb2 0x77c3ea83a11082) (w 0x13ec27e84950936 0x17f454488ed11ea 0x1acc26a813f11e2 0x15cc6288860827f))) (q (q (w 0x133463141df8b22 0x2f7c4d88a7e8d67 0x16bc07685a88d6b 0x9d22d4c4d5138e) (w 0xa4401783a114ba 0x2976319862b09fe 0x17fa5b3c6b10df9 0xc5c391481f903e)) (q (w 0x48c0e94ba18626 0x2f8e28b8cb69753 0x27c25f3c1491811 0x14b4249436386c6) (w 0x29fc5ffc39913e3 0x302647a84a50936 0x13fc31f8bff1989 0x2f7c2668c09136a))))) (q (q (q (q (w 0x210447a8611188e 0x4fc47888f70a16 0x2dde2288b7697ff 0x30363d688150d75) (w 0x309a5ffcbff11f5 0x30ac0a48493099a 0x308630888f51956 0x5244148b13073d)) (q (w 0x26d431f8c2b9936 0x30844768563092a 0x1b043088b330a1e 0x76261fc7e10f8e) (w 0x30fc2ff86f1164a 0x22427f41d98d82 0x159c4f381d2987f 0x23ec0ec8bfe93cf))) (q (q (w 0x20a20ecc13f11e2 0x19ec24486f90d5e 0x13644158c0907f2 0x18446238a25099a) (w 0x165c47b88f5180a 0x1354623467b91fa 0x2e5c33d88ef180b 0x19ee09f81d90dbe)) (q (w 0x184462085310d69 0x158a620c13f0d6b 0x20a428784891756 0x126c5f34bab8d4e) (w 0x1abc3718635136a 0x1f1c51289a91756 0x23b447a87e10fca 0x2eae30885970dbe)))) (q (q (q (w 0x30240a484cd0ca5 0x17fc5ef8a5d0936 0x30c252ec6111756 0x184426a8b51158a) (w 0x23c46208a5d11de 0x76609f867b03b2 0x151e1b885471819 0x29fc33dc4d909f9)) (q (w 0x4ec2b84a5d998a 0x1b0c3534bab8a62 0x1bfc2a386f897cf 0x13fc24e8a5c8a8f) (w 0x49c0af4a5d998a 0x14cc0cf85b09863 0x18446108c2a9883 0x1b0437686c10c7e))) (q (q (w 0x2ffe47d813f17fe 0x76436f8b971511 0x32620eccbff11e2 0x4fc47d8bff8c72) (w 0xbc3194c2183b2 0x302429684ff14fe 0x18443598bdf0926 0xd5a53fc39911ea)) (q (w 0x18f459e4c0986ea 0x2e2c22c8b38967b 0x279a59cc8e9113a 0x2dc24f3ca15173e) (w 0x74c477817f0246 0x13ec04484d503a2 0x2ddc2344b7189fe 0x1a3c091830511ca))))))))) (q (q (q (q (q (q (q (q (w 0x2dc424a84bd0ace 0x23f44f388e91672 0x1f1c3f587530f42 0x2a2447685ff0fc2) (w 0x2ce635a8a7f0dbe 0x5fc2cf8b2f03a9 0x11245cf88e716ef 0x1354474889d11de)) (q (w 0x2241d0809f098a 0x1f5442084ff09f6 0x227407f8c309717 0x199c5c083351772) (w 0x2e2c25e8c1f0d1e 0x218402281e514ba 0x2ce43ea884116a6 0x23c435a88ed14fe))) (q (q (w 0x297661081d9027e 0x1fac3a98bbf0ae5 0x13ec03581df0bfe 0x77e53f849909fe) (w 0x23a462c8b71107d 0x1d4c3f087c713ce 0x1b7c54485ff0fd6 0x29fc61c81df11da)) (q (w 0x20fe331868c83bf 0xe8447489e7866e 0x1f544208c3909fe 0x308452e8a7f03be) (w 0x4fe09f88f103b2 0x34a0ecc4ed1619 0x17fc3f087c7144a 0x77e26f8af881a7)))) (q (q (q (w 0x16a21d0c7ad1029 0x16e447787d58b66 0x210647e88f1027e 0x4fa52ec4a50a01) (w 0x13542d747d58faa 0x1ed2544c18b14ff 0x14cc6394b0d84e6 0x9cc25286309673)) (q (w 0x15cc074878896a7 0x2e5c4764b818942 0x3b40728b489717 0x2efe10e81c2972f) (w 0x194c32a84d9056d 0x198c6498b6b1843 0x4fc2fc88f096d7 0x2ee414786309857))) (q (q (w 0x124c367863f0986 0x23d46498cc11866 0xa3e2dd887f0b66 0x1abc618c81b0dc5) (w 0xa4400f8c9f0f8e 0x18cc31587670c6a 0x2fc4254864b14a6 0x23ac47988f517a6)) (q (w 0x145c2da85b70b66 0x1b8a619c8fb11f2 0x1e8440e84690d02 0x1a5c47488111016) (w 0x1c3c5cd84070876 0x12241fc860d0c96 0x21fc2d988f51866 0x145c478813f0b76))))) (q (q (q (q (w 0x210447788f91716 0x133414788fb11ee 0x4fc42088ef09f6 0x1d9c00f428f91e2) (w 0x10ec5be476794a6 0x1abc386881d880e 0x19fc34187bd0dc6 0x1e84405881b0a0e)) (q (w 0x158c3e787c90f8e 0x23ac479828f092a 0x16d42db86f50b66 0x23c409f85bb10fe) (w 0x23bc47c8b8b0a2e 0x203a147c8f71082 0xc1440e47bd8f9a 0x18f440886890f42))) (q (q (w 0x1c3c3578c910d2e 0x2dac3318ad70c1a 0x16ec43f85b3051e 0x2e2c28b88f1027e) (w 0xa3e42088ef11f2 0x207632083e10de5 0x4fc47885f9051d 0x126c632428f8faa)) (q (w 0x2df6542862c8bf3 0xa445dc4b8b8c7a 0x126c62483790c56 0x18441cc86ad0d4e) (w 0xe7c2fc81488733 0x19fc61441498c22 0x1eb43e388151036 0x52447d85070ece)))) (q (q (q (w 0x1ad447683990a1e 0x23cc3088b6b11ee 0x1a4c37a85b311d6 0x4fc64985b50b6e) (w 0x210414788f111de 0x13fa0a4c7d51856 0x17ec0a4428f893a 0x159209fc8f1027e)) (q (w 0x61c0f141498a2e 0x127628b85628733 0x4fc283c2250c11 0x1d9e35889ce8bf7) (w 0x1f5608a851716b9 0x6fa420c601027d 0x182409f48f18866 0x166c536856891e7))) (q (q (w 0x4fc574813696d7 0xb429c856e9737 0x15be24c81bd000a 0x28fc2cd8cb10ad1) (w 0x74c3a6874f14d6 0x15bc47681150a2e 0x23bc09f8c8d0d26 0x6f22b7c089113a)) (q (w 0xd1a615c4991362 0x1de459b84670832 0x114400088e51636 0x167c473851902fa) (w 0x13140088b410b36 0x22e447584fb037a 0x26543cc874d14d6 0x2274430811503a6)))))) (q (q (q (q (q (w 0x15bc61588ed0936 0x23a44308b9b0112 0x79411382130442 0x175409b88ef11e6) (w 0x4fc42085b30bce 0x272a000c5fb11fa 0x42f9801189da 0x15be09f8c8d0c02)) (q (w 0x2c3a2fdca2907e9 0x23dc18788fb191e 0x13b427d8b690d26 0x23d464686010be6) (w 0x170c47985170bc2 0x23b443f88fd11de 0xc3e000813f0ade 0x1a3447d83051445))) (q (q (w 0x1784474830f18d2 0x2da42b788ed0a2e 0x23cc0f286010be6 0x4fc64688ef0b86) (w 0x1a4c000887f11ea 0x168c2b6430f91fa 0x174409b849909f6 0x126c591456f827e)) (q (w 0x18042e881370bc3 0x23a209bc13f061e 0x17cc300430f94f6 0x200c2438001191a) (w 0x174609f813711f2 0x15be09f86010ade 0x4dc47c8c050ba1 0x21063218c7e8ef3)))) (q (q (q (w 0x22742c381150f01 0x794116821b10c2 0x1974182830f11da 0x12f460f80890d1e) (w 0x23f427d84fd092a 0x210447d84d503ca 0x200c000856f0ef2 0x182409b88f90ba2)) (q (w 0x609f86010b66 0x126c62e8b711139 0x16743ed87530e56 0x23b428b81e51706) (w 0x16cc30488ef182a 0x17a443f88f91462 0x409f88f50c02 0xc3e31d8a08826f))) (q (q (w 0x22742cf8b2f16e1 0x13ec5c181db098a 0x1ad424d88ed09fe 0x79409b880311de) (w 0x17a443f85b30c12 0x4de000813f0c02 0x409b85d30b51 0x1b3c3784001827e)) (q (w 0x4fe2ab8492826f 0x2cda2b7c4750c11 0x1b2438645a98226 0x1ad630886a88ba3) (w 0x16723bcc4f10109 0x18441fc478182ea 0xcc074823c87f3 0x210628589089007))))) (q (q (q (q (w 0x220243fc4d5120d 0x16e42dd89150862 0x239e28588429173 0xdaa477c5b914b1) (w 0x9fc16284e70a92 0x22fa1b5c1ad0356 0x172c5c248f3830e 0x23de355891091eb)) (q (w 0x244a47dc4c51395 0x4c443148fd8782 0x17dc4898a4f0b22 0x2966308865a9447) (w 0x31d2479c18911e5 0x1ac447b4a7b96de 0x239c48748f78d5e 0xf0461e4b0f9212))) (q (q (w 0x5ec3904b1b8b22 0x10642334b6982ee 0xdb437e4b718776 0x1c6a5c1c41908ce) (w 0x31d25c2c3070612 0x124a5cdc40f1586 0x18042f1c5e70bc6 0x30162dd8bf48bcf)) (q (w 0xee620483b908cd 0x30ae18383090495 0x22fa619c4cd1349 0x30e6486800d0016) (w 0x289a61ec6b10d2d 0x1c61c4c478b76 0x314605285009873 0x240262cc6071211)))) (q (q (q (w 0x2eb64898863175a 0x227a62ec2ff09f9 0x3b42d54c6388b6 0x10f43864c658b5e) (w 0xe0608a838098e7 0x9a43164c7f8112 0x323e2078766991b 0x158a648c0ab09fd)) (q (w 0x30a2649c5a114da 0x243461c43a18742 0x30e64e888be9853 0x30a264cc18d0385) (w 0x326264dc4370866 0x37c0e44c998206 0x130402540df838a 0x1c3a025c0c9053a))) (q (q (w 0x22fa64fc2d305ae 0x2f3a651c09d0132 0x1aa25e7cc270c22 0x1a32659c34d0d8a) (w 0xb640424cb785a6 0x30e265cc1c10386 0xf6c6144c3981ca 0x5b40e84cc187aa)) (q (w 0x331624d84929987 0x80c43d4cc99466 0x333605684fc9997 0x1bb2667ca4d0b59) (w 0xd0434c4c6798ce 0x20f456c88aa99a3 0x1a5c552839495b3 0x1bb437986af074e))))))) (q (q (q (q (q (q (w 0x15b4401857299a7 0x18d413089ba99ab 0x11a24ddc62b0c66 0x28dc2354cd79586) (w 0x336e073824099b3 0x1ab4353837906ad 0x33661d78cd899bb 0x18ac319829104e9)) (q (w 0x33860c481e299bf 0x338e206820108d1 0x2a3a672c0fd02c1 0x32fc3294ce7814e) (w 0x12843194cbf8cb6 0x33ae2508cde99d3 0x1a6a676c50f0d39 0xd0434d4cef9526))) (q (q (w 0x2a1e543898299e3 0x2d12679c3410721 0x2ad267ac61b0c3a 0x15ca67bc47f0c26) (w 0x1dc41c84cf9897a 0xb8c1f84cfb8f32 0x1c163828c8085c7 0x18ca640c29502c5)) (q (w 0x32fa67ec02f0062 0xc2c63a4cff89f2 0x14dc2a885ae9a03 0x2ab437d4b919722) (w 0x14de2a88536955b 0x340e249828f1431 0x6aa682c6390c59 0x1a1a07ac17101ea)))) (q (q (q (w 0x10bc38541718c86 0xdcc30e88190cd6 0x1bc459286ed139a 0x1b0435486a701de) (w 0x1954277865a9a0f 0x342e09185649a13 0x211a686c0810191 0x343e49988a303ee)) (q (w 0x2494458816b1121 0x344e2e585fe9a23 0x195268ac11314f9 0x100c1204d178cce) (w 0x2734156865b09b2 0x2c9437883731032 0x1a9c07786ed0c3a 0x27b46874d198d52))) (q (q (w 0x2cda68dc1e50192 0x1c3e84d1d8246 0x230a68fc97f0016 0x34491800b000e) (w 0x16942a885389187 0x1c00587ba8a73 0x1696457800d115e 0x231a556caad0dc9)) (q (w 0x24dc003800b001a 0x1aa458f88ba9a43 0x207e40f86e69177 0x18ca01cc4a50071) (w 0x18443164d238c22 0x349e2a885349a4b 0x1c2236ccaef0db1 0x19ac32a4aef9942))))) (q (q (q (q (w 0x1b5a694c2a91943 0x16ec44b46d78db2 0x142c48f46d98b72 0x220a695c925108a) (w 0x1a22696c91f0b76 0x149c2494d2f8cc6 0x1bae37586908a4f 0x1b6444585cb12d5)) (q (w 0x34c628588548db3 0x18ca3e5c7cb0291 0x10c0634d338c1a 0x1b6636c8a8a9a6b) (w 0x1192545c5b30c09 0xc842d24cfb99f6 0xaa468b4d37864a 0x34ee0f286089a73))) (q (q (w 0x34f604c809d0f75 0x2df269fcb130c01 0xcd42d24b7d8c8e 0x1140af4d41865e) (w 0x8be11786089a87 0x2fbe3318bef15ad 0x1c2a6a2c6390d11 0x351e33186cf0856)) (q (w 0x1bca6a4c3250d1d 0x32242d24c7d98fa 0x1b3c3764d479a8e 0x3536518870c9a97) (w 0x3dc25985810a3d 0x6ac2ff834109ce 0xfcc3c080f5035a 0x26fc51287470fce)))) (q (q (q (w 0x119c3cc879b0f3e 0x22a443d840d02ea 0x1c342d98a4d17f6 0x227c6a688ab0416) (w 0xf641e488a310ba 0x22bc1d3837b07ae 0x190c36788ad114a 0x3de331870a81eb)) (q (w 0x1b3c6a580f50de1 0x351c4508c890b4a 0x322652887c881eb 0x22a26a3c1950b59) (w 0x351c2ff8d4b8b72 0x208c450887b0fce 0x273c373840f083e 0x32fa6a3c20b0782))) (q (q (w 0x9a41ab8d4d8012 0xad42d28d4f84d6 0x184435386ad0d8a 0x1b145ce85a49aa3) (w 0x18445ef4d538c22 0x354c35480ef0f76 0x27c26a9c4a50c22 0xabc61387bb099a)) (q (w 0x12944578d5305a2 0x14b43dd49f18936 0x196c68484d90926 0x129430888af13e2) (w 0x190431649f18936 0x19b46a885a51aa7 0x124c68484cd184e 0x27c435386c30d8a)))))) (q (q (q (q (q (w 0x126c2528611115e 0x15e42c1805a8cdb 0x28942b1859b0b3a 0x170c37c882b0f8e) (w 0x3b445481c710f6 0x229c45688a50a66 0x2f7c3dd405b8a1e 0x1b741c1805a93e3)) (q (w 0x14cc07188290d5e 0x19a445b8aff13e2 0x309c32e84f309ee 0x22bc24684dd099a) (w 0x70202dc8b50c22 0x201c2ff887b03ca 0x1f3c3e3872b0fc2 0x22ac2dc857f0ac6))) (q (q (w 0x22c24f8c8b70c02 0x35563318d518cea 0x18c450889d13e2 0x196c15a82b300da) (w 0x22a43dd84d9184e 0x143c29485550a5a 0x2c7c19d8b13114e 0x353c31649f18c22)) (q (w 0xb4415a85a50c7a 0x1844613865b179e 0x201c55486e2856b 0x71c01b887b0c6a) (w 0xadc1fd8253059e 0x1a2a554c8a10676 0x34e469b85a50c7a 0x1692554c64f1552)))) (q (q (q (w 0x15fc5548d171716 0x2aa626c86011156 0xb7416d81c710f5 0x22dc32e8673171a) (w 0xaa432480369717 0x16446a34d3784a6 0x113442e88ab1146 0xa6c14e81631a7e)) (q (w 0x169415b82690c5a 0x2aa45c58a671a6e 0x336c1a980eb1142 0x131426c87bb13de) (w 0x1b1c45488b7056a 0x271c35786cb0ab6 0x2c4c58f89f10d4e 0x19b445a805b0926))) (q (q (w 0x1284252849b114e 0x16e24a8611115e 0xad629984db0f75 0x3462336c58711ad) (w 0x124a46bc6a90692 0x2aa633289f18c76 0x2aa43248487179d 0x2c7c3628d378d92)) (q (w 0x337c2d283490d52 0x1c415982af184e 0x18cc14888af0006 0xabe02d89b50c22) (w 0xadc07782710f75 0x1b1465986a70d52 0x1eec13882b69967 0x1a9c35480ef069a))))) (q (q (q (q (w 0x351c3658d369a8f 0xb4432785a51966 0x18443198291115e 0x34de157805b136a) (w 0x353e1378451056d 0x353c6abc40319bd 0x16c31982af04b2 0x285c0e14d598c22)) (q (w 0x5d42d985b910f6 0x228a50bc5a10b36 0xec40b088ab045a 0x26a437186e50afe) (w 0x19b442e8a170fae 0x14c407688a9114e 0x9c44f187bb056a 0x353c44f8d5905c2))) (q (q (w 0x2bfc45b850f1006 0xe0c1bf83850d92 0x351c45a86af0d96 0x18cc45782591966) (w 0x16c4da86350c22 0x34dc61384c5055e 0xad63f887ba855f 0xad4002835319bd)) (q (w 0x1a346a842b58c66 0x169416582a9113a 0x18cc1488d37055e 0xabe02d89b50c22) (w 0x227413884d90f75 0x18cc33188b10cea 0xabc32a865b00b6 0x114c1ab47f18c22)))) (q (q (q (w 0x22724f1c25904de 0x1b7435489e30cea 0x18cc14886490912 0x964458805b136a) (w 0x19543f88d090ce6 0x346244ec611055e 0x26d431f84930d86 0x18441578d0900b6)) (q (w 0x1bc5c54a17915e 0x285c1a888a1056a 0x278c29485551152 0x1b0c5898b1f0d4e) (w 0x96444e863f0926 0x18cc4da88af0ce6 0x1314684865500b6 0x1fc430882af0cb6))) (q (q (w 0xedc08b89ba856b 0x58c455885d0afe 0x337c01980290c02 0xce453889f0c66) (w 0x1eec032806f038d 0x2e3443d803304e2 0x228429285291152 0xdd41b983770d4e)) (q (w 0x2c7c3658349069a 0x2aa445a85a51626 0x22dc15a86391a2e 0x18cc14888af0fe2) (w 0x196c262805b136a 0x184415786550cba 0x16941a78b1e8067 0xa444578d171552)))))))) (q (q (q (q (q (q (q (w 0x195402d89b50c66 0xad60198611055e 0xd4624486c307f1 0xd4457f863f0925) (w 0xd3c35385a50cd6 0x18cc14888af01de 0x342432a805b136a 0xad40198611055e)) (q (w 0x169433586dc8067 0x964364867286a3 0x2c7c249863f06a2 0x342415a80330d52) (w 0x18cc14882af0caa 0x22bc308805b136a 0x16e03781a48067 0x111a157c3a30ae5))) (q (q (w 0x219215ac44504b2 0x218a1a8c9290b0e 0x21ba1fcc9130b0e 0x25d2222c57f0b0e) (w 0x111e22288770b02 0x1a9e4a8859110d5 0xd723f8c59110b9 0x1a8e1bc86a301de)) (q (w 0x227622386a712b5 0x25ca4f1ca1b0df5 0x169250bc8750b02 0x2125c5c4370866) (w 0x1c3c0308b8d89ee 0x1692659c1c30392 0x22ca69bc333065a 0x1ef434e40338066)))) (q (q (q (w 0x1a3a6a3c5170292 0x79c6524d598c8a 0x356e52785fe994b 0x1223b6c76d0f7d) (w 0x8344554d5d897e 0x59a4f6c9ed107a 0x9c61c4d5f817a 0x357c0df816102ce)) (q (w 0xcb46144c3988ee 0x19a43874d618666 0x359633a890e9ac7 0x239423886f30c72) (w 0xcc46144d67889a 0x17543034d698656 0x243c33a88e49ad7 0x59a6b0c44d1ac2))) (q (q (w 0x2245bd4d6d820e 0x1d4c51281d10b3e 0x13f25bdc7eb0fc2 0x43c044857103b2) (w 0x35be48681cf03a2 0x4ac128804d198d 0x143c26f8571170e 0x1d34535859d0b3e)) (q (w 0x16342c488631ade 0x2dec2ff8591149e 0x3584489890b1206 0x24242d9844f113e) (w 0xe1a5bdcd670ade 0x1bf4079833b0d5e 0x1e2c52881ab07e6 0x356a5c3c4170e8e))))) (q (q (q (q (w 0x2e1c3a687e31ade 0x17645268881122a 0x11c44868b7b120e 0x358422488ff08de) (w 0x24242d9844f113e 0x328a5bdcd670ade 0x15b42b981bd01d2 0x293c24c89b109fe)) (q (w 0x16cc227844d0bfe 0x328e6b3856f1212 0x24140b2811510c5 0x22427f8499097e) (w 0x1d4c0e781d1021e 0x11c45bd8ca30fd6 0x2dee23a844f113e 0x241c44085e10bb1))) (q (q (w 0x24345bd817f02d6 0x113c44f844911fe 0x22040838c3896f7 0x7cc0f6884310c6) (w 0x15bc4848b7b03ee 0x227c6b0846f08e2 0x33325bdc475089e 0x30e6227844d1712)) (q (w 0x37c0858b0b00b5 0x274461c87790392 0x9642278449121a 0x16c19b8d6480b7) (w 0x11d42378d6116f6 0x30e202dc44d11ca 0x124c278808100fa 0x16c0e181c50216)))) (q (q (q (w 0x2dec6b0846f121a 0x2fac43f405b88ea 0x17fc51289bd149e 0x1d343f1874503a2) (w 0x172c20b8b870356 0x3cc1c2870d122a 0x359c6b0846f08e2 0x7b422488ff02d6)) (q (w 0x181c484844f113e 0x218a03ec47516f6 0x17fc087859102c2 0x2e1c3a687e3039e) (w 0x3ce0f6816b0b96 0x1c3436486d317a5 0x220403e80f3122a 0x11bc238890d00b6))) (q (q (w 0x3584489844911fe 0x181c484844f113e 0x16e6b3847516f6 0x245433a8bef121d) (w 0x2394237847101e6 0x244c22488ff089a 0x2424227889f1ac2 0x359c23a8b7b0c0e)) (q (w 0x12643f7890481e7 0x218c278c4ff092a 0x18404280b51abe 0x22040e181c902d2) (w 0x964237847101e6 0x2424227889f1ac2 0x121c23a8b7b0c0e 0x1784483406180b6)))))) (q (q (q (q (q (w 0x26543f085ff0b72 0x16c278808903a2 0x11bc1c2870d122a 0x7cc6b389130b22) (w 0x1f4440810710c6 0x181c48480611ac2 0x113c44f847516f6 0x21405a828e81e7)) (q (w 0x241c2d7806504a2 0x3cc0b4817f038a 0x18403e88810206 0x23fc237805b090e) (w 0x227c6b082590892 0x16e5bd8475089e 0x35b2030c6d30925 0x4b445f407d87b2))) (q (q (w 0x86430340f3824e 0xa3e2ab87048207 0x16a1c2c0ed0a71 0x11345cf405b8896) (w 0xf2e1e58cc088df 0x1a9a278c9ed1a1d 0x27c69e4445888a 0x3ce09780f28a73)) (q (w 0x2062353c4291931 0x122c6354705801a 0x1de611d8cf68e8b 0x2bfa40cc61f1551) (w 0x11f428f487f9502 0x27b630c8c0c8a3f 0x346a540c47b198d 0x353c1d24aa98396)))) (q (q (q (w 0x2c2e1058b1a95ff 0x25638c87330129 0x1aa2399c9231185 0x2692461cb1f0dba) (w 0x1ac43be4b1b89aa 0x7fc442477d893a 0x18b4624864896f7 0x1cbc3c383c4973f)) (q (w 0x1c416582b6878b 0x1bba3c3ca67184e 0x2943dd4bd38706 0x2a45554beb8152) (w 0x30e620b8b66981b 0x31ae32a8d090ce5 0x1c005800d0fd9 0x5244a84c999306))) (q (q (w 0x1ac44ae4ca392be 0x13545c44cc192b2 0x3336338868c998f 0x28b65f68a2d0df9) (w 0x1a5a67bc64d0d11 0x1b5c6544d0f8a2e 0x170c5e24ca98ce2 0x341214d1b82da)) (q (w 0x34f630d80070016 0x1b6a6a7c00d0479 0x1ac44c446db8aa6 0x1d5c3ca4d5b931a) (w 0x1e5635889128eaf 0x29726afc3f91209 0x6542d74a5d8152 0x27664ec86f09ac3))))) (q (q (q (q (w 0x5226b3c0670f75 0x125457b4d6f8b0e 0x35c636686f095ef 0x2d9a6b3c02d1acd) (w 0x18f43474a1b9436 0x1bba6bac3331ae7 0xd041c94d7787ba 0x278e4f186989af3)) (q (w 0x1bbc6bb83d71a79 0xf241e88d3c9aef 0x325e31c8c969af7 0x2d9a6bec2130c11) (w 0xfda510c4691442 0x16ac0b4850f19de 0x1c11f4cef8b5e 0xccc6ac4d7f801a))) (q (q (w 0x1b3453a84929b03 0x19bc6b884929b07 0x1a3c3218d830e16 0x1bba321c6df150e) (w 0x222a6b8c70b0d0a 0x7444f48d8382d6 0x35c66b886429b0b 0x2b426c3c639006d)) (q (w 0x340058007047e 0x18843678d899a7a 0x190c1968d811ae2 0x2ee62268bb88c87) (w 0x10e436f8a871b11 0x1a1a543c643086a 0x1d3a6b8c61d0c3e 0x1c0c3484d89901a)))) (q (q (q (w 0xccc32186450dde 0x1b043774643950e 0x360e0bf8d82950f 0x34f41e682e11b0d) (w 0x2ee432183d707ba 0xf3632183dd07ae 0x24121eec32d0d19 0x21aa5dcc86b0b52)) (q (w 0x1c2a6c5c1230226 0x10e419686430dd6 0x234a1e6c663079a 0x190e005800d000e) (w 0x1bae0ba817f10f5 0x246a6c6c16d1105 0x363e43288a1022a 0x362c43181151209))) (q (q (w 0x7bc0f9884e9b23 0x3656005800e9b27 0x347a321c96f0c85 0x17a43004d1f801a) (w 0x366609183949b2f 0x32826cdc16b1949 0x7c42334ca1855a 0x1641534d9d875e)) (q (w 0x19ca6cfc3f107e6 0x2cbc5f644f789ee 0xfd417583949b43 0x1d343a7878b0e4a) (w 0x6fc04085ee9b47 0x1acc4f845ef8386 0x23c53e49f1806e 0x145c6784da58616))))))) (q (q (q (q (q (q (w 0x369e31c86f299e3 0x282436a4da986fe 0x1acc3118cac9b57 0x36ac3318aeb0926) (w 0x112c4f84dad8daa 0x9546d48dad0c22 0x166437e49f1889a 0x202c52883f30d36)) (q (w 0x187437645998f16 0x2dbc4fa4da98c42 0x36be004835696df 0x170c51643fb87f6) (w 0x17ec2cf4a2d883e 0x24146c88bc88bf7 0xb7416b80c49b63 0x36d604781d09b67))) (q (q (w 0x253a6dbc08f114d 0x10645a74db989aa 0x171c2e287ae969f 0x36f627286f89b77) (w 0x99a138c2710f69 0x33cc00e8d9f048a 0x26fc3b88d790682 0x36fe00e82668f6b)) (q (w 0x37061da83ab0e45 0x29926e1c18d1431 0x1e40df4dc5898a 0x37260448aca9b8f) (w 0x23326e5c25506ad 0x33426e6c42f0856 0x2dca668c9591982 0x2745474b7389ae)))) (q (q (q (w 0x1c6c3b082669b9f 0xaa45334761803a 0x253c59c88889ba3 0x374e2d985b90b96) (w 0x230a6eac4d518c9 0xa2c01b4dd784b2 0x1a6454983f09bb3 0x37763e18b849bb7)) (q (w 0x2d86130861116c1 0x16e42e38a9515e1 0x2a843cc85890b1a 0x2f6a578c4670ece) (w 0x14fc26f84b3058e 0x20ac2ce85ff0dfe 0x1e444df8b8f0fce 0x5fc5cd83f50bf6))) (q (q (w 0x377e0fc840f0b72 0x1bba6f0c17b0e25 0x1bc45254de38c72 0x379e4978a031bcb) (w 0x25644ad8a8b16cd 0x254411086f11517 0x3674435882b1bce 0xd041f889bf0f32)) (q (w 0x2414497840f12b2 0x1aa43288c5c9bd3 0xe5400c81d28ca3 0x26fc1fa8b69023e) (w 0x1e646dd89950ee2 0x273c2338aa10b1a 0x254c4a0895b1496 0x7e420789051196))))) (q (q (q (q (w 0x9a46a94c5d925e 0x23346f5c6111aa7 0x19443578c5d0d8a 0x1ff262ec2a90542) (w 0x19f42e387fd8eaa 0x1abc37d86fd058e 0x1e644158de708d2 0x26fc1d383ad0752)) (q (w 0x25641a083f11406 0x232c4a981f918ba 0xa84497840f120a 0x2e7c40c868c98bb) (w 0x184417d82f50c5a 0xbd612a86c50d96 0x23343088deb1185 0x194415486f505ea))) (q (q (w 0x292c5ab8a8a85eb 0xf643784651925e 0x19425abc6511517 0x26fc3cc882b164a) (w 0x103c4ac834107e2 0x23326f6c905125e 0x21ac4158ded16ae 0xfc44df87991b3a)) (q (w 0x24bc20789590682 0x7942344b57920a 0x29cc6f6c6050cfa 0x16cc17d86510c5a) (w 0x1a6437d86fd0c1a 0x1e644158b570d5e 0xfc43c689bf101a 0x254417a89590682)))) (q (q (q (w 0x24bc207890518ba 0xbd615482a1114e 0x19464ab8a730d1d 0x246a5abc2210c0d) (w 0x5fc5a542f585ea 0x317626284d5129e 0x1e84347830513e9 0x1abc40c86fb106a)) (q (w 0x184432e86a9163e 0x31aa6f7c40f14ce 0x292c6f786111bae 0x19626ebc92f0dea) (w 0x37ce3328df1899a 0x342458f85f90925 0x375e4aa8dd70c22 0x7412f8b690fe9))) (q (q (w 0x27cc6bc83f319a2 0x25043b889bf152a 0xd0420786f51196 0x19f45ed4df592b2) (w 0xb1c2a284b909d2 0x1b9c3728b670df6 0x1e6440d882b13ea 0x256c5258cc11bea)) (q (w 0x103c37a89531282 0x12e64828959125e 0x18343e2851d0d39 0x7408c862d16d2) (w 0xe446bc83f304c2 0x1e643b889bf152a 0x2eec23385c50b72 0x18e41a0840f03f2)))))) (q (q (q (q (q (w 0x171663486008a3b 0x25544a0851d12a2 0x14764ac86f51196 0x1c7c3b2876b0f69) (w 0xfcc00e811900b2 0x26fc1c88d790f6b 0x280c23387990ee2 0x1f161a0840f03f2)) (q (w 0xe446bc87b507e1 0x1ed61a08771137e 0x79433e8ca70c0d 0x1e64415846713ea) (w 0x255c3e289510f6a 0x103c46589410a3a 0x134432c451d92b2 0x33b42d847b58cca))) (q (q (w 0x5fc32d894f0c1a 0x2a541f98c5d02d2 0x11a23e2c9bf144a 0x1f143cc8a038d06) (w 0x103c0fc8da712ae 0x143c57a894e8f8b 0xfcc34d816902fe 0x37b2653c9bf152a)) (q (w 0x20ac37e86fb0b66 0x29cc3578ca70f32 0x1f144a886f30de2 0x103c25c851d074e) (w 0x24144ac8341125e 0xb846eb88a70973 0x1f1632e87d88a3b 0x3304676cc8b1541)))) (q (q (q (w 0xbd428e4dd78dea 0x18244a842f59236 0x37b60f281f90a3b 0x37d63568b1f0a69) (w 0x27b217ac45b05e9 0x1bf427284b30a9e 0x172c2ff86ff0356 0x47c02b81de93db)) (q (w 0x26844f48b4b0232 0xfcc3c88729171e 0x28ac0ea4df782fe 0x1bc26fdc3f51bf3) (w 0xbd21ebc6c507ae 0x6bc4e342f5889a 0x135432d86a515ea 0xde41b98de70542))) (q (q (w 0x24bc2078df7129e 0x6be46589050676 0xd5c077818f15e9 0x37dc4a781af1bfb) (w 0x241419d892f081e 0x1a3a0d7c8cb1236 0x6bc4a84dff8c76 0xc6453941af8442)) (q (w 0x2544115884b0de6 0x292c1d883a913da 0x20ac2338469074e 0x26fc3a487e70f32) (w 0x22240b583f30f22 0xcec4828941035e 0x1a4c48d892f081e 0xebc5708d9c835f))))) (q (q (q (w 0x3806482886b1b22 0x582701cded125d 0x2bd40c98a19181a 0x379c150865b0d4a) (w 0xd3c1bb837906e6 0xcec497840f1c02 0xbd448d8dfd09aa 0x37dc4a78e01035e)) (q (w 0xcec701892f081e 0x232c48d890505ea 0x35b401381448d4b 0xd3c1bb837302c2) (w 0x1a9635288a6981b 0x119c5c183b113d9 0x1d243f387991056 0x172c1f98791137e))) (w 0x2504352888902d6 0x1a4c497840f120a 0xbd419d88a71c06 0x6a59236)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425454),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,14832820429),(15,12619041168280206852168),(17,130868802688602808906743815),(21,109412682498185),(25,10604134430),(27,1044959370579132584),(28,747680011046158471),(37,8596975459854200217740),(45,12953460790),(48,9335156008563756302517),(62,9187293788211378331784),(74,163421989087055435124835434502),(105,2332717292596215017449750878502944),(107,846853145309220565352855535686),(110,916177787583101432530488442964),(111,8117414157133615882380),(121,716156463526002742),(122,9335174030106943537182),(123,139104597450940),(129,123709823377553),(134,121508719665298),(155,139104932528309),(159,1103507267864068296),(164,12618090910408166268950),(184,136905372827849),(215,2709831855232799912709854250027847073594081311),(222,891808394335355014),(236,1026942225236975816),(239,337788664958500870),(279,15101075601),(286,91819019944070),(287,94018043199622),(288,98416089710726),(289,124804368777350),(293,14905419600110310195234),(294,92918531571846),(295,95117554827398),(296,99515601338502),(303,2900067),(307,1324083581899038726),(312,15168036999),(314,819750800968704134),(324,125732122414916735919767560),(327,134706416558269),(335,70124486732194071539032209),(339,1342097980676988938),(343,118210789040295),(346,1135012671898730652),(347,837765199746654346),(369,94902890714777104454901799),(378,64684394357931081261359190),(391,16980517065),(418,11289920813158069854226),(419,11289920815357093109778),(424,9150422813659485626426),(427,837769598330101906),(428,1089973376620331187),(429,1089971177462849682),(430,1089973376486105234),(431,1089973376620322962),(433,282280554205729115229634494482),(437,25942769225122153478127861994331950864809295323162),(448,26599578080260235488075790),(450,133055739748507),(460,5903674262249538740366),(463,1139547611231781084),(464,511805285337479959051515661745160391819330),(476,11806208973589042167833),(482,2028399433919380983149711151349784),(485,869296444452053046),(486,139104932995265),(491,136905506693301),(494,132506990420141),(498,1116998273120780440),(499,11806208971939372072977),(508,9150404799260976144438),(509,57128607985340748699910315),(512,16712106225),(513,1851527),(531,851266649557827642),(546,1008923974476701785),(547,1117015863091470423),(567,106108710928407),(569,1292583676697788442),(578,14794739153262386675778),(587,179225227747334),(590,12618090910408166268998),(595,14429634695),(604,40213487783572874095645361771597119519),(611,181425459003467),(612,181424519471114),(613,14698602701),(632,1008911880251637793),(635,1135039063398908045),(643,15100780689),(654,117658482376790),(655,282280555275775397087943393298),(656,12470512453668838203410),(659,8412683687543608770707),(667,1089992620221554834),(668,80274080784414),(675,517249969341432039186687935647780430217282),(695,15101075633),(716,1032479775976032695517148831794),(722,810742502202261534),(724,16926990841650492131713038),(738,9298280542513911333089),(744,1139544311153000629),(748,1026942225773822109),(750,1135039062661112010),(752,1794249),(753,1026944424931295389),(755,125359426699421),(759,41875225666782005104206695762565955729),(762,9298167940976341516444),(764,16711958729),(765,27808651491857247890653210),(766,1794263),(775,136355885326525),(795,1621357445551554600),(801,1008905284121591904),(804,1117024664621220008),(808,1121513966771503190),(811,124258572689581),(816,1639371844329504812),(822,4464634531228745654297),(825,1135039063399170220),(827,26307592238),(829,1163403),(849,134704335896755),(850,40379641283047197948525029620552835158),(851,8117409665079062012051),(857,16175087821),(858,16376553650),(861,13724918087124272185396),(862,13724936101522781667380),(863,13724936103172250435636),(874,1135043461982863572),(875,9150688575525389566132),(876,1135030266030686301),(877,1135041812513841332),(878,1135043461982617780),(885,711654509138894875),(898,1026919683100868776),(905,14351864145614343323654),(906,13651153631026661179442),(907,14499438098204019736582),(908,14647012050793696149510),(909,14315123789751604543522),(910,2312442300355490579888528234397714),(911,14942159955973048975366),(912,15089733908562725388294),(913,15089887040847405711394),(914,3449143),(915,3481903),(916,3514655),(917,3547451),(918,37782916774058281973399612),(919,14499591230488700059682),(920,3318025),(921,837768498281513018),(924,3350805),(926,3449113),(927,3514649),(928,3547417),(930,1135044011537342665),(931,3416349),(932,3514653),(933,309517654212945806846964482062),(936,9150593972441799458873),(937,3547423),(938,14647165183078376472610),(939,11695686131284848214050),(940,14499591248083033849922),(941,26576027694),(942,3187043),(943,120960977158283),(944,247603725590029680316829155351),(947,309521584070535900715876286496),(948,247603725590029681966163705866),(950,2711851),(951,1364621477110235174),(952,3383607),(953,3547439),(955,3186995),(956,29922832695026112912244742),(958,309521584070549424160954171448),(960,12765561280206010277917),(962,3547447),(963,1094504464306806958),(964,1761490),(965,3416379),(969,13872496542762679066649),(970,9150404784419448447030),(971,80273610948675),(976,3547457),(977,3219811),(978,13097638698481107927106),(979,76473745632148873740386504),(980,139104597016749),(981,3252579),(982,14942313105852063088706),(983,15052993570294320398402),(984,3318105),(986,132505849667754),(988,3187019),(989,711649014735487006),(990,3039575),(993,3187027),(994,16712081517),(995,3383639),(997,284755528881373903497283764246),(998,3514711),(1000,1089951383434608754),(1001,14020610960294868123708),(1002,284753715345052483775252078606),(1004,16712081644),(1006,12876277769596593307714),(1007,1080944184179867760),(1011,3514721),(1012,702641815480746012),(1014,1116972981198831736),(1015,3579060201952221806617),(1016,5829855740962542395422),(1019,277330306792363168098576302114),(1022,277331515718200797126260490274),(1025,116009685147786),(1026,1292566082363998234),(1027,11585118278274758623261),(1028,1860050425496748082),(1029,3416435),(1030,3449203),(1033,990463861641951598581708914770),(1036,132507057856724),(1038,16711491737),(1039,36574286124867380446691360),(1040,11806208973589243494429),(1043,10588976081698453446681),(1044,9003105606939157643476),(1046,12618009843415447429145),(1047,1950094376806252576),(1051,1418702609883824188),(1055,16980517040),(1056,1008906379672862737),(1086,1562766664964194318),(1087,9298276039463033012434),(1101,11326598117525976858630),(1102,1117015867252736089),(1116,57128644878783260614418486),(1117,9298276039463032791218),(1119,819735405792378934),(1121,9298276039463032750258),(1123,864771402066083904),(1124,11585118263981107462170),(1126,963869287847886934),(1128,981864992377716826),(1129,1008886590141939808),(1131,1121530463943147701),(1133,11584825526706189361181),(1135,11584848044704326213661),(1137,1135006073687965820),(1139,819734304602726454),(1143,309514329630174497402702397472),(1144,58337349238422802915295372),(1145,6715331001493094449206),(1146,37782510927659966457446429),(1147,63475320946320323218677814),(1149,1761355),(1150,9150404751430072582169),(1226,3383583),(1227,2629919),(1228,1445673074652561430),(1229,13557391499),(1230,11437373169657520209951),(1231,9150666047626010296409),(1232,10551947470165694996502),(1233,6420237140058287759494),(1234,13557424273),(1235,1292568830941724704),(1236,3449209),(1237,3088705),(1238,1445722008624889912),(1239,36574286156377732283760672),(1240,1761415),(1241,8264979067335235330075),(1242,16309354694),(1243,1544752266454679566),(1244,2892063),(1245,68311614263863674535338006),(1246,1654799),(1247,3383611),(1248,139104933011640),(1249,16617053857906804222948496783695994914),(1250,15838306347),(1251,14765744338),(1252,1654855),(1253,1761482),(1254,837771247731761298),(1255,36574286084320138514333728),(1256,1269899),(1257,14765744267),(1258,1679502),(1259,1117015862554853489),(1260,14020646993489933598780),(1261,8855419025868775497821),(1262,86441553801713007995387935),(1263,8855139778499468304443),(1264,1163335),(1265,37783212025555599678210098),(1266,13288857745),(1267,139104395731089),(1268,10551947470165694996494),(1269,86441775180659589822799886),(1271,1094477525801844870),(1272,9039990088986430808245),(1273,11437526296992653131814),(1274,11806479192865622130736),(1275,1080959577744744497),(1276,10551974489564368805902),(1277,1950089428668399638),(1278,139104596893867),(1279,2629947),(1280,1445688469694595114),(1281,1441214007528095776),(1282,725165861937872960),(1283,8154325639884241059904),(1284,16980517096),(1285,123709823656089),(1286,127558516924591),(1287,1139547611231568050),(1288,19647258394216945615552526),(1289,1715924790516842528),(1290,12952387614),(1291,8929233021562488823895),(1292,963850593868234838),(1293,13688047119174080364604),(1294,2892097),(1295,1896046233139855382),(1296,309521584070553915114385702944),(1297,74960116147105199498666038),(1298,3383643),(1299,29319845736440270149648410),(1300,2842939),(1301,2580767),(1302,37783211917454912755327005),(1303,1134987379708313724),(1304,1139536065151606984),(1305,139102919434394),(1306,2629943),(1307,1445686270402805782),(1308,2810167),(1309,1292563883072208918),(1310,16980418780),(1311,3449175),(1312,2810143),(1313,26599578080260235488083990),(1314,3088727),(1315,1292563883072307222),(1316,1292563332980850710),(1317,9150548936445525671993),(1318,1139536064883155144),(1319,9150593984536427307062),(1320,3416445),(1321,14315123807345938333762),(1322,16980418748),(1323,1621353595046060072),(1324,16309108906),(1325,864778549428609088),(1326,13557424263),(1327,1400652473420890154),(1328,18136064257745605194104854),(1329,1139547611231699122),(1330,12765561280205473407007),(1331,16309387434),(1332,74959267578856266007511130),(1333,3416411),(1334,2842967),(1335,1135044010932404336),(1336,1761422),(1337,1121524414682103894),(1338,139104395829424),(1339,1134992872366907451),(1340,8929061886975671803965),(1341,309517654212968340240143351840),(1342,19647110820264355939139598),(1343,14765744282),(1344,3689727158897085054986),(1345,118211795427475),(1346,16174620839),(1347,1139547611231748280),(1348,120960977199261),(1349,136905573703833),(1350,139102986518701),(1351,1163399),(1352,16174096433),(1353,3039547),(1354,3383667),(1355,3039553),(1356,4612208486017445355549),(1357,14429569159),(1358,7084382987553988771984),(1359,1715907196183052320),(1360,37783211921949166198521888),(1361,2842935),(1362,3039543),(1363,1080981564823355409),(1364,67706930240854047609593887),(1365,10134601863),(1366,37783396497499936803749944),(1367,37783396497499936804012088),(1368,1445688469694595098),(1369,2028448957264014187361744988487686),(1370,2028404384168011861222355525255174),(1371,1693481561117065272),(1372,13872496542212319518776),(1373,3121467),(1374,9298275992726473170974),(1375,3088755),(1376,1116976274834137143),(1377,1445688469694529562),(1378,1654985),(1379,15167873163),(1380,14698463374),(1381,1794190),(1382,15167774859),(1383,11806461178466844147744),(1384,139104396001450),(1385,1666466560019808306),(1386,139102985822269),(1387,139104597450972),(1388,1080987066475610142),(1389,7084261359569871495198),(1390,1080981567977562198),(1391,13651108582383788974135),(1392,1445686270402904086),(1393,139104060407989),(1394,11585073225236054728730),(1395,58336906516558436010918024),(1396,1646734),(1397,16175169737),(1398,16175136817),(1399,139104597278893),(1400,11419330894642318083404831811721506229119512674336),(1401,16980386011),(1402,14698561690),(1403,124255954870343),(1404,2804242887868810346502),(1405,9150449786876590481433),(1406,14430052502),(1407,55617340012339222881157258),(1408,86441553801710807428620317),(1409,14430060686),(1410,1026944424931451080),(1411,7084252354570109820987),(1412,13557424287),(1413,4464548965583463874585),(1414,15168102535),(1415,1080987068086222902),(1416,13872496542762007986201),(1417,133605831188693),(1418,139104060407869),(1419,15975290228387871080479),(1420,8043744272225300602907),(1421,14698274961),(1422,891800697821118603),(1423,133605831123122),(1424,1094498968963555482),(1425,1794246),(1426,16712106153),(1427,6715263390866586460175),(1428,1292586425544015904),(1429,29319845722898681519357974),(1430,10551929440923711389721),(1431,2842911),(1432,309504657042854804172140847118),(1433,16376553682),(1434,1292566082363932698),(1435,16926990841650492131688462),(1436,1094495670428213395),(1437,11806479192865420607517),(1438,132506990420137),(1439,16712081584),(1440,27808651491856696322809878),(1441,10551803340134145040406),(1442,15571108055),(1443,5756068777307792465944),(1444,14430126230),(1445,12765709902292852490266),(1446,35063091961364546388115530),(1447,123617277192009961460531234),(1448,139103389311181),(1449,15570755719),(1450,10551929453568162258970),(1451,123709823361177),(1452,1544765462205054998),(1453,16926990841650492131721238),(1454,26599578134303431016497166),(1455,26599578080272879938953242),(1456,133606837395495),(1457,132506319249577),(1458,5903674262249203130504),(1459,14020088512500852293692),(1460,123615100291544634567647238),(1461,27808651550416138681237526),(1462,132506990493869),(1463,309517654212968340240143417392),(1464,11806479223652350337056),(1465,14698029195),(1466,15101075609),(1467,27808651491856696255627278),(1468,15100747921),(1469,7084252339176946802713),(1470,132506319397033),(1471,15100797081),(1472,1761427),(1473,114859759342597481028821024),(1474,117269494144196338226946082),(1475,69289822828910869351608530264234631194),(1476,1654919),(1477,7121294485151041167390),(1478,1067447679351627914),(1479,3514715),(1480,599229175598864247485581377675),(1481,1139544312227045589),(1482,2515308503280075497729613917339700),(1483,14429675667),(1484,29319845722928921511723030),(1485,37781330205425513064038426),(1486,16711958697),(1487,1117024664151195814),(1488,123616834470152191827386402),(1489,125358554308808),(1490,136904365760681),(1491,1121529913046130869),(1492,10551929453568162258958),(1493,133605092679827),(1494,6490985149463174725240367836741664),(1495,8412701696994047139994),(1496,3652752582862803386374),(1497,123709823361169),(1498,36573843362462369216593952),(1499,72846488039968136470396960),(1500,4340886311298111586710430809317390),(1501,75264524164654729448095776),(1502,132504775688363),(1503,66497856761726133561622673),(1504,15168258187),(1505,1292568831210225696),(1506,299616249518986732073845473305),(1507,16174678189),(1508,284744042757759830836367278102),(1509,1139544860908806301),(1510,16980582641),(1511,1135040712867938506),(1512,1135039062661095628),(1513,1121523863249158325),(1514,1666466567536140370),(1515,13318999627365622546498),(1516,849303339624973870246088081440),(1517,277331515718236839119298248748),(1518,277331515718236839119298248765),(1519,1851531),(1520,7626953570371634206016490371997718),(1521,15237528569424879747159),(1522,120960977616923),(1523,1121529913046376658),(1524,10552235715936553009183),(1525,788216806007496734),(1526,12765709898993713274909),(1527,139104395952309),(1528,9335169527061367455956),(1529,3039579),(1530,29319845722916825340444701),(1531,113652309244507547402698824),(1532,118211594150041),(1533,1139536064882999453),(1534,9335115476166841434269),(1535,136905507086510),(1536,132506990698695),(1537,1666456664415027250),(1538,29319808829428677921341469),(1539,1558357077675171922),(1540,851282596369686674),(1541,1139543212715376813),(1542,4929155427036973375829454028513433),(1543,53199119357155448965939336),(1544,11806353092076122865689),(1545,1089990971021230278),(1546,133055538454729),(1547,132506319397062),(1548,1558361475721682970),(1549,1666526483470770226),(1550,136904366022857),(1551,132506990485703),(1552,1062973769357050028),(1553,132506721984657),(1554,9298276039463167230162),(1555,16309387466),(1556,819754099772031030),(1557,122105197422654854925770786),(1558,127557778874534),(1559,1139544311555596466),(1560,1855549574715605080),(1561,13758750865),(1562,132506319544525),(1563,68915893012521213693763723),(1564,114852565094406981989916701),(1565,37783211944482009621430304),(1566,13651153631026661310546),(1567,1622031),(1568,1094495119531794579),(1569,851282595832750218),(1570,1819479540909793286),(1571,29319808829438021958082586),(1572,15168250022),(1573,720655664502865969),(1574,132504104345705),(1575,1139544311555645621),(1576,111063963394187),(1577,8929215044004330766538),(1578,123709823656093),(1579,96718677800186443045756969),(1580,990891984317841462),(1581,1414224295265525810),(1582,856719192206773630102625804319),(1583,136904768766126),(1584,16175136973),(1585,100067302621214),(1586,120960977551507),(1587,9298280542513307353309),(1588,9298280542513911333085),(1589,1135039062660710570),(1590,1139540462862180509),(1591,136904768495769),(1592,11806479192865622130720),(1593,1139544860908757149),(1594,11806479192865622065184),(1595,136905372745902),(1596,1139540462862344349),(1597,139102986395821),(1598,136905372795049),(1599,43222345070031618512773145),(1600,6789199049178161004692),(1601,139102986281117),(1602,136904768413865),(1603,16711606441),(1604,3121495),(1605,1843293),(1606,127558516859049),(1607,309521584070535900715809177632),(1608,13288988831),(1609,27506309415048039130251290),(1610,960671696029296940649682370594),(1611,1121528813534494894),(1612,1116991675178483832),(1613,7121294492848293650486),(1614,75264524164654729448087584),(1615,139102986313901),(1616,139103389049005),(1617,846818694760842776950768074774),(1618,10551785325185745502233),(1619,8377165039708045935151628132171807),(1620,76473708765689468830515373),(1621,136905506873545),(1622,1679558),(1623,1761485),(1624,614471),(1625,626464157735231702525732356240),(1626,1622091),(1627,132506990387373),(1628,544755278406032920444406988938),(1629,1085497817626738888),(1630,1622155),(1631,1017924578943811722),(1632,9298249001915302977622),(1633,10551947455322220896270),(1634,125358554316999),(1635,1794183),(1636,9335079442422825541786),(1637,5829873742162616893457),(1638,139104395591853),(1639,9335079442422691332250),(1640,7505115548278825726657081645686839),(1641,616564261504849560192244039702),(1642,118210788909194),(1643,19647258443765338347929626),(1644,19647073926779507122053142),(1645,98416425255046),(1646,8966135548799832473746),(1647,1017922379652120710),(1648,5903674262249538699403),(1649,11806208973588706598929),(1650,6789122481387425939603),(1651,1302663),(1652,15168364710),(1653,1017931725500956806),(1654,68006689561794613394997280),(1655,544759813427198308464242081834),(1656,111829918476942290041921591),(1657,11437499272096421175334),(1658,1876183),(1659,1085495068780265643),(1660,128107534688406),(1661,19647258430258388293517350),(1662,15167774855),(1663,8338824639908823556234),(1664,96718677547955175890878481),(1665,564565343267821089865560309846),(1666,136905372745894),(1667,1139547611231699126),(1668,15168282794),(1669,12617969311018801094687),(1670,7563957791726800871560),(1671,13651113095330339184727),(1672,8855274911783164182555),(1673,12987070831177165439005),(1674,160949132097932079029763121166),(1675,132506319167658),(1676,1121530463943147702),(1677,309521584070549423607439925273),(1678,26296202859679909463449614),(1679,8929251051358054056050),(1680,864790096045736000),(1681,16309076134),(1682,16309354662),(1683,995415378779332754),(1684,139103388950701),(1685,1080987068354658362),(1686,8264979100320718872634),(1687,139104396050608),(1688,1089950282312196193),(1689,13288915043),(1690,6494015110253986848910),(1691,8892199937224012447774),(1692,132506319184045),(1693,1843233),(1694,124806650757288),(1695,133605831221461),(1696,8892141388778314014750),(1697,7416311777694326096017),(1698,136905372827824),(1699,34760233285634986286137366),(1700,132506721837225),(1701,8043492053604476100638),(1702,1017924578943811731),(1703,68915413320611904489603206),(1704,131951998918686),(1705,136904365695145),(1706,1139541008456212510),(1707,124258102984878),(1708,136905372336297),(1709,9298249016208954138736),(1710,896308694488260742),(1711,9150548930945954291766),(1712,990912328102273181),(1713,139102986543292),(1714,131953609588783),(1715,5829869268257387700254),(1716,7121262966551994310710),(1717,123709756276893),(1718,6789217058629136621704),(1719,103367622207080622914215958),(1720,1974501),(1721,16174678185),(1722,16174817449),(1723,9187577554575019221164),(1724,11437499272096421175318),(1725,1121521114201645228),(1726,15100797085),(1727,8412526040113959207050),(1728,136905372475561),(1729,981870484633411611),(1730,86446239585456102966550542),(1731,9187564040474582171816),(1732,3039519),(1733,963853886832238615),(1734,6862891406993494630427),(1735,7896044219949998620695),(1736,963870386016215063),(1737,1008885483583037465),(1738,564555065922452710034360025104),(1739,16980385949),(1740,11437373169657520111647),(1741,10551803352778528759833),(1742,11806208974138932191257),(1743,94911671369464737698267180),(1744,10588994098295986184221),(1745,710595718614070529746301829142),(1746,19647110815760756311769105),(1747,16712081592),(1748,2040037),(1749,9150688575525725470932),(1750,9150688575525725438164),(1751,837769598330101899),(1752,35560540662162895937369245264870891546),(1753,1067448230181216398),(1754,10551749296938616569873),(1755,7895918079570966880271),(1756,117661368008790),(1757,123315045737123898500644930),(1758,1711436585662906445),(1759,1324083581899038743),(1760,123617129618052973334986786),(1761,64684431138816591129526358),(1762,12766061180315008196639),(1763,56825417187140972093513867),(1764,1794063),(1765,837769598262911122),(1766,9335016375533689962582),(1767,1187975),(1768,133606501900461),(1769,73450139410150141262012502),(1770,14765744275),(1771,40213710944530646991690677667374759968),(1772,8560307163784455504039),(1773,35063091961346952054325290),(1774,102460152853917130836795426),(1775,20771459311632247167015871874968403999),(1776,963137300016918435382201303046),(1777,136905574195384),(1778,73752371067748223084576825),(1779,2720982227832024659445091945773506969829982239),(1780,2721020343112659057207337271434373961611558943),(1781,136905506545833),(1782,963817603619627039),(1783,601711703441133165909843075128),(1784,15839371434),(1785,16174915754),(1786,8966135553199758000274),(1788,1418650926796947470),(1789,18136064199188363872485390),(1791,16174882992),(1792,529893348547132766998086696991),(1793,963875879145185311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeb41d483111569 0x73c23384690232 0x23404587290f32 0xfcc5988791137e) (w 0x1a9428e4311881e 0x229c7008e03035e 0xbd419d892f081e 0x8ac0b041af9236)) (q (w 0xc444258de712a2 0x37a4444816b03d6 0xde41b984b90542 0xd7c1ac80e701c2) (w 0x254c4a08e01035e 0xcec17089051196 0x246c497840f05ea 0x47c38941af914e))) (q (q (w 0xc46150830285eb 0xe3c1f8808904c2 0x26543b889bf03a6 0x1142ec43738f32) (w 0x39c0708b3902be 0x12e64aa8c0d06ae 0x2aca0d7c45b035d 0x153c06680170966)) (q (w 0x17fc37e84e7009e 0x6b40d581d1039e 0x1d2439487e71056 0x172c1f98791137e) (w 0x6ba00bc41702d6 0xa2c69241af889a 0x2332352c2970a3b 0x255a4f6c43d087e)))) (q (q (q (w 0x18f46974b318c8a 0x37463358dd09a5f 0x25744f68325154d 0x379e3578ab6954f) (w 0x1aaa323c6470d1d 0x5fc3cc8a251832 0x177c1d3894f08d6 0x41c38683870b66)) (q (w 0xc1419088cd0d92 0x6fa60cc6a513da 0x137c28f4de985aa 0x18446244df78a7e) (w 0x2a9c4254dfd84d2 0x25444ae89ed0646 0x1b043c9895a954f 0x177c553870d0d5e))) (q (q (w 0x26544d489a1129e 0x254423587990f3a 0x2a9e18283af12ba 0x30643088a63173d) (w 0x257448d82f70d4a 0x3066453892f035e 0x1c26384864b0d51 0x256c37286351919)) (q (w 0x1c2435786c10d3e 0x5fc4a785af0b5a 0x224188469f82d2 0x26fc4ca81d107ea) (w 0x1a7c2ef894e8623 0x1e744d4831102fe 0x9a449784670f32 0x1904543469f93da))))) (q (q (q (q (w 0x27b434f83a71496 0x5fc53f894e8d3f 0x29fe188870982d2 0x1c3436488cd04d2) (w 0x299408c8df6950f 0x12a40bf89a10b3a 0x177c5fd85ff129e 0x28943f38a870b66)) (q (w 0x119c3cc879f132a 0x3744349895512a6 0xe9c4e08a4a950f 0x241434f8a87191b) (w 0x191c249469f925e 0x124a543c9550cde 0x1b244668dfd1ac6 0x358e4aa870d0d8e))) (q (q (w 0x212c10e8045018d 0x74405880891bef 0x1f6c3d0875308d6 0x1b246fe88cc9c03) (w 0x38041d38de49bfb 0x37f4355850f0b3a 0x177c5fd894f02fe 0x101c6e88d630b66)) (q (w 0x1a7e49789550d3e 0x25445abc5e916ad 0xa0c372469f8d3e 0x8843044de59036) (w 0x246c60c869e9bfb 0x1a7e0d7895d114e 0x17464f685d11199 0x28cc26b85291a05)))) (q (q (q (w 0x28ce4aa85af0b5a 0x174664f86a50ba1 0x229c4ae8aa70bd2 0x37446b146a5920a) (w 0x22459c8a32954f 0x26840e98169129e 0x9a43cc89950622 0x2a9c20389ed1b3a)) (q (w 0x6bc4ae89051236 0x13fa519cd9110d6 0x1a9451943018602 0x6bc43588a71b22) (w 0x283c44e46a59236 0x1f842ce85ff0a1e 0x26843a6899514d6 0x17a44a7895102fe))) (q (q (w 0x364435285b30bbe 0x229c497891b0d3e 0x1e0234fc1af12ba 0x17240d546a58b76) (w 0x1c4c39a8a5301f2 0x46408f833d00aa 0x2d0c0e883f307ea 0x1e6c4ca89bf0e8e)) (q (w 0x119c2c685890f32 0x1b044ad8a4b139e 0x254c4a086b50d5e 0x24bc20689051196) (w 0x254207cc14702d6 0x257444480f90c02 0x229c34f891b035e 0x1c7c3b582a681f3)))))) (q (q (q (q (q (w 0x46408f8055057e 0x2d0c0e883f5035a 0x1e6c4ca89bf0e8e 0x232c4a084690f32) (w 0xc140b5840d05c2 0x16cc453892f120a 0x28ce41f89568b93 0x6b4466807505bd)) (q (w 0xc443a382fb04d2 0x292c23387990f36 0x1b04364860f0e02 0x5ac497840d0d6a) (w 0x257407c85c90b66 0x1a7c44488a7035e 0x265465240759236 0x1e646ce40f982d6))) (q (q (w 0x2224435840d01f2 0x1a7c03a892f114e 0x1afa03ac9051236 0x1c344ae40f98a86) (w 0x9f43b04311880e 0x292c37289f31af2 0xd04465895312b6 0x1024205890512b2)) (q (w 0x320c466427d925e 0x1834130862d052e 0xfdc02a81d08a87 0x46408f877902f6) (w 0x150c6798397075a 0x1abc34c827d0d9e 0x26fc54a89a90622 0x1e643ce89950ee2)))) (q (q (q (w 0x24144ac834112ba 0xc4649784090816 0x2544192832315b9 0x1c343678c83119a) (w 0xb84188846b1496 0x24bc203830512ba 0xfca188c8a71bfa 0x11a43cc89bf0e12)) (q (w 0x229c4978311060a 0xc4648289590682 0x27b438186450d11 0x1bbc3418b308a87) (w 0x119c23483a71496 0x27b41348a7f0f32 0x253a2e4c92f0e1a 0x5a40bf850f0b5a))) (q (q (w 0x26fc54a83f30d36 0x333454388cc8c1f 0x1a0c4ab85430e1e 0x11a452586cf0d9a) (w 0x1abc307879908ce 0x24bc0d7895d0b92 0x246c48289590682 0x206c12f88088a87)) (q (w 0x1a045d086e50fea 0x254c4ad8a4b08d6 0x97a2e4c92f1196 0x9dc38d860f8eba) (w 0x1a6413e86cf119a 0x1e743b88a951352 0xb8446589530f32 0x102c48289590682))))) (q (q (q (q (w 0x9f6357892f0812 0xd042e4866312ad 0x24bc204890512b2 0x101c38686af0e1e) (w 0x1b3c40e88cc8b93 0x1c34641827d0b92 0x257448d8543080e 0x1914379427d835e)) (q (w 0xc4413e45c987c2 0x1d445381af1236 0x1a06166865484fb 0x1a7e306870f0882) (w 0x17262e486711199 0x2e8435fc7f504bd 0x1a6434f85c912ae 0xea437886af0d9e))) (q (q (w 0x119c23483a71496 0x6bc4ae88cb12a6 0x26fc3cc878d101a 0x24144ac834107e6) (w 0x24bc444840d02d6 0x8ac30545c99236 0x229c13e85c88c17 0x1744188427d80ea)) (q (w 0x26fc1f9816b1112 0x257418284690f32 0xd5a188c8a7125e 0x253c5538b39087a) (w 0x1e644df83f302fe 0x257448d8a4b08ce 0x174619d892f035e 0x10f41ab80ef1665)))) (q (q (q (w 0x150c2e886c10e1a 0x119a2a1c1af12ba 0xfcc4df8799191a 0x150c44485c902d6) (w 0x6bc4ae891b0622 0x9f419d88a7125e 0x1c4410e8b8c8623 0x9641bc81c3038e)) (q (w 0xd6400480eb01c2 0xb745c6435f86be 0x3840e181c7043a 0x1a8c66e800901d6) (w 0xd7c386870f0d42 0xc44203840d1112 0x6bc4ae891b04fa 0x1d44ac427d925e))) (q (q (w 0x241448d833b0682 0xc14570846280eb 0x21ac1d788a71b22 0xdcc6ce4311920a) (w 0x21ac4828d91075e 0x366a188c8a70622 0x25721afc16b100a 0x24bc1888407154e)) (q (w 0x246c0d7807504fa 0x143c5f28db086e7 0x253c38686af0d36 0x1dfc394880b1342) (w 0xdcc4ac8d790f06 0x36441d78311080e 0x241448d827d10d6 0x229c49781af12ba))))))) (q (q (q (q (q (q (w 0x137c559427d80ea 0x47c02b83118a7e 0x29942ce85ff0232 0x2e3c3f389a113d2) (w 0x5fc1f987910e52 0x17a44a784a912a2 0x254c4a085df17f6 0x16cc45388cb12aa)) (q (w 0x118e0b58ab086e7 0x46408f804f0e25 0x13e0b58b4303a2 0x1ca40d682c50e36) (w 0xea41f987910e92 0x25042348467075a 0x24bc48288cb12a6 0x2224231816b0b66))) (q (q (w 0xb16453890506e6 0x46408f80550621 0xfdc532859d0bfe 0x28943f381cf03a2) (w 0x1e643cf8995137e 0x28a4532431182fe 0x1c4c02a805707ee 0x73c0e88119023e)) (q (w 0x14542ca405782fe 0x29ac3f0859d0bfe 0x256402b874d132a 0x1c6c12587b11382) (w 0xe9c52583b1075a 0x241446589531282 0x24bc0bf84a9028e 0x1c6c18a8df686e7)))) (q (q (q (w 0x25040e880570112 0xc140bf88cb12a6 0x1f0418a850c80af 0x1ebc3ac824b1742) (w 0x17fc29f84df0f5a 0x29ac3f08a650b3a 0x11ac02b874d132a 0x25440bf831106e6)) (q (w 0x2fec2f4894f0952 0x103420488890bbe 0x254c4a082c50816 0x24bc48288cb12aa) (w 0x270a02bc5b3114e 0xe3c2ff840b0a7e 0xee423584df0b3a 0x29ac39287e11b3a))) (q (q (w 0x1d343a789950622 0x25440bf89a11682 0x2fec2f4894f0952 0x25544a989410bbe) (w 0xb161d785b31196 0xb14444840d06bd 0x9f402b886b1b22 0x2574482891b00ea)) (q (w 0x37b4453892f035e 0x1c3202bc92f114e 0x116c02b40758d82 0x1e644df8ae480af) (w 0x9f621c88cc835f 0x13c27384b314a5 0x6ac0d685ff0a92 0x5ac3a487290fce))))) (q (q (q (q (w 0x15e2268056809f 0x378c35787c50df5 0x15c22e41ab92ae 0x97c2e387a4858b) (w 0x2bc4550858d0b12 0x374c50c43118ece 0x19745b78ce717be 0x246c20786110f0e)) (q (w 0x3304188435f860a 0x25744a9894112b2 0x103c2dc87d286e7 0x118e5e08cbe871f) (w 0xe3c4a744e789aa 0xdcc308835f09ce 0x255c233879b14a2 0x103c4a888ed0cea))) (q (q (w 0xe621afc91b12ba 0x13f426c8a19024e 0x21ac4258dcf013e 0x814105820d1112) (w 0x292c4a8835f03ca 0xb14497805712b6 0xdce3088c9686bf 0x172c4a78a891111)) (q (w 0x317a1c7c5b30b72 0x27c3ec84fd0c96 0xe3c5dd820d1096 0x23b433a895714e6) (w 0xc34328438f881e 0xe3c1af450d860a 0x257402b891b12a2 0x33121afc2c5125e)))) (q (q (q (w 0x18443598cdf1a7e 0x292c69d8dd6871f 0x17144ae892f12b6 0x19d44ab8ce7071e) (w 0xb141af88ed12aa 0x257402b892f081e 0x13c3c842c59236 0x13e0b585cb07ea)) (q (w 0x2c7c35489f11185 0x297c1c8435f8c22 0xd041af89588a2b 0x255428a853f8676) (w 0x150e33a8957120a 0x364429fc53f166d 0x7940278889043e 0x232c4aa89531282))) (q (q (w 0x15264a8895d120a 0x1343908dbb0dfd 0x32fc2c681190cba 0x31743748393184e) (w 0x2e3c4d487251056 0xfc43c8878d137e 0xd7c316833b0c6a 0x25544a989410c22)) (q (w 0xb1448d89051196 0x23b433a895712ba 0x2ada2cac95b00ae 0x1e3431685c99352) (w 0xd046ed83f10c1a 0x24142ca89591982 0x16564ad89511236 0x16522e8c58d14ad)))))) (q (q (q (q (q (w 0x24142a1826104ca 0x15c47682c51236 0x253c3a989e88a87 0x165662e84d50fb6) (w 0xcec62e8aa30721 0x25744aa835f14b2 0x5a42878af48d3f 0x2b9434d894f0d47)) (q (w 0x1dfc3c5880b0b32 0x2564660834119e6 0xbac4ad895d0d3e 0x246c48285430542) (w 0x19d44ab8951058a 0x22222a1c05711da 0x25040f2821f009e 0x13e4a888cb12a6))) (q (q (w 0x212c03183370189 0x2240478a59197e 0x1c9c5c782f118ba 0xcec1f8878f0f22) (w 0x25744aa861106be 0x23b433a89571236 0x24c08c871e8b33 0x1c9417883970122)) (q (w 0x1e3c3c687f30e4e 0xd046ed83f104be 0x25042cc89591982 0xb1448d89051196) (w 0x16664ad805711da 0x334442584b906bd 0x1fd40e9825f03ee 0x1ca4406894f1112)))) (q (q (q (w 0x1e340bf816b16d2 0xe341f88dfb0f22 0x166413282ef0716 0x232c4aa8941009e) (w 0x2544162891b12ba 0x15c476867512ae 0x229c2a183b710d6 0x253a1c5c90512b6)) (q (w 0x317426a87db162e 0x25541af8a590676 0x171c37e44b992ba 0x278c54a86611056) (w 0x25646608cd10682 0x1fd4400825f0972 0xe2c15082a31b82 0x241446589530a86))) (q (q (w 0x254445382c51236 0x23b433a895712ba 0x14fa1c5c95b00ae 0x364442583b7011e) (w 0x79410f822310d6 0x19d44ab890512aa 0x1dbc178453f92b6 0x7241678d168a87)) (q (w 0x16666068109119a 0x21ac6c881f3166d 0x31242498b130b32 0x25542a1826116c2) (w 0x1acc4a888a7120a 0xcec33a89570c22 0x36cc03182b68b33 0x1a7c19b80c50d1a))))) (q (q (q (q (w 0x22404782ef1096 0x24144aa835f0b32 0x101c33a895712a2 0xe2c20b88890a7e) (w 0x23b416288a712ba 0x1b92031c91b00ae 0x2a5440d86e70ba2 0x1fd43fd825f19a2)) (q (w 0x105446589530e46 0x1666660895d0822 0x206c4258c4d0dc9 0xe442a18771011e) (w 0x33041a0859904c6 0x241448d806312b2 0x255c4a888a7058a 0x256c02b88ed0cea))) (q (q (w 0x1a1401b40638716 0x74a2a1c6110f0e 0x1dcc3a982f1071a 0x7dc2a18cd11022) (w 0xccc12f884b011e 0x370423b87f5066e 0x232c4a98063074e 0x19d44ab8951120a)) (q (w 0x14fc20a840712b6 0x25741c584171112 0x15c47682c5114e 0xcdc42540639236) (w 0x16541d381f708ee 0xbc64ae8a590d3e 0x334408c811f1761 0x1dfc394880b03aa)))) (q (q (q (w 0xe3646589410f06 0x46408f83b51569 0x25641c6839719e6 0xa941f783eb05e2) (w 0x18c15082ed05d6 0x105420888890a7e 0x25041c58407082e 0x241448d88cb12a6)) (q (w 0x254445382c512ba 0x15c476867512ae 0x105c444406392b6 0x257429f854905e3) (w 0x35321c5c67512ae 0x11dc5c789cd18ba 0x14541c884070f06 0x25541c5835f0676))) (q (q (w 0xb1448d895d120a 0x184433a895712a2 0x13a1c5c05711da 0x2574482853f05e2) (w 0xdd41fd84b8809f 0x13c1af8477080e 0xe2c1d383b710d6 0xb14482891b12aa)) (q (w 0x23b433a895712a2 0x1662178c95b00ae 0x33cc28a87711bca 0xd0466082e705ca) (w 0xb1c6e0435f92b2 0x20ac12f86fb0fea 0x11dc2038ca71bb6 0xe9c1db886b009e)))))))) (q (q (q (q (q (q (q (w 0x2564660834106be 0xb9417482e705e2 0x254c4ad8063060a 0xb1448d89051196) (w 0x23b44ae8951114e 0xf7c6f1404f80ae 0x27e434c886b0d5e 0x18b4394880d0c1a)) (q (w 0x98417787910f1a 0x29cc4ab851507e2 0x1bca031c3410cea 0x256403182f1874e) (w 0x255c539890506e6 0x306a031c8ed0cea 0x378c40587f50d5e 0xecc1d3874d0e46))) (q (q (w 0x31bc4358bb913f2 0x23b404784150822 0x2544611884b03ee 0x24141b989590682) (w 0xd7e4a988cb12ba 0x18344f186af1aed 0x196432d865d0cce 0x16541af80630542)) (q (w 0x308c425808f03ee 0x29cc1b989590682 0x246c33a8957009e 0xb1402b88ed120a) (w 0x13e4ae8951114e 0xe3a031c1771bc1 0x2d9a1afc6110806 0x26fc41583759916)))) (q (q (q (w 0x89c304438b87e2 0x1de21d9c889071f 0x47c66883ab076a 0x29844068cf30232) (w 0xa94151878d071a 0xe2c57282ed05d6 0x256c1d9841702d6 0xd0447688a712ba)) (q (w 0x11c4379411f92b2 0xd7c08f8a73167e 0x24144aa867512ae 0x46417a411f91da) (w 0x246c08f804e8233 0xb1422782c500ae 0xc141868a32809f 0x198c3c3868c823f))) (q (q (w 0x23b433a8957058b 0x145217ac04f00ae 0x25641a08cfb05ca 0x23b4482891b05ea) (w 0x2804232430d80ae 0x25641a082e705d6 0x241448d830d05ea 0x24bc525805711da)) (q (w 0x19d45e68956861b 0x1a6407c869c86bf 0x1c8c3ae881704be 0xd7c47640f98e36) (w 0xe3602780570717 0xc321d5c6111a0d 0x18ec6d5430d871a 0x1c3c38585eb17f6))))) (q (q (q (q (w 0x255433a89570cc6 0x13c02b88ed05ea 0xc342068889080e 0x23b41af892f1236) (w 0x9f2186c04f00ae 0x155c6d6427d886a 0x2cf413e870f0e16 0x19d417a89570cc6)) (q (w 0x13c02b88ed12aa 0x2934386427d861a 0xe3633a88ec85eb 0x9f41e6895700ae) (w 0x1c7a027c30d009e 0x229a02bc0930122 0x17a4303427d9b22 0xece33a8956861b))) (q (q (w 0x118a1dac457009d 0x1e64512861118ba 0x246c20781f908ce 0xfae4ae83b512a2) (w 0x229a1f7c459009d 0x13c1f583fb88b2 0xc460fc831087d7 0xc44208c3ef114d)) (q (w 0x25041f589591982 0x2574207895112a6 0x2962188c95b1236 0xfae15082ed0b2a) (w 0xfac6ef84e7129d 0x254c4a086750c22 0xed447681f91236 0x11644ae8951114e)))) (q (q (q (w 0xb9451043eb809e 0x7e420785b91bbe 0x162406e44638cea 0x1d743e185ff04be) (w 0x20cc5c28a950fce 0x3765b38a211056 0x4cc564802502c5 0x4240c98a19094a)) (q (w 0x135462985af18ca 0x3742d985cb1112 0xed44768463129e 0x232c4a9894103f2) (w 0x246c2078951009e 0x33041fd895912b6 0xf041dd886b07d6 0x13c4ad8311074e))) (q (q (w 0xf4446640dd92ba 0xb5c32c43118792 0xcbc46643eb8596 0x3641b14463866a) (w 0x3121b1c3f507e2 0x115c47644b980fe 0x16cc64e4515809e 0x5a40b58889038a)) (q (w 0x212c119808f03a2 0xc4419782d305aa 0x145406e804f07a6 0x11a43cc8995114e) (w 0x246c4ae840f060a 0x1e6c52881ab125e 0x2574207830508d2 0x255c49780dd1236)))))) (q (q (q (q (q (w 0x19d449780dd0ca2 0xfea06ec3ef0a2a 0x13c06e81ab83f2 0x1c2a06ec951125e) (w 0x32a2119c37f06f6 0x30ba188c8cd05a6 0x167a29fc6110692 0x26fc51283f5138a)) (q (w 0x222420684690f32 0x29345fd894f1632 0xc1457585b312aa 0x2fbc41f8663125e) (w 0x28222a1c0dd1236 0xb1418885498c7a 0x14542a1883f05c2 0xb1628a83b301ba))) (q (q (w 0x1f62188c305107d 0xd7c16245438ce2 0x2ff206ec0dd0a2a 0x18fc37942c595d6) (w 0x6ac06e435f87a6 0x3764978951009e 0x1dec6f783bb0689 0x35402b82a10676)) (q (w 0x26844f483f507e6 0x2654349840f02fe 0x175430040d5937e 0x37240e8816b1112) (w 0x25044ca80d5129e 0x24bc1c4891b1196 0x13c22c88a701ba 0x34fc65d868c81ab)))) (q (q (q (w 0x1e6463a83051bfe 0x24bc48d895501aa 0x256c1d9861101ba 0x21aa06ac95d0a2a) (w 0x119c42583c116f2 0x29441ba41ab9a02 0x103c0d589590f36 0x246c4ae80dd01aa)) (q (w 0x35628a895b125e 0x3744aa8bff0b89 0x23b41d983b501aa 0x2d5c43540d5876a) (w 0x11ac20683c11112 0x322c53241ab88d2 0x27a404484fd098a 0x1e641fd8a25132a))) (q (q (w 0x374027811f0356 0x23b4497895b01aa 0x37208fc91b076a 0x35408f894f15e6) (w 0x35422b838a81bb 0x104206ac04f01ba 0x35649780d51bda 0x72206ec3c71ad9)) (q (w 0xec4440411f80fe 0xd1644d83468357 0xdd64c985b912d1 0x206c23386f70dcd) (w 0x10a42168c288717 0xed61858ace8767 0x6121ddc5170d35 0x1bfa0c2c7190e86))))) (q (q (q (q (w 0xea461587ad09ca 0x10464cb81d087f7 0x145623c847d0ad1 0xd1611c80d90689) (w 0x15f42bb85050f5d 0x16666de87ae8b2b 0x17461d6831508d5 0x1a7e0918a4716a9)) (q (w 0x1bf2212c7570849 0xcd46ac46ef8b72 0x1c261948b3e8e07 0x1c6616d82d31a89) (w 0x22442bf8b291601 0x130402447219316 0x1d0e1938b3e8e4f 0x2caa3a4c51717d9))) (q (q (w 0x1904318475782da 0x20604084928eb3 0x1d8656088fd10c5 0x1d9e5608afb10cd) (w 0x157c6c8811710b9 0x1dce1568d168edf 0x2a2a3bcc00b1afd 0x19a46f8477b8d9e)) (q (w 0x2c042dd8b288f0f 0x1e965d186528f1f 0x125a3d8c32f1999 0x198c49c47c18f66) (w 0x125424e47c58cea 0x243c2dd87208fa7 0x16ec3ab47219122 0x20064bf8d1e8eaf)))) (q (q (q (w 0x201642b83b11085 0x202623484670616 0x2eda40bc5b31629 0x352c45b48338afe) (w 0x224420f898c9137 0x22440b6896491fb 0xe5c17583f69387 0xfd41728468938b)) (q (w 0x1d344ca878b0f32 0xba41768b9a93db 0x103c0bf89ed13d2 0x186430a86e293e3) (w 0x288614586889403 0x28ce4a78123120d 0x2f722cac7230b29 0x139637c86fd09ca))) (q (q (w 0x12e237eca351b31 0x1bf423544b9865e 0x287a523c1f90dfb 0x30a50fc74f05ce) (w 0x9cc01c4a5f80fe 0xe601f8133013a 0x30a53fc1911b85 0x1fc0e24a878362)) (q (w 0x1e404c80c29513 0x2a8e02180c09517 0x322553c2d30189 0x346ca4ab182b2) (w 0xde43824ab7800e 0x2b760bf88fe959f 0x70a544c43f1511 0x10f40e14ae18aae))))))) (q (q (q (q (q (q (w 0xcd46b94af1820e 0x6440c688d295e7 0xab433382de8323 0x10c0ae4afb80fe) (w 0x2c5e0a980c2962b 0x2c66102820d1075 0x1ba2595c1290f75 0x57a598c3b10afe)) (q (w 0x10a44664b398ab2 0x6ae0d5889496c3 0x2e3661483b11931 0x1f7a5cdc10902c1) (w 0x2e8e0058007001a 0x2ee61a085170d39 0xb7a0efc18303bd 0xb640e04bc180fe))) (q (q (w 0xb4c66642d98886 0x6040c1871e8887 0x2f761f08d3c8307 0x2f9624986690f49) (w 0x22125fec1ed1109 0xf4c6d34c0d8b76 0x5240e6859c9833 0xb2c3bc41cd8a2e)) (q (w 0x220a615c2971837 0x346fa4c4d83da 0x10d469e4c5d8e0a 0x7dc41d4c5f8872) (w 0x1c146fa4c8d83da 0x3234665883c993f 0x32960f68b42991b 0x2712653c1e91119)))) (q (q (q (w 0x1d343a7878b0e4a 0x1e3e0f6878e9977 0x3316439820b1271 0x332e0fc81f310cd) (w 0x33460fc820b10b9 0x327e0068d3d193d 0x34005800711a1 0x7cc0f6885a99f7)) (q (w 0x21740ff887a9a07 0x198c59e4d039a06 0x2e8e4bd8ba29a3f 0x352e4b4817f1251) (w 0x2ada67dc96319f5 0xb44613485190a2 0x172c44a4ab794b2 0x35662c0885c9a9b))) (q (q (w 0x21726a6cd4d1325 0x20e26b1c1f70412 0x358e6b1883d03e6 0x7fe43981ff1121) (w 0x88e111832b08ed 0x32fa6bbc4331001 0x10cc67d4d7f89aa 0xb45474d95886e)) (q (w 0x36ae3828a62951f 0x26826d6c6631841 0x88a6d8c1491482 0x5fc4b54223886e) (w 0x26427f4db39256 0x21340bf88449b77 0x36f60e981cf011e 0x370e09d813d0485))))) (q (q (q (q (w 0x272a61bc437186d 0x5c44a4dd189ae 0x252c46e89811326 0x12842b94dd39252) (w 0x2c0038d4e9baf 0x1b5c21c87a89a9f 0x247221cc4390cd6 0x30dc23b46d79a5a)) (q (w 0x5b448e47a9843e 0xa1c1e24c379106 0x22540f68dd29a5b 0x2d0c4d0888a9bb7) (w 0x378619580c49bbf 0x255a6f1c23f0cb5 0x246a6f2c8730b02 0x13da6f7c8650b02))) (q (q (w 0x2ac5f544f785ba 0x7760ee8d668157 0x10e23b7c3890edd 0xcbc57d443984b2) (w 0x2fae12c8ca895f7 0x1ff25edc61717b5 0x87430446178c2e 0x32a60fa8da48ffb)) (q (w 0xe8200bc1ed002d 0x3940ee43a19402 0x2bee2168afa83bb 0x1d5a5b7c40f16dd) (w 0x81447a475783da 0x359e168877891eb 0xfc2623c175188d 0x5d444b4da58582)))) (q (q (q (w 0x37de0f7883a9be3 0x22425a3cb4710b9 0x11da700c8b103ce 0x79c6fb4e038866) (w 0x14544a04df7968e 0x246c2bf891e9c0b 0x381e63287d09237 0x32344278ca71155)) (q (w 0x25dc2bf895c994f 0x380670088729c13 0x25d2705c1e71119 0x105c46d4dd39ba6) (w 0x30e62e18c3891b7 0x220c422808f1985 0x7ec41e4e0d923a 0x2d1e6fb8b4710f6))) (q (q (w 0x233464c857f0c85 0x383e0448ac89bef 0x384628785b3138d 0x262c4ab857f12e1) (w 0x385648d89289c27 0x385e3758d831151 0x11da706ce0d1141 0x8fc6354e198662)) (q (w 0x387603f80c89c37 0x387e6658cd11145 0x2192104c209108d 0x1bba710c9170416) (w 0x19ea509c5b91426 0x64c5d74e238132 0x371e10e8dc68327 0x2e62097c12f1655)))))) (q (q (q (q (q (w 0x16c42d7850f0b66 0x2e6610488669657 0x2a240e1843d0019 0x3f4021804517f6) (w 0x2ff65fe88a29c4b 0x6fa713c0430015 0x27846494e29843a 0x2ed2715c4fd098a)) (q (w 0x24c25dac6830cfe 0x7e443d4c0d981a 0x16b25fecbfd040a 0x7e43dd4e2d8bbe) (w 0x1140614e2f918e 0x8e411d869c9c63 0x1c6038899a8477 0x30a4cdc57f12b1))) (q (q (w 0xb345f54e338112 0x230a71acdad15a2 0x8fc128824115a2 0xf045884e378486) (w 0x38ee22b80009c73 0x103c61dc6b11875 0x38fe25f81629c7b 0x1354720cc1f09f5)) (q (w 0x391620b8c3a9c87 0x1102723c45b0001 0x3b4356444186f6 0x82c41c4e4981d6) (w 0x7e46904e4b841a 0x393e10287e89c9b 0x2c644428203108d 0x22bc0fc89368407)))) (q (q (q (w 0x2b0e5618ce29633 0xada728c4a51591 0x115c346865907d6 0x32f624c8cbc9ca7) (w 0x39561a985310d59 0x2e4600481a11721 0x149e57e85270ae1 0x395e24684ef18a5)) (q (w 0x33a272cc0a30cf5 0x12845c08cd50486 0x2a7e54f86fa9703 0x2e42549ca9315c9) (w 0x1dbc13e4b9189ae 0x272c26c8b8084fb 0xa413a476f9362 0x18c42618a8505ee))) (q (q (w 0x1772014c63b0d1e 0xbde589887f03b2 0x20ea43fc2011071 0x216a674c1fd040e) (w 0x93c70d487f90fe 0x8f41268b9e9c37 0x396e673824319ce 0x1d7a70dc2431c35)) (q (w 0xb54043475f833a 0x2b2a16ac0c3018e 0x324466f4e5d83b6 0x13ea72fcce71923) (w 0x85c3024e618c96 0x65c0cd87de9cc7 0x66e05187de832f 0x21fa5d8c47f1761))))) (q (q (q (q (w 0x1d9c480487f99d2 0x33a66f8896a8ecf 0x37c60fa81eb1075 0x2cbc732c17f0b39) (w 0x364c4554e679342 0x24c26b1cd6310de 0x222a6c9c8a903f2 0x228a734c8a903d6)) (q (w 0x39ae442886703ce 0x17ea736c1f110b5 0x3222fdc175082e 0x26ea737c0430662) (w 0x27c471d4e71876e 0x367408989989ce7 0x39de36284009ceb 0x392c4378207109d))) (q (q (w 0x364e6c9895e9c97 0x33ea4ecc3a713b1 0x273cc335065e 0x191467d4e7b889a) (w 0x32163228c849cfb 0x39b273fc4a90bc5 0x20ac3774e6d83d6 0x95c30e80369d03)) (q (w 0x7ac4554e838c36 0x3a165fe8933111a 0x15c466e80e70d59 0x28ee51d81ce9d0f) (w 0x3a2649882051115 0x3a2e2068bc31685 0x2e667258b991265 0x24e2746c6eb07e5)))) (q (q (q (w 0x1d8423549df93be 0x21740fe887a9d1f 0x3832735ce6b1cda 0x24ac44188a11b42) (w 0x4d42534da1923a 0x1d6613487589c1b 0x1822736c155037d 0x114c4724e918432)) (q (w 0x21ec100883c9d27 0x22441028970907b 0x25d40fc88b49d2b 0x24240fc889e9d2f) (w 0x36ae69e8daa9d33 0x201a41ecdf11079 0xc0a55dcc391576 0xe54182808904c2))) (q (q (w 0x1d4c3c2846b03a6 0x374c45a4c398f42 0x37c622788b29ba7 0x9f66c8827d113d) (w 0x17ea6c8cb590ac9 0x1b1462e45fb8b86 0x199c5b64c5d9052 0x3a6e520856896db)) (q (w 0x1e0274ecb050c01 0x26846c64e9f9452 0x112c0274d8d839e 0x36de6db884a9d43) (w 0x1b6a751c08f03a5 0x1b6e2008da706fe 0xf8a752c0790381 0x265c63843e386fe))))))))) (q (q (q (q (q (q (q (q (w 0x10446714ea793d2 0x8746724ea982d6 0x3ab622889109d57 0x2aca757c16b03a1) (w 0x2aca06dc54101b6 0x2d22559c54d019e 0xf3c14f4eb18a5e 0x2cfa14fc26b0c7a)) (q (w 0x73a16bc7d905ae 0x33e088814d019e 0x61c088c09f03c5 0x814449820d10aa) (w 0x3ace0fc88b303ca 0x3ad604d80970fa1 0x1a1c4d486351661 0x2a1e543815e9d6f))) (q (q (w 0x2a1a75cc6751311 0x78c0c487d1007e 0x83442a8eb31d6a 0x82c43a82051126) (w 0x2a1e0f281f91166 0x2fea759ceb911f1 0x197475b4ebb9c62 0xec44fa8b6f0f3a)) (q (w 0xc140ab86f1131e 0xa3c4c880c50186 0x7040df85b31d76 0x116c4938eb3162e) (w 0x256403c818908aa 0x4b40988eb50fa2 0x11644888a87024e 0x22cc43a889310aa)))) (q (q (q (w 0x7e41058205041a 0x2002543c1e512fe 0x10dc21981b715ce 0x2b9e33a88f8836f) (w 0x2c5e543844f1275 0x200275ac44d1275 0x41c06082230662 0x3ae275bc15302aa)) (q (w 0x1ea275ec93b066e 0x3af4060804302ae 0x1e40338eb511f2 0x215443a893b12fe) (w 0x3ad61ea88008f53 0xcc440083d502cd 0x3af644981b100fe 0x11dc75ac3db1d69))) (q (q (w 0x6dc061807f1d7a 0x1ea43e8802d004e 0x215443a893b01ca 0x34d440040279126) (w 0x1fc75a84770866 0x2f46b68800836f 0x1fc75a81b70662 0xcc455141b79126)) (q (w 0x6fc21b84331002 0x6de44981b71d6e 0x1d3c51f89c90acd 0x1ea65bb81d5098a) (w 0x10c06481b902cd 0x3ad423b84331002 0x200408388f09547 0x23c655180b50662))))) (q (q (q (q (w 0x1fc21b8e6d0445 0x224c01381b711e2 0x7dc0f6887510aa 0x79458b88b303e6) (w 0x6fa013ca871276 0x1fc21b82231562 0x39bc40041b78656 0x35da478c1b7020e)) (q (w 0x23c40ae81bf0086 0x2002478c1b71d6a 0x3ad408381b91c32 0x2f470188009547) (w 0x23c4551815d0086 0x215444981b71d6a 0x113c45981f703da 0x9c543893b03ca))) (q (q (w 0x31404487a8817b 0x2564091857f02d2 0x1142ec857112ce 0x7242d983850192) (w 0xf7c4c78ab112fe 0xcac03f84370446 0x1124493844b1222 0x6cc58a8800818b)) (q (w 0x5820dbceb50866 0x11dc1988801020e 0x224c0628eb5036e 0x7940fb81ed10aa) (w 0x2f40138a871276 0x9e543893b1be2 0x9c43a81f31be1 0x2b9a013ca871276)))) (q (q (q (w 0x25ca05ec989089a 0x2152013c0271a76 0xb6c0e440c596f2 0x7020dbc67309ee) (w 0x2562198c0790312 0x13de2bf83858ede 0x1f423d4c62309f5 0x16e42cd48f18152)) (q (w 0x2a8e0a48930950f 0x219a4f0c9e10acd 0x29145884ab183de 0x1682522cd6f0d62) (w 0x3a6c0ea4b15898a 0xd040b5869e962f 0x34d61a0869e96ef 0x16826bbca390acd))) (q (q (w 0xdec3864df18a2e 0x15a2701c6cf0de2 0x2a4c67847bd8f7a 0x386607a88b49527) (w 0x31fa597cb2f0b41 0xd044924c7f892a 0xd040bf869e9cdb 0x16143ee85cc9cdf)) (q (w 0x5b45978b008b9b 0x290652085648fbb 0x240275ac0bb09fd 0xfd275bc867022e) (w 0x1d9a160c2c90582 0x16cc2cd42c98ec2 0x36461a08d908ecf 0x243a75ec457121d)))))) (q (q (q (q (q (w 0xd041cb4ebf88b2 0x3b0e22980009d83 0x3b162f482130c09 0x18043808aeb1461) (w 0x31b63388c6c9d8f 0x3b260bf8b2f13d1 0x2472765c5170b39 0x33626efcddf1b1a)) (q (w 0x39d266cc11303e2 0x1db41534e7583e2 0x17427082a78992 0xfcc73285a1057a) (w 0x203c3958b8f07ee 0xaf60bf869d1022 0x3b0a3b6c1f11659 0x36dc0e84ecd87ce))) (q (q (w 0x11544534db7914e 0x37b622f8ded01aa 0x37b449784491d41 0x3b3e01680c29bdb) (w 0xfba06acea101a9 0x16e42ff43ef88aa 0x3b4634789569d43 0x31c0d8802d02bd)) (q (w 0x3b4e182803f0192 0x1e644ca8e3303a1 0x3b3c0b283a708d6 0xfc0b48ded0362) (w 0x26642354e3394fe 0x59c0af83a7021e 0xfc0b48ded1c66 0x3541f788a714fe)))) (q (q (q (w 0x35453f8ed3125e 0x31a4ccc0d50892 0x10b45b04e33805a 0x2d8610e8998885b) (w 0x16342c486b10b31 0x16cc3bb85ff068e 0x70c212871b0e46 0x119c20383650586)) (q (w 0x32c52887990fc2 0x29f40a2874d132a 0xb44ad81d3166e 0x57c1d383e1021e) (w 0x2504465895302ce 0x69c1f489051bda 0x13c224892f04ee 0x322212c089114e))) (q (q (w 0x9340b280790526 0x2d8421280fd028a 0x8743fe89510086 0x20626180808b33) (w 0x594149829b0192 0x4242cc802d0062 0x254410e8955084a 0x10965b080430ffa)) (q (w 0x51401a80810185 0x59c0b2810901fa 0x8744aa8293052e 0x87406384250086) (w 0x130a040c4250086 0xfbc0404297806a 0x1096229804e8103 0x1cc2768e310925))))) (q (q (q (q (w 0x42407e8a190556 0x255403f81bf038a 0x26640278081085a 0xbbc1ca42ab843a) (w 0x11ac53e87990ee2 0x292c0af810f1896 0x229c4828ded00fa 0x112449788ed07de)) (q (w 0x20410e88cd020e 0x166621282ab009e 0x15441c3815701e1 0x166402284930aae) (w 0x13d403c8a190696 0x233408381c3037e 0x20421689550556 0xaae10e8999009e))) (q (q (w 0x297c46644f59556 0x13d40af821d020e 0x87404082ab007e 0x140c173831a8557) (w 0x92c3aa87ad0eea 0x119c1ca82c304f2 0x17fc2c6858908d6 0x1f4497895b1496)) (q (w 0x2cc466844906c2 0x70c0df85b300fe 0x3f439287990fc2 0x29fc0a2874f132a) (w 0x254c087802d03a6 0x2bc6f689411196 0x1ff44a8821d120a 0x20421683ef114e)))) (q (q (q (w 0x1f61558089009e 0x8740df80b302bd 0xaac0278081085a 0x26450c407d80fa) (w 0x2d8403e80fd013a 0xdec5e9407d8556 0xaae31186ec8103 0x1bca18dc07d10d5)) (q (w 0x13a1f1c6ed07c6 0xebc18d43ef8892 0x16ec2cf431b9112 0x13c229838c885b) (w 0xa0e14187f6871b 0x24bc52589ad1675 0x233227ac6df1bda 0x1c2c215842f0a92))) (q (q (w 0x18d44d745898cc6 0x256c525858d860a 0x1abc3ec868d0d0e 0x37b4224892f0b12) (w 0xe344ab8663009e 0x1a342c686868b13 0x16660b48db68b1b 0x37b41d88cc1153d)) (q (w 0x1434234477592ba 0x14366f688350f42 0x1bec3fbc6af0801 0x19743ba895b0a1a) (w 0x1436203892f12ba 0x118c4ccca9d1b4d 0x1c664ad8d450e32 0x1c641d88cc10b19))))))) (q (q (q (q (q (q (w 0x24bc4768ded0a1a 0x2e2402680ac8a1b 0x212c654811909fa 0x35cc453871b08c6) (w 0x107420c845504ee 0x192c3338775119a 0xec4660858d0cba 0x37b44a088cb12a6)) (q (w 0xfbc497895d11da 0xe344ab84250b12 0x1662026c04f120a 0x37b4027840508aa) (w 0x351220cc42511da 0x1064156864d153a 0x265454a86990676 0x37b44258ecd0f32))) (q (q (w 0x1434497860d12b2 0x13c482842507de 0x1624026895b1b4e 0x2cfa20cc38d12ae) (w 0xe344ab841908c6 0xe9c3fb804d12b6 0x255c026895b1b4e 0xe34328404d871a)) (q (w 0x13412c82550672 0x1e7220cc3ef084a 0x33041da868f0b92 0xce420c895b1496) (w 0x23b44828ded1096 0x16241c68957084a 0x96412a83ef125e 0x18042224419809a)))) (q (q (q (w 0x26a437c86e70b66 0x11ac3cd879d14a2 0x1f43d4868f060a 0x192c3ba841f1112) (w 0x292c660858d0cba 0x255c4828ded12b6 0x24bc2c4895d071a 0x29fa222c41907de)) (q (w 0x107c20288891712 0x294434c86fb0676 0x118e3cc879b152a 0x11a4235841f0635) (w 0x118a18dc9051bda 0x1934325831b0fee 0x18344ac87d90cba 0x24bc2c4895d009e))) (q (q (w 0x18e4040841907de 0x1341c68957088a 0x255c222863915da 0x3584444404d871a) (w 0x16cc2dc85cb129e 0x2042dc8db88103 0x1be42d9860112a2 0x292c235879b14a2)) (q (w 0x37b4027895b1982 0x325c040c92f12ba 0x19741828a0907de 0xe344ab86870d1e) (w 0x1c2a026c04d084a 0x16343578cc11b9a 0x115413e431b9bda 0xb9c425839500fa))))) (q (q (q (q (w 0x1e843c28081076a 0x13d43728889104a 0x1974331895d1982 0x13c4978a4b0636) (w 0x109447689051bda 0x18e44ad863d0c6a 0x11241c68957009a 0x20635a804d809e)) (q (w 0x1e8403e83b51095 0x1b9427a88251112 0x16244ae89051bda 0x345a03ec92f0c6a) (w 0xff41a688cd0c22 0x13403e86af0102 0x114c476838d12ae 0x3641a3407d809e))) (q (q (w 0xb9c1748a3b0b52 0x2dc47478b850eee 0x6435c83448103 0xe4c1ca86e500a6) (w 0x1dc44d481cf03a6 0x2043cc879d132a 0x23b403e886b04fa 0x254c22a8453114e)) (q (w 0x24146f689411196 0x2574026869307d2 0x256c31a804f0b12 0x13e1f78a4b125e) (w 0x13c1c6863d12ad 0xda027c38d14e6 0x1094027804d0c22 0x136027804d0a3a)))) (q (q (q (w 0x134027838d1da1 0x35e43708cf0809b 0x1f6c3c281231a16 0x145c3eb880d147e) (w 0x1f60ba859e809f 0x10b2040c40d1585 0x2fbc48a40d982ea 0xe363588a988637)) (q (w 0x4c161836f1569 0x11ac067814d0502 0x294a140c1d3029e 0x22c2161c5050a12) (w 0x101c6fd436f889e 0x940ad8046876b 0x18c427f828d016e 0x126c30486f30986))) (q (q (w 0x7ac41040258c7e 0x10ac2178ba2808f 0xf1c1e78ba2816f 0xa06140846682b7) (w 0x4ee09d813d0fbd 0x22a209ece691261 0xa3624e85671466 0xf3e49483b1122d)) (q (w 0xfbe4598b5f1221 0x244445980271751 0x25940bf89248833 0x10b66658932884b) (w 0x35e2217ca2b11b5 0x28d463844459472 0x193c18144639af2 0x25cc6fe8a78893b)))))) (q (q (q (q (q (w 0x161c2bf846710ea 0x24ec01383e90762 0x31d41828b3e8987 0x130c4c78bcd1322) (w 0x369a261c0271276 0x171450b44f587be 0x14364bf83cd09ea 0x15fc43a8b7512e5)) (q (w 0x1436286898f0b0e 0x3aca28ec6650fb1 0x2fe443a458988b6 0x273c2bf859112b2) (w 0x2fc435784070aa6 0x1b7c0138ad70e1e 0x24ec22c89110762 0x154e2c48663089e))) (q (q (w 0x1f9c5fc899b0bfd 0x2084585879f10ea 0x17ac2a8889314f2 0xec422a8927004e) (w 0x113c49d84591222 0x29e458545998b66 0x304c09885df10ea 0x16cc227893b0ae6)) (q (w 0x38d42a985991802 0x198c22a86df08b6 0x20cc4ac45538b12 0xec401386630aa6) (w 0x113c49d84591222 0x13545d745538b12 0x16e444989670316 0x17fa2c4c97f0b96)))) (q (q (q (w 0x259a27bc02709ee 0x13dc2dc85890bc2 0x2644638879f0fce 0x115449380270aa6) (w 0x24ec22c89110762 0x1f44b344f7889e 0x76c27e8e5d098a 0x20843cc8a250c12)) (q (w 0x18042d98d7d1126 0xec422a8927004e 0x113c49d84591222 0x263a03ec4f712e6) (w 0x17120edc07d179a 0x76c03e898f12fe 0x2eec3a2858883b7 0x249c0138991081e))) (q (q (w 0x263c227893b08aa 0x2f340ed897300fa 0x20fa03ec07d131e 0x76e5688dad0596) (w 0x3ae2165c6810e1d 0x1f622d800100fa 0x256227bccb51681 0x13dc08781230ae6)) (q (w 0x23e424d84571222 0x2fec2ef89670cea 0x25fc53c840f1322 0x249c03e88b3004e) (w 0x29c44ac44f78b66 0x27a44ee80890aa7 0x15ce03e88b3004e 0x272c4ac89bd0831))))) (q (q (q (q (w 0x24442b9896709aa 0x1e6447c899508ae 0x9c27b84690cea 0x73a27bc92700fa) (w 0x5a428784951d36 0x13542d785ab0a02 0x9c22b89110246 0x22c4c07d1166)) (q (w 0x13dc2c485998cea 0x2a46ea87d08b13 0x162433a88f9014a 0x314447840a589ee) (w 0x13542508c651606 0x2944ac867511f2 0x207440040a589ee 0x21d44c78c830ef6))) (q (q (w 0x26441d783b114f2 0x1e6463a846b08d2 0x115c4888573132a 0x249c013867511f2) (w 0x29627b80a512ce 0x22cc0bf8acb12cd 0x1a0c05240a980fa 0x13fc313849c814b)) (q (w 0x284347868d09fa 0x188c71a449d8652 0x264427f8a09179a 0x262424e800113e2) (w 0x1f44598927014a 0x198c16244f7804e 0x16262038a790ae7 0x13dc04489e913da)))) (q (q (q (w 0x25fc0bf89f11322 0x249c03e88b3004e 0x2944c4849d0002 0xe9c0b58b8689ef) (w 0x2dbc44982b50f36 0x26442d985d918ea 0x200463283050cba 0x1f4434786871412)) (q (w 0x126c3118b6d15e6 0x2b2c59184d5013a 0x22cc013897f1afe 0x127422f892700fa) (w 0x262427b896716e6 0x369c4c742b5814a 0x13de1d383b1093b 0x263a2a9c1230aa5))) (q (q (w 0x11aa2e2c3b1167e 0x1bfa27bc02709ee 0x307c4c8865d081e 0x2ebc2d985df09f6) (w 0x5ac26a88930b5e 0x27a40e8896702d2 0x1f4459802712fe 0x1e6c5288799132a)) (q (w 0x115c2a989108b93 0x23c05488f9039e 0x1e644ca85c90112 0x172603e88b3004e) (w 0xace26c82b30cb5 0x22cc0138553039d 0x154e22b891100fa 0x21d473a83b91929)))))))) (q (q (q (q (q (q (q (w 0x1f440658a830e26 0x23644be89490946 0x128e03e88b3004e 0x130e09184c30acd) (w 0xacc251862792b2 0x22cc4bf86b30926 0x115c488845f00fa 0x2a42a9874f147e)) (q (w 0x33dc18144a3892a 0x18a431184f7060a 0x189a27bc4571222 0x125427b84a30932) (w 0x244422f807d1166 0x154c3a78a3f08ae 0x24442e884ff0152 0x23c04588f908ae))) (q (q (w 0x1f44598027011a 0x117c26144a38b92 0x115c488874f147e 0x2a40e884ff092a) (w 0x130e013807d1166 0x13fc26184a112b1 0xad442a84a30b92 0x130e49380a51312)) (q (w 0x34044f685891321 0x128c0e884c30002 0x22cc013897f0152 0xad442a85c900fa) (w 0x128e49380a51312 0x264444984070ae5 0xc2c6808ea908d2 0x22cc013897f0002)))) (q (q (q (w 0x31c2261c92700fa 0x244441f89910b8a 0x224261845705f2 0xad442a85c90946) (w 0x2944c48927004e 0x44c1db8da2814b 0x2cfc43a898f1b36 0x5ac3048475045a)) (q (w 0x26241c78893082e 0x244403e88b30cea 0x24ec22680010896 0x1a3215ac927014a) (w 0x19d44c486630ade 0x113400082b51322 0x24ea15ac0a51276 0xfba05ec0a5017a))) (q (q (w 0x256424a850d0152 0x9c0448a7109fe 0x24ec493844b00fa 0x2eba054c0bd014a) (w 0x224c4bf84d5158a 0x5a40bf816b12ce 0x2d7a17cc07d1166 0x12541f7c9590a1a)) (q (w 0x22cc01384fb1396 0x11d6225891100fa 0x9c24a84a107dd 0x112c488807d1166) (w 0x224c3318c7887df 0x299406c89910b66 0x29ac23a84c51696 0x22cc17c81d10e9a))))) (q (q (q (q (w 0x259a06cc02700fa 0xbe41f780d91646 0xad44b980bd0152 0x29649380a51276) (w 0x21a054c41108d1 0x1124052405f80be 0x36610e8d42817b 0x345215ac0e302c5)) (q (w 0xc1469742f9875e 0x10460fa8ea287df 0x2ea2114c2290191 0x16c223ac1231d36) (w 0x1c12251c5af0bea 0x7c421644c38642 0x387c43788ab085b 0x14362f18bb289ef))) (q (q (w 0x25c22a9caa3125d 0x23f4234456f9bca 0x226c45545739272 0x171658c896e8b13) (w 0x19522e4c67512e1 0x45c2b342b18562 0x10bc5a145e38b02 0x17d667e80ac885f)) (q (w 0x189e73286950ddd 0xbd2326c3251ae5 0x17fa17ac4890d9a 0x148c66746518afe) (w 0x187c6b346818912 0x1ae66dd81bc8d6b 0x1bbe1d38e3f09f5 0x221445181e9108d)))) (q (q (q (w 0x34ec7424719907a 0x4be099812e8eeb 0xa7a216c1470859 0x844198429f866a) (w 0xbd624882f48663 0xbe23fbc4f31cad 0x124434042f983e2 0x20f66d48c668d03)) (q (w 0x3aa211bc2370ed1 0x1854141476983d6 0x185600186b88507 0xa3206dc47d01b5) (w 0x87475d428d8abe 0x212e3108ec68d73 0x2a21fdc46107f5 0x1a054c08f0616))) (q (q (w 0x15a2435c3db07aa 0x2f642b248cb892a 0x23b62bf881e91b7 0x1942478cadb113d) (w 0x33f45384905943a 0x18c24adcceb12a3 0x22324aec63d150a 0x145c733499b82ea)) (q (w 0x22d428b8714935b 0x388448f49af9152 0x340c705886e937b 0x21f643e859c9433) (w 0x19943468c2b0d0d 0xb640e146659a12 0x21941e0892885b3 0x18f4510862c943b)))))) (q (q (q (q (q (w 0x292e6d782b69443 0x297e6c28c3703a1 0xd5629883550d59 0x24f2532c0670349) (w 0x23c445a4a739d2e 0xf3e1e788fe94f3 0x243c49c83b11315 0x1d416d839e94ff)) (q (w 0x2a0e1d88c70873f 0x24aa54cc40f1ce9 0x2a8e53b8883083e 0x130a555c6c918e5) (w 0x14dc2d844c3864a 0x103c53d45378b5e 0x2ad626f8a8094f7 0x136429a88030569))) (q (q (w 0x1ad432d42b589aa 0x135c0c946b58ca6 0x168451483f68327 0x15a2561c5170682) (w 0x180251cc3971472 0x31842008025027e 0x2b5c49f413f8c72 0x13c256dc5b30b72)) (q (w 0x34c48e4aed88b2 0x230448c8927123e 0x2d8662186589617 0x22344998201109d) (w 0x1b1446b42038406 0xfc10a815e8d8b 0x1b1636286b491af 0x2dbe07680eb141d)))) (q (q (q (w 0xfc402c82bb046d 0x103474642bb87e6 0x12cc1b54b8790f6 0xc7c19185a486d7) (w 0x2f4e22684f69777 0x2b925ecc6751c75 0xd0455d4bf99452 0x18d432e8aae9803)) (q (w 0x19b2557c68f0d1a 0xf4c3784c138a2e 0x30de1ea84769857 0xdf60b2837d02bd) (w 0x220a621c1eb08d5 0x28c2375c16d0dd6 0x2472625c5e9111e 0x31a375cd830dd6))) (q (q (w 0x11cc0e7405f80be 0x31863388aea88e7 0x33c2633c6c11649 0x202c3c58ae515aa) (w 0x21b41d7893095ab 0x24040fa884298f3 0x2b7656e8906992b 0x21b264bc3251a5d)) (q (w 0x253c49889691c72 0x22c40f58890929f 0x22d42c3885c996b 0x332e0fc89f09983) (w 0x272c27f806b1701 0xdac2ff49b19362 0x1e643f0846908ce 0x10343a689950e8e))))) (q (q (q (q (w 0x524536878086d7 0x1a4c3a247818a2e 0xb2e33582ca8e8b 0x319c6d4837b1b55) (w 0x39221bdc0751382 0x14942b84ccf8c22 0x21bc10288668a4b 0x7f4446485b90b6)) (q (w 0x242434f88aa99ef 0x345625b8ab29a03 0xce241bc83707e9 0x348a68bc83f0a92) (w 0x2bd2017c02f0062 0x2b344638533199e 0xdea017c02f0c22 0xa2c6c34031873e))) (q (q (w 0x1c9a1bdcd051a8a 0x7d44584727853a 0x227a6a1c93910a6 0x37f45584c95992a) (w 0x37f441c4ab1908e 0x7d655881f103ea 0x3992558c71909e2 0x33c26b0c517009e)) (q (w 0x4b40f14d678d62 0x373c4634d838136 0x5fc2d04d858896 0x112c5c488c69b0f) (w 0x2bb40fa87189b37 0x135449885171d92 0x184449d8d9b098a 0x23c2288917125e)))) (q (q (q (w 0x228c42384570002 0x1294139863308b2 0x7d622588c71b0a 0x22cc4ac876d10e9) (w 0x25f46878952925f 0x184e30c861312c2 0x22c230cc57f0ac5 0x22d24a9c853011e)) (q (w 0x32fa687c87703e2 0x1a845864d85899a 0x14378837906ba 0x11441e98133074a) (w 0x1db4439413384e6 0x2d4a139c8b1084a 0x370c253435d8c72 0x2c321bccb0d0006))) (q (q (w 0x45452044a78c22 0x22c443982730a2e 0x2f642b7898912ca 0xc00281f50266) (w 0x114406a84a708b2 0x4ce1ae8cc706f2 0x179c2ab8c2b0461 0x373c24986090c02)) (q (w 0x187422c8133195a 0x112c2528b530c7e 0x31c44cb89a08267 0xb7c27981c483eb) (w 0x15540af40838106 0x3a40728af4838b 0xb7e27986908463 0x1dd21aec7491109))))))) (q (q (w 0x1c403943798896 0x2644e884cf00f6 0x1ee333865880e7 0x129e24a808908e9) (w 0x1306260829d0c91 0x1f3c3e387a10715 0x158454a87148717 0x3642267c4630f32)) (q (w 0x25c0f144f38a2e 0x27c53841898312 0x337c2b58cdc8d23 0x353c69e8d048d43) (w 0x29066ec862c932f 0x132615c2a107ed 0x191463e4d0594e2 0x31f604489d48c8b))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425454),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,14832820429),(11,2535548817783202240660741470543901),(15,12619041168280206852168),(17,130868802688602808906743815),(18,16711950537),(19,16241279009),(20,132504641650870),(21,109412682498185),(23,1094495118860345408),(24,139104933011676),(25,10604134430),(27,1044959370579132584),(28,100615582785671),(35,11806208973589243486237),(37,8596975459854200217740),(38,14362787926),(39,859166961513258265664530341919),(43,122406174417886809864421391),(45,12953460790),(47,505132735110898818910633697416),(48,9335156008563756302517),(49,117570471193471488694116358),(56,1400971),(57,13758505099),(58,1139547611231649980),(61,132504708554922),(62,16241647730),(64,19647221500734295620403217),(65,507612242114560930430376452250),(74,163421989087055435124835434502),(82,16241868914),(84,19647258389713345988214801),(85,96217066496030),(91,9335133469124001595504),(94,16241926258),(98,1089994815150374928),(103,708186330525489717430808944659),(105,2332717292596215017449750878502944),(106,14362820694),(107,846853145309220565352855535686),(108,7416298266895443984529),(109,2028471242300489109506482273075206),(110,6752323570481717518472),(111,8117414157133615882380),(121,716156463526002742),(122,9335174030106943537182),(123,139104597450940),(124,61479310120983581664321861974965420066),(129,123709823377553),(134,121508719665298),(136,720663361889681553),(140,117570471175457090184601610),(143,66497856833787026402869393),(151,824242854582894622),(153,16711606407),(155,139104932528309),(157,8855405529915917942896),(158,8043645194137707954209),(159,136905372762337),(164,12618090910408166268950),(173,8855270421928506237040),(184,136905372827849),(193,122407096840672632358789126),(194,1825580289944514897476308764278790),(196,5903674262249538723979),(200,8264983604474263158880),(201,1026941124986773643),(203,8855279415932480438384),(205,8855153307995283177584),(213,9150404801458388541468),(215,11843327642267988451354),(219,623994324093756131316914692244),(222,891808394335355014),(226,7859263322892843270280),(230,7018560508610361091499881717309471),(236,1026942225236975816),(237,1139543212044009646),(238,85222285762590),(239,27505829673574941681926150),(250,309512515282083774287235506198),(255,8855139800492855271457),(257,1008911880117420065),(260,7084198295981418356761),(273,869295894763380881),(276,7121235930108675588232),(279,15101075601),(280,14698078355),(281,139104060121269),(283,30225064158939170161885194),(285,203417369329699),(286,91819019944070),(287,94018043199622),(288,98416089710726),(289,124804368777350),(293,14905419600110310195234),(294,92918531571846),(295,95117554827398),(296,99515601338502),(303,2900067),(307,1324083581899038726),(312,15168036999),(313,5801363423756554793225886947270721),(314,819750800968704134),(318,963870386419859479),(320,239478555724302879372056982676053456799775627191435274),(321,33853797089752859659304994),(324,125732122414916735919767560),(326,846816880043695580120248672326),(327,134706416558269),(331,1044945624603099271),(335,1085468126852882577),(339,2804242894467625213962),(341,136905574080711),(343,118210789040295),(344,129757540212911),(345,15168037003),(346,529902417668022663999149777032),(347,837765199746654346),(349,6368924221690545833409223779008552),(350,284755831075894770665110487071),(352,1414190210337841178),(353,14315123814493300736017),(354,9335137998564903846045),(356,1116998272919207993),(357,139103389319341),(362,61661120461090940959932552),(363,16712081581),(364,5111711971772808855189187672096916),(367,1085495068377850032),(369,94902890714777104454901799),(376,16712007737),(378,1139547609620979900),(379,623996742166846374650895376584),(380,2398324453952106733582),(384,13288988839),(390,139103321718941),(391,16980517065),(392,16980516913),(397,8892321535513731235894),(408,8117283551094550700171),(418,282270278373146871828672757766),(419,11289920815357093109778),(424,9150422813659485626426),(426,1094498968694907027),(427,837769598330101906),(428,1089973376620331187),(429,1089971177462849682),(430,7018189138991282721664266175774751),(431,136902688039065),(433,52174511276858908223245567086349860904),(437,390660774542806199975480254115423709274138),(439,131954348261406),(441,1121529914052755630),(442,9298276025712023183453),(444,100615918420001),(445,9187564045975093166254),(446,815239503753166984),(448,26599578080260235488075790),(450,16241279062),(453,849264650346164774728439889952),(454,37783396492986989851140125),(455,15101075613),(460,5903674262249538740366),(463,1139547611231649965),(464,62476231120297846563851675032787419202),(469,139104933011638),(473,6973711533059362496566),(474,57123921881760154756759566),(476,11806208973589042167833),(477,13651113095329869389874),(482,2028399433919380983149711151349784),(485,869296444452053046),(486,139104932995265),(487,9150449853955188408377),(491,136905506693301),(494,132506990420141),(497,9187523489386238115992),(498,1116998273120780440),(499,11806208971939372072977),(501,13557440685),(503,139104395534385),(508,9150404799260976144438),(509,34712057819312087065511462699363766470859855093794),(512,16712106225),(513,1851527),(520,10551830369978246414353),(524,86447125146319662665621518),(530,8855419042361449373723),(531,851266649557827642),(534,1008911871862104089),(535,37781108803955435071840278),(540,1139547061408506029),(544,7084401006901038776476),(545,139104395698349),(546,12654984380961251581974),(547,1117015863091470423),(561,309519768837001462063827255318),(567,106108710928407),(569,27808651527870649867649046),(570,26297162157928485549760526),(578,14794739153262386675778),(587,179225227747334),(590,1090003613323821170),(593,76170591763467142023053466),(595,60149335686491133622616095),(604,8892109854235006476430),(608,136355549880457),(609,8892357563211104788655),(611,181425459003467),(612,181424519471114),(613,14698602701),(615,3579439765654531617179110517549393493321203744),(626,7707625169460437396075983185444930),(627,124259512303790),(632,1008911880251637793),(633,284753715345052498620337020950),(634,136905372475545),(635,1008911880251703329),(643,15100780689),(646,1026944423521656977),(650,188022327369750),(654,16712081613),(655,282280555275775397087943393298),(656,12470512453668838203410),(658,133605092925590),(659,1026938926231896211),(667,8929210537655118545042),(668,80274080784414),(671,139104529866933),(673,139104932995245),(675,517249969341432039186687935647780430217282),(676,16980517033),(681,846816881224440323224990384150),(695,8855446079355061403737),(697,792357796324581029851909455904),(708,9298167939323516395550),(710,72846488039983529633185824),(714,16617317561422626187907447355697545233),(716,1425521),(722,810742502202261534),(724,16926990841650492131713038),(738,1031447472856350753),(740,131956428505135),(742,168796671290074395025922142542957067337753),(744,11806208971389213605905),(748,1026942225773822109),(750,1135039062661112010),(752,1794249),(753,12618009843414642122777),(755,125359426699421),(759,41875225666782005104206695762565955729),(762,8338712034522963239050),(764,16711958729),(765,4612095886679368613917),(766,1794263),(773,123709823328401),(775,3186787),(777,1666464917665529957),(778,108863329386635),(779,33853944681719847509622818),(780,12618117935304398225478),(787,517286689366230118061172669833153459150879),(795,1621357445551554600),(801,1008905284121591904),(802,16712081577),(803,132504641470633),(804,1117024664621220008),(806,16174669993),(808,12987052816778924843040),(811,124258572689581),(816,1639371844329504812),(818,1085492869690138804),(822,4464634531228745654297),(825,1135039063399170220),(827,26307592238),(829,1163403),(832,1139531116678127770),(840,14429708433),(847,26296202859679909463449626),(848,4929185147571738717735974387990662),(849,14697521179),(850,12765583798204147130397),(851,8117409665079062012051),(857,16175087821),(858,124258371403944),(860,626466576804288482805405565068),(861,13724918087124272185396),(862,13724936101522781667380),(863,3342435),(866,1121529913046286504),(874,1135043461982863572),(875,8265123232005697019962),(876,1135030266030686301),(877,1135044011537342675),(878,1135043461982617780),(885,8043618172539943247899),(887,7453389913426467389497),(894,215421213946507966182341214239),(897,136905372278929),(898,1026919683100868776),(900,136905372328081),(905,14351864145614343323654),(906,13651153631026661179442),(907,14499438098204019736582),(908,864778000343892001),(909,14315123789751604543522),(910,2312442300355490579888528234397714),(911,14942159955973048975366),(912,41210936098294595000270728518506381343),(913,15089887040847405711394),(914,3449143),(915,128102769434758),(916,3514655),(917,3547451),(918,37782916774058281973399612),(919,14499591230488700059682),(920,3318025),(921,837768498281513018),(924,3350805),(926,3449113),(927,3514649),(928,3547417),(929,136905372475567),(930,1135044011469906035),(931,3416349),(932,104576695600647841765384221),(933,309517654212945806846964482062),(936,9150593972441799458873),(937,3547423),(938,14647165183078376472610),(939,3579078226246335963158),(940,136902486646953),(941,26576027694),(942,3187043),(943,120960977199243),(944,1116992773347090489),(947,1558366973212639306),(948,19647221500728248306376718),(950,10551929459065653248025),(951,215),(952,3383607),(953,132506319282349),(954,105563720744993),(955,3186995),(956,1026919682631098536),(957,139104932503705),(958,309521584070549424160954171448),(960,284754017687192385712879280150),(962,3547447),(963,16980222122),(964,1761490),(965,3416379),(967,29319808829440772280672285),(969,13872496542762679066649),(970,9150404784419448447030),(971,80273610948675),(976,3547457),(977,3219811),(978,1062974871553343688),(979,76473745632148873740386504),(980,15638225098),(981,3252579),(982,14942313105852063088706),(983,15052993570294320398402),(984,139104395567249),(986,132505849667754),(988,3187019),(989,711649014735487006),(990,1670883296013762582),(992,215509111463942),(993,3187027),(994,1139541010738053167),(995,3383639),(997,284755528881373903497283764246),(998,3514711),(1000,1089951383434608754),(1001,12618469225971206258775),(1002,284753715345052483775252078606),(1004,16712081644),(1006,225331384312115152915699851293),(1007,1080944184179867760),(1011,3514721),(1012,702641815480746012),(1014,1116972981198831736),(1015,3579060201952221806617),(1016,5829855740962542395422),(1019,1090001416650145997),(1022,123705595469969),(1024,1089970077414260850),(1025,116009685147786),(1026,9150404794861318774800),(1027,11585118278274758623261),(1028,792356585258722879859044245536),(1029,3416435),(1030,3449203),(1033,990463861641951598581708914770),(1035,139104059367485),(1036,132507057856724),(1038,16711491737),(1039,36574286124867380446691360),(1040,11806208973589243494429),(1043,10588976081698453446681),(1044,9003105606939157643476),(1046,12618009843415447429145),(1047,1950094376806252576),(1049,596758430023459518457370312736),(1051,37783211921946417352228890),(1054,1135044011537268957),(1055,16980517040),(1056,1008906379672862737),(1061,139104664559841),(1064,810742502202146832),(1069,8265006121922442043416),(1077,8412584594056007590023),(1086,27808651527870649867649038),(1087,702645114417717281),(1101,9298140884736309698590),(1102,1117015867252736089),(1116,57128644878783260614418486),(1117,9298276039463032791218),(1119,819735405792378934),(1121,9298276039463032750258),(1123,864771402066083904),(1124,11585118263981107462170),(1125,1540340479806816278),(1126,963869287847886934),(1128,981864992377716826),(1129,1008886590141939808),(1131,5866753748655930482823),(1133,42041297796418856933272514776873041942),(1135,11584848044704326213661),(1137,1135006073687965820),(1139,819734304602726454),(1142,36574286124867380379582496),(1143,309514329630174497402702397472),(1144,7084369466306188484638),(1145,6715331001493094449206),(1146,4612122915974116999197),(1147,63475320946320323218677814),(1149,1761355),(1150,9298239962829606625341),(1154,11843354684208932642848),(1165,8265105217604838694970),(1175,708174850379242318166716063770),(1191,931005870987166365753912754266),(1192,15168364679),(1193,8855148803294063091727),(1197,124259243835566),(1198,16174858409),(1226,3383583),(1227,9187564041573959565480),(1228,75264524466442641041883280),(1229,8264843959346414444571),(1230,11437373169657520209951),(1231,9150666047626010296409),(1232,10551947470165694996502),(1233,6420237140058287759494),(1234,13557424273),(1235,1292568830941724704),(1236,3449209),(1237,3088705),(1238,284754017687187866718277197846),(1239,7505105637502890508614596360028190),(1240,1761478),(1241,8264979067335235330075),(1242,16309354694),(1243,1544752266454679566),(1244,2892063),(1245,68311614263863674535338006),(1246,8265006138415116664865),(1247,3383611),(1248,139104933011640),(1249,8855419025868774957083),(1250,777520038599202472565867233302),(1251,14765744338),(1252,1654855),(1253,1761482),(1254,837771247731761298),(1255,36574286084320138514333728),(1256,1269899),(1257,14765744267),(1258,1679502),(1259,1117015862554853489),(1260,14020646961052125724729),(1261,8855419025868775497821),(1262,86441553801713007995387935),(1263,8855301932278463569979),(1264,1540309143792574486),(1265,37783212025555599678210098),(1266,13288857745),(1267,139104395731089),(1268,10551947470165694996494),(1269,86441775180659589822799886),(1270,86742825904327641916506138),(1271,1094477525801844870),(1272,37782289463144991374442527),(1273,11437526296992653131814),(1274,11806479192865622130736),(1275,1080959577744744497),(1276,10551974489564368805902),(1277,1950089428668399638),(1278,139104596893867),(1279,2629947),(1280,206716307021912),(1281,1441214007528095776),(1282,725165861937872960),(1283,8154325639884241059904),(1284,16980517096),(1285,123709823656089),(1286,127558516924591),(1287,1139547611231568050),(1288,19647258394216945615552526),(1289,37783211944481459865616416),(1290,12952387614),(1291,8929233021562488823895),(1292,8264852999535111446559),(1293,13688047119174080364604),(1294,9150422813657874776121),(1295,10588683330128273858582),(1296,132506990690473),(1297,74960116147105199498666038),(1298,3383643),(1299,29319845736440270149648410),(1300,2842939),(1301,2580767),(1302,37783211917454912755327005),(1303,1134987379708313724),(1304,1139536065151606984),(1305,8043744286519219970071),(1306,2629943),(1307,1445686270402805782),(1308,26297162157928486757777430),(1309,16926990787607296603275286),(1310,16980418780),(1311,3449175),(1312,1044959370579157166),(1313,26599578080260235488083990),(1314,309521584070549423609117614102),(1315,240186664156269352916145717279),(1316,1292563332980850710),(1317,56221766037669437796352171),(1318,1139536064883155144),(1319,9150593984536427307062),(1320,3416445),(1321,14315123807345938333762),(1322,16980418748),(1323,1621353595046060072),(1324,16309108906),(1325,864778549428609088),(1326,13557424263),(1327,86446239720617418101612558),(1328,18136064257745605194104854),(1329,1139547611231699122),(1330,8043618172539877081231),(1331,16309387434),(1332,74959267578856266007511130),(1333,3416411),(1334,2842967),(1335,1135044010932404336),(1336,1761422),(1337,9150593972440189042721),(1338,139104395829424),(1339,1134992872366907451),(1340,9150449851754554531870),(1341,37782916774043986778521632),(1342,19647110820264355939139598),(1343,9150666030035837517881),(1344,3689727158897085054986),(1345,96718677800160054364004384),(1346,16174620839),(1347,12765709902292852555850),(1348,76472675437228434505547921),(1349,720662261773983880),(1350,139102986518701),(1351,1237127),(1352,16174096433),(1353,287236849089221411937397956634),(1354,3383667),(1355,3039553),(1356,37781330205429360616488985),(1357,14429569159),(1358,7084382987553988771984),(1359,37783211994006760236449824),(1360,37783211921949166198521888),(1361,1135009371148263485),(1362,3039543),(1363,6973648470568407777420),(1364,67706930240854047609593887),(1365,1139544311152943261),(1366,37783396497499936803749944),(1367,72844274448711835198390328),(1368,864777999537676319),(1369,16617236399593237087901235419493253126),(1370,450406147259170826),(1371,16309108909),(1372,13872496542212319518776),(1373,37783396492986988307562525),(1374,9298275992726473170974),(1375,3088755),(1376,1116976274834137143),(1377,284753715308100463677694885914),(1378,1654985),(1379,15167873163),(1380,14698463374),(1381,1794190),(1382,15167774859),(1383,1103507265045233832),(1384,139104396001450),(1385,1666466560019808306),(1386,8458391268877788209022059355234330),(1387,139104597450972),(1388,1080987066475610142),(1389,73753367191880368671907904),(1390,8043618185727237677083),(1391,13651108582383788974135),(1392,74054565611136138632970388),(1393,139104060407989),(1394,11585073225236054728730),(1395,133052584837233),(1396,1646734),(1397,16175169737),(1398,1008911881929359393),(1399,139104597278893),(1400,76472675473257231524511897),(1401,16174620817),(1402,14698561690),(1403,124255954870343),(1404,2804242887868810346502),(1405,1085470326144606353),(1406,14430052502),(1407,55617340012339222881157258),(1408,86441553801710807428620317),(1409,14430060686),(1410,1026944424931451080),(1411,7084252354570109820987),(1412,13557424287),(1413,4908897787114623865130649662210080),(1414,15168102535),(1415,1080987068086222902),(1416,13872496542762007986201),(1417,133605831188693),(1418,1558357077607989274),(1419,26297162157915291007500302),(1420,1031429878388105249),(1421,14698274961),(1422,891800697821118603),(1423,133605831123122),(1424,1094498968963555482),(1425,1794246),(1426,16712106153),(1427,6715263390866586460175),(1428,1292586425544015904),(1429,542278793642921171429886263318),(1430,10551929440923711389721),(1431,1292583126337929242),(1432,113643491624268673533354039),(1433,16376553682),(1434,1292566082363932698),(1435,16926990841650492131688462),(1436,8154420235271450837128),(1437,11806479192865420607517),(1438,132506990420137),(1439,16712081584),(1440,27808651491856696322809878),(1441,10551803340134145040406),(1442,15571108055),(1443,711654513233231905),(1444,14430126230),(1445,12765709902292852490266),(1446,35063091961364546388115530),(1447,123617277192009961460531234),(1448,139103389311181),(1449,15570755719),(1450,10551929453568162258970),(1451,139103321694361),(1452,1544765462205054998),(1453,16926990841650492131721238),(1454,26599578134303431016497166),(1455,26599578080272879938953242),(1456,8707773033831969702026),(1457,132506319249577),(1458,5903674262249203130504),(1459,14020088512500852293692),(1460,123615100291544634567647238),(1461,27808651550416138681237526),(1462,16174891181),(1463,1139547611231117459),(1464,11806479223652350337056),(1465,14698029195),(1466,15101075609),(1467,284752505349182113926925770781),(1468,15100747921),(1469,7084252339176946802713),(1470,132506319397033),(1471,15100797081),(1472,14429536390),(1473,114859759342597481028821024),(1474,117269494144196338226946082),(1475,777474102996887604790609461278),(1476,1654919),(1477,7121294485151041167390),(1478,74960116241692341310070841),(1479,3514715),(1480,1089991520709730443),(1481,1139544312227045589),(1482,2515308503280075497729613917339700),(1483,14429675667),(1484,1008911879848984609),(1485,7859141725703172726934),(1486,16711958697),(1487,1117024664151195814),(1488,123616834470152191827386402),(1489,1080962878159519856),(1490,136904365760681),(1491,1121529913046130869),(1492,10551929453568162258958),(1493,133605092679827),(1494,6490985149463174725240367836741664),(1495,8412701696994047139994),(1496,445875056015392774),(1497,123709823361169),(1498,4464621020978478514208),(1499,72846488039968136470396960),(1500,111829881506892948957519927),(1501,6641625099887354978334),(1502,132504775688363),(1503,66497856761726133561622673),(1504,71333560125763489681875089),(1505,1292568831210225696),(1506,299616249518986732073845473305),(1507,16174678189),(1508,284744042757759830836367278102),(1509,1139544860908806301),(1510,16980582641),(1511,1135040712867938506),(1512,1135039062661095628),(1513,1008902534402867233),(1514,1666466567536140370),(1515,13318999627365622546498),(1516,1499249),(1517,33853944717761840547381292),(1518,9187500967539676381337),(1519,1851531),(1520,7626953570371634206016490371997718),(1521,15237528569424879747159),(1522,1139536065218642120),(1523,1121529913046376658),(1524,10552235715936553009183),(1525,9335169527061702738093),(1526,12765709898993713274909),(1527,139104395952309),(1528,9335169527061367455956),(1529,3039579),(1530,29319845722916825340444701),(1531,113652309244507547402698824),(1532,12802558334100885135386),(1533,1139536064882999453),(1534,864778000343506977),(1535,136905507086510),(1536,37783396492986988307603485),(1537,1666456664415027250),(1538,29319808829428677921341469),(1539,1558357077675171922),(1540,851282596369686674),(1541,1139543212715376813),(1542,8043645193034236928064),(1543,53199119357155448965939336),(1544,11806353092076122865689),(1545,36574286205931623916429337),(1546,133055538454729),(1547,132506319397062),(1548,136905372393625),(1549,1026919682966642856),(1550,136904366022857),(1551,132506990485703),(1552,1062973769357050028),(1553,132506721984657),(1554,9298276039463167230162),(1555,16309387466),(1556,819754099772031030),(1557,1414224295198343194),(1558,127557778874534),(1559,1139544311555596466),(1560,1855549574715605080),(1561,13758750865),(1562,132506319544525),(1563,7121289988699447361689),(1564,8782716688776668839248514517295126),(1565,309521584070576447957808676896),(1566,13651153631026661310546),(1567,1622031),(1568,1094495119531794579),(1569,11806208971939439173661),(1570,1819479540909793286),(1571,29319808829438023770046493),(1572,15168250022),(1573,1139534415615557660),(1574,6862891410292029530143),(1575,1139544311555645621),(1576,111063963394187),(1577,8929215044004330766538),(1578,123709823656093),(1579,96718677800186443045756969),(1580,990891984317841462),(1581,1414224295265525810),(1582,5050921699085469258634026959601832),(1583,1139535513248047272),(1584,139104395796653),(1585,100067302621214),(1586,120960977551507),(1587,139104933011625),(1588,9298280542513911333085),(1589,1135039062660710570),(1590,1139543211641249949),(1591,136904768495769),(1592,11806479192865622130720),(1593,1139544860908757149),(1594,11806479192865622065184),(1595,136905372745902),(1596,8043645190834743615543),(1597,139102986395821),(1598,1679375),(1599,60149335690997480485543961),(1600,6789199049178161004692),(1601,139102986281117),(1602,136905372393641),(1603,16711606441),(1604,3121495),(1605,1843293),(1606,711654512695975969),(1607,309521584070535900715809177632),(1608,1017922379651997830),(1609,27506309415048039130251290),(1610,7084369466307731963937),(1611,139104395583657),(1612,1116991675178483832),(1613,7121294492848293650486),(1614,75264524164654729448087584),(1615,73450656238788712510881960),(1616,139103389049005),(1617,846818694760842776950768074774),(1618,10551974491763392094230),(1619,1008893188419747873),(1620,2398328957001978265617),(1621,136905506873545),(1622,1679558),(1623,1761485),(1624,614471),(1625,626464157735231702525732356240),(1626,8855148809891133005857),(1627,132506990387373),(1628,544755278406032920444406988938),(1629,86742604520875811462660118),(1630,14430052491),(1631,1017924578943811722),(1632,9150296712869919252510),(1633,10551947455322220896270),(1634,8855301930079440609313),(1635,1794183),(1636,9335079442422825541786),(1637,37782510941170765541007391),(1638,139104395591853),(1639,16308723859),(1640,711652310518341665),(1641,616564261504849560192244039702),(1642,118210788909194),(1643,19647258443765338347929626),(1644,2398324453952576544793),(1645,98416425255046),(1646,8966135548799832473746),(1647,1017922379652120710),(1648,5903674262249538699403),(1649,11806208973588706598929),(1650,6789122481387425939603),(1651,1302663),(1652,9298140883638609731611),(1653,1017931725500956806),(1654,68006689561794613394997280),(1655,544759813427198308464242081834),(1656,111829918476942290041921591),(1657,11437499272096421175334),(1658,1876183),(1659,8264843959344669401113),(1660,128107534688406),(1661,981883686357368922),(1662,15167774855),(1663,8338824639908823556234),(1664,4543710409148386094868209466605594),(1665,711654513232846881),(1666,12214976598),(1667,1139547611231699126),(1668,15168282794),(1669,12617969311018801094687),(1670,7563957791726800871560),(1671,9150296712871999447073),(1672,8855274911783164182555),(1673,12987070831177165439005),(1674,16617236399591422518548664261655207942),(1675,9335137974372024025232),(1676,1121530463943147702),(1677,309521584070549423607439925273),(1678,26296202859679909463449614),(1679,139104395731113),(1680,864790096045736000),(1681,16309076134),(1682,16309354662),(1683,995415378779332754),(1684,139103388950701),(1685,1080987068354658362),(1686,2129900615736198756450881027457048),(1687,139104395591849),(1688,1089950282312196193),(1689,13288915043),(1690,284752505349182113926925770778),(1691,8892199937224012447774),(1692,132506319184045),(1693,1843233),(1694,124806650757288),(1695,133605831221461),(1696,8892141388778314014750),(1697,8855301933380123099169),(1698,136905372827824),(1699,34760233285634986286137366),(1700,132506721837225),(1701,9150566947541339070491),(1702,9298275991627162722397),(1703,1026919682631073959),(1704,131951998918686),(1705,136904365695145),(1706,1139541008456212510),(1707,124258102984878),(1708,5829855727767865974814),(1709,9298249016208954138736),(1710,896308694488260742),(1711,9150548930945954291766),(1712,299616249518986732075724759071),(1713,1008893188151312417),(1714,131953609588783),(1715,916113412467674390415538610231),(1716,7121262966551994310710),(1717,123709756276893),(1718,6789217058629136621704),(1719,103367622207080622914215958),(1720,1974501),(1721,16174678185),(1722,16174817449),(1723,1400667868462891030),(1724,11437499272096421175318),(1725,1121521114201645228),(1726,15100797085),(1727,1017933924792647818),(1728,136905372475561),(1729,5903674260600472608903),(1730,1017926228211253386),(1731,12765556771658043711519),(1732,3039519),(1733,963853886832238615),(1734,86445058993852977741291542),(1735,7896044219949998620695),(1737,8265123235304366096417),(1738,8043649714780571410522),(1739,16980385949),(1740,11437373169657520111647),(1742,11806208974138932191257),(1743,94911671369464737698267180),(1744,41875103893079899000691297442077204512),(1746,11585046203638290464813),(1747,16712081592),(1748,2040037),(1750,9335137993064527020204),(1752,284753715345052498618726211606),(1753,9298140900131283918875),(1754,10551749296938616569873),(1758,708167595791243854139286085654),(1759,1324083581899038743),(1760,123617129618052973334986786),(1762,12766061180315008196639),(1763,56825306493165181198278795),(1764,1794063),(1765,837769598262911122),(1767,1187975),(1768,14698602635),(1769,5111781306086415294320222111416352),(1770,14765744275),(1771,1761430),(1773,623996740063539188497021026335),(1774,102460152853917130836795426),(1775,86446239720617418101612566),(1776,7121222423158084190348),(1777,1017924576259162246),(1778,8855401009271242760281),(1779,1693488165703065656),(1780,56826044448500371395133588),(1781,136905506545833),(1782,14362001441),(1783,7896044216647773003834),(1784,12765664862997775466522),(1785,16174915754),(1786,8966135553199758000274),(1787,74961665921321318558793817),(1788,1418650926796947470),(1790,15100780697),(1791,16174882992),(1792,8855148809893817745441),(1793,139104932823221),(1794,188030850195478),(1795,73148129640476875603099762),(1796,9298167937122211668057),(1798,14429659271),(1799,14698463247),(1800,14697603155),(1801,9150666047630171045977),(1802,9150593984536695742522),(1803,981871590654828571),(1804,9335137963375833579550),(1805,1135039057291722886),(1806,6494033124652764766344),(1807,864778000075071521),(1809,1187979),(1810,5132014178744612506526785484234889),(1811,68915413320603656676008073),(1812,56825306493165181198278796),(1813,5239285192883954139162),(1814,1139531116342124698),(1815,58034269170230913495998497),(1817,6493974572909001244807),(1818,76473708765689471380701358),(1819,9150679567770338803846),(1821,1499182),(1822,2535600816706162261670369016897568),(1824,132506990493897),(1825,132506990633161),(1826,2535600816706162261670368614023197),(1827,1302574),(1829,1008889889078911009),(1830,58035080944080237218766879),(1831,47153494035810483368894497),(1832,14698004615),(1833,8892393604103221469322),(1834,1094498968694874259),(1836,1302667),(1837,1117024659654721674),(1839,124258102984863),(1840,15906660550),(1841,123709823377561),(1842,12765561280206010277919),(1843,27808651527885493341773846),(1845,864778000343957537),(1846,8855274888140710928435),(1847,284753715308032908034016804895),(1848,68311614263863674467983382),(1849,55312968343251016309014559),(1850,2398346975798534291481),(1851,136905507086517),(1852,8892312527214696603738),(1853,1581102),(1854,75264524651112766155096154),(1855,1026944424930943049),(1856,15200680130468276559932),(1857,15369420974),(1858,1008911880251736097),(1859,8966135551550222188726),(1860,8043645193034236903457),(1861,19647221536757595215470614),(1863,96723215973969593341706272),(1864,15100797073),(1865,102816551452718),(1866,8855446047466539458593),(1868,8264961087019841667105),(1869,1292580927314640918),(1870,125359426855112),(1871,11621863147636018077725),(1872,12987070831177367224352),(1874,66496823744058005491163275),(1875,309512515282083774287235506190),(1877,6789108968389319221393),(1878,133053457252406),(1879,10551803340134145040398),(1880,120410952876179),(1882,108863530737809),(1883,7084369463005371957271),(1884,133057014022191),(1886,131953140301878),(1887,131952066560054),(1888,11437499272096353927190),(1889,1531950),(1890,139103321710749),(1892,27506087995559712257204238),(1893,12765664863547799822362)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32155c2ab0ad9 0x3a1a6c8c433086e 0xd526cdc56d0c46 0x366e2b68d9b0c46) (w 0x37d26d1cb8f0b35 0x2fbc1ba4dab8692 0x192c3174daf8b66 0x114c0524db789f6)) (q (w 0x344e2bf8d129b73 0x120c25780d712b1 0xa0c26a89cb0f86 0xc1c18483710e36) (w 0x11ac60886e70dd2 0x1f943d087c71352 0x25f446c87eb0fc2 0xf042cb820b11f2))) (q (q (w 0x2b9c2c880bd1276 0x13546638e0681af 0x35c2ff85b30507 0x2f449d820b16e6) (w 0xf8a06bc8750b22 0x2f422886450c72 0x35c5738989131e 0x114405240d7814a)) (q (w 0x1f445940a59222 0x19d441f898880fb 0x2fbc400430991f2 0x26441848335065e) (w 0x19d44c485b30b72 0x285c1c2430991f2 0x27e403e43718bee 0x1e843a9846b05d2)))) (q (q (q (w 0xc241b885ff0fd6 0x21d410588f9075e 0x35c4b380bd1276 0xc2669880d7814a) (w 0x24ec1d383c10939 0xb5c4cc4483817a 0x2f5c52b449d967e 0x263c37386e90a96)) (q (w 0x26a43f385ff093a 0x120c1f3879d0f3e 0x2524282850906e2 0x24ec43a820b12fa) (w 0x262406b8855017a 0x1af2241c8f90612 0x1ce440a80fb11ea 0x33437387af0f5a))) (q (q (w 0x53c0a8898f0a9a 0x14241b8849d0bfe 0x91c4be89490a0a 0x1e7439e89a90076) (w 0x21541f3879f0fce 0x262424183bd0416 0x23e443a80d70612 0x127201dc0bd1276)) (q (w 0x161c1c240cd817a 0x39fc52b40d790ea 0x2d3c20f87fb1126 0x25f446c85b30dfe) (w 0x2f449d88f912fe 0x91e24d8db682a3 0x1e6c52881510c01 0x2edc33189910cba))))) (q (q (q (q (w 0x1e744d486e904ee 0x24ec43a820707ce 0x263c06b88f9017a 0x1a3c19c803b12e6) (w 0x1ba45db86350cce 0x26a4066898f01ae 0x81c47c83e70f3a 0x2f449d887510aa)) (q (w 0x35e1d780a4819b 0x2f449d8875019a 0x24ba066c8f91d72 0x24ec4b3816d0ede) (w 0x5464598995017a 0x2c1405d84bd0d1d 0x3a440a88acb1646 0x25cc112889312fe))) (q (q (w 0x54630080cd0076 0x9c23587990c12 0xec4b980bd1276 0x2cec0a887988613) (w 0x24ec01382251126 0xc1441f8991017a 0x33401d89730612 0x3ae401d89730c12)) (q (w 0x24ec43a80d711f2 0xc2c062403b817a 0xec05e893b11f2 0x48c6eb8958818b) (w 0x24441d88ca9021e 0x23c3b4892708a2 0x24ec30482171166 0x4fc062898f017a)))) (q (q (q (w 0x2de442a8dfd1126 0xec47c86751312 0x6ec0b340c592fe 0x256409180a4819b) (w 0x1482052c10f1bae 0x15943288ea10a82 0x4ac6eb40d78afe 0x2dc46ee80d682a3)) (q (w 0x265451f87990fc2 0x74c4c789910e9e 0xba40528b3f107e 0x25cc4be88d9060a) (w 0x32c05e893b004e 0x373c3e8815112b2 0x2b9c4c488f91c46 0x259a052c03b018a))) (q (q (w 0x194475085b30506 0x3144b9857f004e 0xec4756892681af 0x1fac3d0846b18ea) (w 0x2f449d802701ae 0x373c3e8815112b2 0x1bca06bc03b1c46 0x18e440086ed06fe)) (q (w 0x582141c70305ae 0xe9c07f8163017e 0x198c1978bb71002 0x35c4c8883f0a92) (w 0x15fc05e893b004e 0x5444ac8973131e 0x3147118dcf0fa2 0xbbc52340bf8076)))))) (q (q (q (q (q (w 0x4a448883b114fa 0xa0c4c780bf021e 0x1f440a88959014a 0x25cc47c8e231b9e) (w 0x31405e893b004e 0xee57389890076 0x198c1238baf0945 0x19644e886230c52)) (q (w 0x268c05687b50cb6 0x2b2c26a8cc71646 0x25cc4bf850b1312 0xec42a81cb018a) (w 0x1d4c2288418814b 0x16e447787eb1616 0xc2c0e589731d42 0x21540528967011e))) (q (q (w 0x24ec06280270076 0x2faa013c8f9017a 0x9a052cd170886 0x263c4b989590afe) (w 0x262424e80a51322 0x2f4062803b0cea 0x36e403e876f11f2 0x14403b82a6804f)) (q (w 0x6b41fa859f057e 0xee3a3878b14d6 0x2782028c3b1148d 0xaf203bc74f147e) (w 0x115c474407d8a2e 0x21ca05ec6750896 0x276463840bf8cea 0x371427e40c5881e)))) (q (q (q (w 0x1a1c325862c81af 0x188c342865481ff 0x115406382b701fe 0x1164579802b04ea) (w 0x373c04f84fd0972 0x21cc015c9e51c46 0x54622d88610cea 0x9a123c3e3088d)) (q (w 0x16dc52942839a46 0x12644f242a78b6a 0x341c01342bf8926 0x117c0a8885a8613) (w 0x21bc0f28e4b19a2 0xd041718cf282a3 0x215c0fb897485c7 0x45c487430b916a))) (q (q (w 0x1884567433990e6 0xe16356802686e3 0x22521dec44f113d 0x1124610441997da) (w 0x12662d98ad48907 0x5fc5dc8d8903a9 0x283c013449d8246 0x14863b78d8a8a13)) (q (w 0x265a2a0c5170fb9 0x59a2a5c2d71cee 0x153626086490536 0x1ab608b81511d6d) (w 0x2eea0a8c15110cd 0xc8e18f83231c9a 0x228c45b89f51141 0x9ce13989388d7b))))) (q (q (q (q (w 0x2cca39cc17f1191 0xaea39ecc250d96 0xaee13f83410752 0x22d23e1ca67004d) (w 0xd2401347d18fe2 0xd361a680268693 0x9a1a7c34f004d 0x1b2401346cb8d96)) (q (w 0x1aa635480268d93 0x9a355c6ab004d 0x1a4c36a46118c22 0x1fc64f780268dab) (w 0x9a1adc69306b5 0x1b1c01346c18d82 0x14a629480268d8f 0x14ea296c52d004d))) (q (q (w 0x14cc013453b8d26 0x14c629880268a67 0x9a1acc69306b1 0xd4c01346c38d86) (w 0x2006590802686a7 0x9a42acb93004d 0x1a4c5f8485b984a 0x21d64da802690c3)) (q (w 0x9a449cb13004d 0x1a4c63448b3963e 0x236665580269193 0x9a474cbff004d) (w 0x1a4c60a48f5984e 0x24463498c5291f3 0x9a414c829004d 0x310401349279756)))) (q (q (q (w 0x24ee68c8026925f 0x20f24a4cbcf004d 0x1a4c147483d8d26 0x256669f8026851f) (w 0x9a45dc8bb004d 0x230c013496794c6 0x25ce3498bea9187 0x9a4bec6931ab5)) (q (w 0x3374013497f985e 0x263e62780269313 0x9a03ac075004d 0x14fc01349919382) (w 0x26665d380268a7f 0x9a4d1cdf5004d 0xdcc01343ab8756 0x26d652c802686e7))) (q (q (w 0x9a4e0cdeb004d 0x1a4c21c49d9956e 0x278659980268873 0x9a4f7ce55004d) (w 0x1a4c71a42f785ee 0x1fde34987f6941f 0x2e4250bce37004d 0x3a1c0134a578d26)) (q (w 0x1b6e34986da94b3 0x9a531cc9f004d 0xf5c0134a6798ba 0x2ade692802687af) (w 0x14da567cbe7004d 0xe7c01345378d26 0x2b565b78026873f 0x9a555caab004d))))))) (q (q (q (q (q (q (w 0xd540134ae798ce 0x1b16362802686ab 0x9a585cdab004d 0xbc0134b13999e) (w 0x29634980a4805f 0x9a309c6930c25 0xc401346938d42 0x149629280268063)) (q (w 0x9a350cd9b004d 0x1cf4013454b8a96 0x1cf64028846804f 0x822402c9df1249) (w 0x3a7c40342098416 0x1e643b88d7893bf 0x1c343378060963f 0x25a2030c25d0e1e))) (q (q (w 0x2252337c95f0afe 0x752590c9750d4a 0x47c1e54a499492 0x145c413411f8876) (w 0x113c4804827965a 0x16c4804b33913e 0x2dc60f683bc96df 0x123426885db1221)) (q (w 0x2e465bc884296e7 0x86e10d82170591 0x8a25c9c05b08ed 0x326c02181670372) (w 0x113c44f81ed1102 0x2e9e0f283df08ee 0x2eae0f9820b1665 0x22040fe81e71665)))) (q (q (q (w 0x218c5d589090bd2 0x7f65c8890883cf 0x7f2100c2050402 0x24041de81ed03d2) (w 0x8060f381fd8402 0x24240fb820d1665 0x2cce10088810bd2 0x62406c80fd117d)) (q (w 0x6245b280f28313 0x6264868bfb008a 0x360c09681b501b1 0x3664868bfb0312) (w 0x78c061807901e5 0x6d603f82288313 0x2e4c1ea83cb1ad2 0x36474c89010876))) (q (q (w 0x17a45998843008a 0x79c100888117f6 0x6d206cc1e5121a 0x47c1e58d6902b2) (w 0x240421d8b9307aa 0x2de406c81e51d32 0x6c407988d6823f 0x30c0c4807911e6)) (q (w 0x2bc461441b5813e 0xfc02188f31512 0x3640f2811f036a 0x47c0fe8880823f) (w 0x82c0818908823f 0x218c06c844f1202 0x7cc62c4103823e 0x47c4318103113e))))) (q (q (q (q (w 0x3162081c0d903ca 0x3640f2889f03ee 0x47e22781031086 0x47c480820d18b1) (w 0x40c42180d903ca 0x40e5b8890881b3 0x220208fc6751c8d 0x40e0f286090206)) (q (w 0x5820dacd690191 0x34ec48441e78ab2 0x22040818901040a 0x33606686028207) (w 0x5740798e9916dd 0x3a6448041fd83ca 0x41c0d88d690312 0x31c03c80cd03fa))) (q (q (w 0x62608181e50186 0x22fc4808d831d31 0x6e40d880fd08ee 0x6e6081807903ca) (w 0x25e04b809b117d 0x19c072802d117d 0x7f60f281668137 0x2404100c7fd1d31)) (q (w 0x6e2301c1031ad2 0x40c0f280c9019a 0x41c30140cd83fa 0x3f404b80cd0206) (w 0x336081818903fa 0x3f40d88d83117d 0x1e40f280f302be 0xf2c48082010206)))) (q (q (q (w 0x626066810300fe 0x326c060809b037d 0x7941ea83db1ad2 0x3a6204dc1550206) (w 0x79407980c18c12 0x3340c4809b1202 0x6240f280c30132 0x7940c480c28137)) (q (w 0x30c04b80c08187 0x79404d815f01fa 0x6d448040978206 0x62404d837d012e) (w 0x1a4041409783ca 0x42407e8493117e 0x40c0f2890d037e 0x1a3408f890e80d3))) (q (q (w 0xb6c64d89011d32 0x3a62034c10300d2 0x10cc041c901013e 0x1a461481071c52) (w 0x155c36e40698206 0x1f1c51281cd0d56 0x13452786e71036 0xf542d9857111ee)) (q (w 0x11dc0e48907074e 0x3b40c780eb1936 0x22fc48080fd01ca 0x23cc033889f1d32) (w 0x24540f2891300d2 0xfc022810301b2 0x25c05980b90086 0x19c5d3808280cf)))))) (q (q (q (q (q (w 0x1ff404b80b91212 0x1ff408140678206 0xe0c5538c2880d3 0x522041cc090d56) (w 0x244c5118b671912 0x349c041828f0de2 0x1e42d985d9120e 0x3cc093804d0662)) (q (w 0x43c0ab81530262 0x240474c88f303c6 0x24342038c9b0766 0x40c06c891503ca) (w 0x25c021803f008a 0x20e034890900ce 0x78c0a98dc701e5 0xfc08181e511e6))) (q (q (w 0x26e0418067012e 0x3a6448081571725 0x20c0f280690136 0x37841e540b3812e) (w 0x3a64480806702c2 0x79405980690136 0x1fc1e5816080cf 0x240408181e500ce)) (q (w 0x2cc034809b1d32 0x5646b4847680cf 0x19c08181e5020e 0x20c04d8e991202) (w 0x2422033c09700d2 0x240464a820d16fe 0xef2034c0671086 0x210c5ba890903ee)))) (q (q (q (w 0x2422033c06900ce 0x19c4318d3b1756 0x3b0a034cbad00cf 0x1dbc13e80839952) (w 0x289406b4097913e 0x1a475387990112 0x84c44f809711fe 0x175448a89070c12)) (q (w 0x210c03385b30bd2 0x1a616489010a0e 0x25e0878dd704f9 0x1a6300838f00d1) (w 0x1a204dcc6311c9 0x18242f38221004a 0x19f437d40b3921a 0x1a66fe80688173))) (q (q (w 0x30648786751d25 0x18843468c1b15a1 0x390a061ca210d92 0x302c12d8a4d0ce2) (w 0x110c4b940cd8ce2 0x3ce21f897281af 0x1b1c12d8aeb0925 0x17b406b86710e16)) (q (w 0xf72081c6710e1e 0x40c10141538ce2 0x79430487b102a6 0x1c42081c671196e) (w 0x81448f41539896 0x2fea0aac9171106 0x19c412d8c6d02e2 0x5c660f8c1682af))))) (q (q (q (q (w 0x1f0a079c15701e5 0x94c12c883f1836 0x3ce33880f304b6 0x247c48d878f1141) (w 0xe240268883123a 0x62631a86e882af 0x35a0d8c99b12bd 0x1ea406140d78a86)) (q (w 0x17c406b868709da 0x1c3c066870b0aae 0x3cc3388ccd05a6 0x96c6308a308187) (w 0x30e3388c0b0186 0x3361c98dbf0721 0x3ce2e2830f17f5 0x320dac32f1c39))) (q (q (w 0x6e60b083d507b6 0x3f40df80e514aa 0x40c4f38d63010a 0x17b407983cd0876) (w 0x223a079c00903ca 0x7364b788af03da 0xcdc24980450451 0x8066b086aa83fb)) (q (w 0x3a444484491106 0x240028cdb0256 0x6e2109c3cd112a 0x175c44582130202) (w 0x16cc04381fd0aae 0xcdc53a42138012 0x112410081568453 0x6e466d812b1bda)))) (q (q (q (w 0x155c2eb895f12ea 0x7f40f681010aa2 0x142d98a190426 0x329c1148087039a) (w 0xf34081800903ca 0x3cc742844b01b2 0x15fc3c086aa8403 0x4ac6f6844902ae)) (q (w 0x6e4454810f19b6 0x4042a885570bae 0x22ac43d8d0303fa 0x8a404382011c32) (w 0xf3406c8103039a 0x3cc7428ca70896 0x16cc0f280050012 0x21ac01f816681b3))) (q (q (w 0xf541ed800a81e7 0x59c21a8e268203 0x3cc3dd810108ee 0x11402f40f38ab2) (w 0x340c079849303fa 0xcdc0e680d91156 0x40c0f28ca70452 0x59a02fce85079a)) (q (w 0x10d4344800b053a 0x40423b8707021a 0x234c0f687e881e7 0x7f47198b38821b) (w 0x3cc043810d007e 0x8a4081805f1432 0x329c0e683cd066e 0x17e06c81e51d0a)))))))) (q (q (q (q (q (q (q (w 0x21e46981f7001d 0x21ac003833308ed 0x2140df8107010e 0x3640f281a513ce) (w 0x112421d85ed0bbe 0x1e1e6810300be 0x41c0b08cbd0289 0x3cc24983330016)) (q (w 0x79400380030202 0x17c2f685eb01b2 0x1e22583cd0206 0x1c005c9e71ac5) (w 0x1e404e8e2e800f 0x3640f28aa9018e 0x13c427b804500be 0x59c3e282328203))) (q (q (w 0xcd40008d21020e 0x6d40fc81010652 0x17c27884f7008a 0x4d4469410183ca) (w 0x4360dd807902be 0x6fc09a819114c9 0x190c21e810706fa 0x43455486b9066a)) (q (w 0x13dc02281b50bbe 0x124c278810103ca 0x17c2f585ed01b2 0x1a1414b410d800e) (w 0xdf46b68233028a 0x36419a864301ba 0x79402f8045036a 0x57c01688d281bb)))) (q (q (q (w 0x2aa406381bb00f2 0x1140f2810d01ba 0x124c278810109ee 0x17c2f585ed01b2) (w 0x14e40634007800e 0x35b46aa823281bb 0x3741948d410002 0x79427884f7008a)) (q (w 0x17b4003849301b2 0x6f206ec05f0bd6 0xf546b68041097e 0x124c19383371a6e) (w 0x11dc43587ba8083 0x2c081804101e6 0x1c06e83cd0876 0x17b42f580d903ca))) (q (q (w 0x10ec52a400780be 0x17c003896f1632 0x2e6a88a14800f 0x25c4020c44d0b31) (w 0x17a400384f700bf 0x8bc5a340d98396 0x3760e58e6b1432 0x2fc06e81f301b1)) (q (w 0x13dc2268001000e 0x2fe0e580dd0bd2 0x36642e844f02a1 0x3762f4844f000d) (w 0x3741b786751429 0x18fc31640dd817e 0x24dc6a384930c1a 0x31e4164814b04c2))))) (q (q (q (q (w 0xe246bc8397075e 0x82c65140f38682 0x18342fc41018aa6 0x25bc4af84931772) (w 0x202c0808581113a 0x3cc3c1877f0f9a 0x3ce6f683890d5a 0x3cc080c45900cd)) (q (w 0x177c2f680d9137a 0x37427b80bf0bd6 0x115427b40d98bd2 0x3662f480d901ba) (w 0x24dc49982bf0411 0x17ac2f484f702a2 0xafa079c0d90bda 0x3cc725820b12de))) (q (q (w 0x36406e84f702a2 0x3662f485eb0bda 0x24ca06ec20b19ed 0x3760a880dd16f6) (w 0x219c0fd8e91108d 0x36406e8e6b110a 0x3cc748887e81e7 0x3ce06c8e6b01ba)) (q (w 0x113c086cd031155 0x3cc05f80d91a76 0x80c2278ca6817f 0x3645bf80be81b3) (w 0x3cc5ba871881e7 0x2fa06cc0bf01b2 0x17a079c0d916f2 0x104448405f83da)))) (q (q (q (w 0x9941cb405f80be 0x3a1402f800a826b 0x19b202fc0f3000e 0xf6439940f38d62) (w 0x33cc5528bb88297 0x69650d8d668323 0x22420dace4f118d 0x1a920dcc925188e)) (q (w 0x2244487880517f2 0xdfc4cb41bb924a 0xc941908da70802 0x7f628b882c839b) (w 0x119a100c37512e9 0x2c1c49f42098762 0x20ac06242139546 0x174c51e40c58f42))) (q (q (w 0x8be48282088453 0x103c2068153130d 0x187c310848b080e 0x35c433a897a82a7) (w 0x186c50682338002 0xd04414428f8c3a 0x248c0a9817f14c2 0x1244310861b0562)) (q (w 0x233409189630c3e 0x2d1412b825d04b6 0x96c12e82571a42 0x18b4130828f121a) (w 0xa3c741861b0c3a 0x187422d803682a7 0x22bc12b828f0c36 0x186c5e8415382a6)))))) (q (q (q (q (q (w 0x54c1148d71091e 0xec42bf8bb482a7 0xa3e22d85c48453 0x260a14bccf512a9) (w 0x95c69082291b52 0x54c4b7825b04ba 0x24341478d7112f6 0x8cc14b815308ae)) (q (w 0x8ce226848282a7 0x54c30f825b0c36 0x95e71788d282a7 0x77401985370a75) (w 0xb407487bb00d6 0xb43dd806b1396 0x4bc33d802d81d2 0x1ac547814080d7))) (q (q (w 0xb427f406b81d2 0x2cba016c06b0ad6 0x90a035c9a102fe 0x200c0748633151e) (w 0x19403781c0825f 0x1be26c812e80cb 0x4bc0378c510c29 0x15a404489b680df)) (q (w 0x135c24a850f09fa 0x2a2c278412f81aa 0xde40c985d5097e 0x54c225812f03ca) (w 0xb4087845113a6 0x3a92097c06f0ad6 0x11446ef4193843a 0x7060e781690326)))) (q (q (q (w 0x26d20eec45101a9 0x1dd4032819300da 0x1f3c3a981c103ca 0x12542aa844b0ad2) (w 0x14ec29a81dd0a1e 0x7e449c40659a4e 0x64e693860080db 0x36f20e0c4c500d5)) (q (w 0x115c06a80011d36 0x112c27884950a1e 0x96e4fb846883bb 0x1940c9845103b9) (w 0x504016810f025e 0x1bc2b580e9006a 0x93429d8a62805b 0xb4128824f0ad6))) (q (q (w 0x54c074806f006a 0x114422b8d7e80cb 0xd401680650486 0x512016c0e900de) (w 0xb601680e9151e 0x245a01ace091325 0x32e2032c2131546 0xb2037c48d0aa2)) (q (w 0x7cc432402d8ede 0x7cc436412f9142 0x1ac49541419152 0x1164016419392d6) (w 0x84e2d18d2683bb 0x3a43b78a8f0285 0x944531414383ba 0x136429d824f049a))))) (q (q (q (q (w 0x4c409680e909aa 0x4c60a9802d0286 0x4c401681e109f9 0xc0a28789005b) (w 0x1ac401a40038896 0x1992098c6e50dd2 0x1344488414382a6 0x54c24941dd891a)) (q (w 0x9760a98a3083c3 0x216a147c1531499 0x54c006429782a6 0xa760a988c8801b) (w 0x1762158c1530f4d 0x54c5fd42bf82a6 0xb6e0a9870485a7 0x762187c1531991))) (q (q (w 0x54c16241d982a6 0xc860a987a4858b 0x2eba193c1530ef1 0x54c17b433182a6) (w 0xcd60a9852685ef 0x298a1b7c1531609 0x54c533437582a6 0xdfe0a98c1a86fb)) (q (w 0x14321c1c15317c9 0x54c6a743b382a6 0xf760a9886a8797 0x4fa221c1531d39) (w 0x54c261413f82a6 0x122e0a989968907 0x9a247c1531b21 0x54c2a5402782a6)))) (q (q (q (w 0x124e0a98e248923 0x3a2a0a9c1530399 0x53a0e6c1eb0246 0x7ae271814d1a2a) (w 0x228c35e840f0171 0x2284418879d0dea 0x21ec1c784530173 0x1bd42cb85c30b12)) (q (w 0x22c433a80010d62 0x295c22680b8897f 0x140458184a50f76 0x22a426a8c650156) (w 0x42d986b1097e 0xafa055c8b10cea 0x114448140b98bc2 0x25040918e04897f))) (q (q (w 0x11f423f8c3c8987 0x149e22a88a48a1b 0x21a229cc76f1281 0x1a5c6fe86f71b3a) (w 0x1e844058887128a 0x1f3c3e485c30b72 0x11e4091851516d6 0x14ee23e847f08f6)) (q (w 0x26722a1c45b1149 0xebc6ce876d07da 0x2d541f684668a97 0x221c6fe894503f2) (w 0x152c43481cd133a 0xba423543ed925a 0x1556000854b875e 0x156615f818f0385))))))) (q (q (q (q (q (q (w 0x11aa2e2c4531231 0x2b7a188c3b10622 0x252a2e9c47d08fe 0xfb41d383b11b4e) (w 0x1f3c3d087530f0a 0x1dbc4a081230a2a 0xfb622685c5125a 0x48c2d08a6d1c09)) (q (w 0x1dbc4a1894102fe 0xfb423e847b09ce 0x361a2ebc61107d2 0x14e22ecc47d08f6) (w 0xfdc17681d50246 0x204439587530682 0x175c2e983ed11d6 0x221c56282be8bcf))) (q (q (w 0x179c0b4816b0b5e 0x2e3c2ec894309aa 0x175e2eb85d3101e 0x11d444381ed1289) (w 0x126c4a082bf06de 0x16bc04484fb1396 0x11f423c84d51596 0x12947078b168bcf)) (q (w 0x67c4a087970246 0x179c0b481a10bfa 0x175c48c847d08f2 0x251450588688343) (w 0x10440fb81ef125a 0x253429d892c8823 0x18f42a488751846 0x373c3cb86a7001a)))) (q (q (q (w 0x10444248e2315f6 0x23ac61f81d303ca 0x16cc2eb891907da 0x1f3c3a9847916d6) (w 0x29ac2d0816d110e 0x157c0918e050f92 0x6844a1847d08f6 0x1a9c579800c8a77)) (q (w 0x21247118afb0f2e 0x10462d981e50822 0x11a44348407177d 0x1124082892d0aaa) (w 0x388c4ea879703c2 0x22404782e91092 0x129424d841108ea 0x5a40b688870a76))) (q (q (w 0x1e843a98a6b0b42 0x2dac3e787c90b66 0x11e42af81231c0a 0xfb4475847d08f6) (w 0x6844a185d71232 0xfb629381a18a72 0x71c4a185fb110d 0x38407588931002)) (q (w 0x230c4a681e106ae 0x30c16682cf0286 0xdec61082a104b2 0xe2423d87c302e2) (w 0x116c1f689190c22 0x2ada070c1a1114a 0x230c16d863d150a 0x50e33386630c22))))) (q (q (q (q (w 0x25144a185b90e59 0xdc40c89590a52 0x23a40a18255004e 0x1974331894d081e) (w 0x116c227892d01c2 0x22941c4847d08f6 0xfb448c86110342 0xb9c4fa894c81c3)) (q (w 0x23ac4968cf301ae 0x31bc1d383d90916 0x18e46d3881d08b6 0x2dfc4a2857f1296) (w 0x158c28a811710d2 0x684452847d08f2 0x1f3440887850f42 0x14e407085d3101e))) (q (q (w 0x35c22a891881af 0x2a1a06bc1a1114a 0x150a070c47d08f6 0x5a461541718bb2) (w 0x9b414141a18cb6 0xb3e30884e6838f 0x18621bdc61112b5 0x23aa1f6c47d08f2)) (q (w 0x35c208c9470cea 0x35c261854281af 0x2c4c2998af48a2b 0x5c453684c28a4f) (w 0x2bd407389431692 0x1f2453581708a77 0x14c429984c31286 0x14ec1c2417181ae)))) (q (q (q (w 0x2c4c22d88a502e2 0x184415982710f2e 0x171440780d70ba6 0x1f3428a40d781ae) (w 0x12fc06bc76f01ae 0x12fe22c88a482e3 0x35c4818457059d 0x115c47544c382e2)) (q (w 0x35c22c89028a2b 0x240c64284908a77 0x29b41f6454381ae 0xdfc41f40e181c2) (w 0x18445b1853f15a2 0x23ac4f888a486ff 0x182422b81e508b2 0xdfc4a680e1128a))) (q (q (w 0x1dbc4a081711232 0x112c49685431296 0x130c4a180d71206 0xd2445d8afe81c3) (w 0x19d428a417184b2 0x3844a380d71206 0x115c6d3841081c3 0x16044a5886907a6)) (q (w 0x11e44a0856307da 0xd2606b890308fa 0x1f5c0448a3f14e2 0x11f423d85d91d92) (w 0x24b429d88a503f2 0x251406b89030896 0x1046562833087db 0x3abc0e8888702d2)))))) (q (q (q (q (q (w 0xd243e787531b92 0xfb44a184d50bfa 0x24b429d88a503f2 0x251406b89030896) (w 0x35c48184511232 0x17a402388868693 0x143430086e1129a 0x324c3d0880d0d2e)) (q (w 0x17640bf87db0fae 0x11f423f847b08f2 0x35c481844b125a 0x110a023c34901c2) (w 0xd24070cb230936 0x250c02384be87db 0x246409f894b07da 0x35c481834908a2))) (q (q (w 0x23ac33a89470a72 0x11e06b890308ae 0x256206bc6110805 0xc0414143498c22) (w 0x35c3088cdf0603 0x18441ce838487db 0xe7445944038506 0x110e1f682830c22)) (q (w 0x100c22182af0a69 0xabe00483ed0506 0x1d3c43e89a9129d 0xcc15a8a5f0dd6) (w 0xe6c0f285b30bd2 0x143c304870f08b2 0xb341c280891186 0xd4c27f864f04b2)))) (q (q (q (w 0x8f465f82b70d5e 0x130466a84511052 0x112c06b88750c22 0xabc14183ed04de) (w 0xe140ec8600859b 0x184431f86c5073a 0x5c446141d98522 0xb341d1839d06fe)) (q (w 0x21d4141861103b2 0x8f20b8c2af07da 0x6f20ecc8b306a6 0x116438085f30a0e) (w 0x34244d888290c02 0xabc0ec81710f86 0xa0c06b83ed04de 0x126c0f040d78c22))) (q (q (w 0x35c3088d0902e3 0x7820ecc61112b2 0x19a4308849b12b2 0x13340f0423d81ae) (w 0x215447a826f8936 0x35a11ec0d7047a 0x18444ac88f504de 0x114400482b6855f)) (q (w 0xbcc1b880371346 0x252434788290516 0x121c62484bd093e 0x193c11e80d70c22) (w 0xd240ec82af05a2 0x9545ce86dc8517 0xbf46c2845104ea 0x7845ef84a5047a))))) (q (q (q (q (w 0x13f430884a11052 0xabc32780d70516 0x1b72166c34903b2 0x2e7a179c2550c82) (w 0x20a431682f306fa 0x78435984a1059a 0xabc16883490516 0x184406b81d9047a)) (q (w 0x7665e181ce81af 0x78211ec9a703a1 0x31940d1428b8a46 0x14c42b841a38b5e) (w 0xb362248938855f 0x1c3a168c0a71535 0xa2c2b842f385a6 0xbf659a81ce8517))) (q (q (w 0x11c2db85b51729 0xdc630888c28693 0x1aa2103c20707cd 0x2bf40f0439b9bce) (w 0xe8e3088950873b 0x243c4c58a831249 0xe721f6c98d1272 0x2b34538439d8a4a)) (q (w 0x94c52544038c22 0x2adc1a782fb04ea 0xd544f786a1070a 0xe8c201823f0a62) (w 0xe76308839d1a12 0x2492201c4551161 0x3664682444388aa 0xba423587990ee2)))) (q (q (q (w 0x13223cc08905de 0x243c08781231bae 0x74c50f8a7c88f7 0x243c23c847b08fb) (w 0xe6223cc45f14fe 0x7c420142118422 0x1aec272439990e6 0x1f8475084b30aee)) (q (w 0x16e43a6899514a2 0x26444c64403808e 0x9c36489e088f7 0x11fe35786a8804f) (w 0x3912243c43f1781 0x15bc59544bd8b96 0x12fe4b8855f0672 0x1d2a260ccf91859))) (q (q (w 0x26344588cb511fa 0x2e0c27586168987 0x23f446a84c3035a 0x9fc3a68a510e8e) (w 0x15cc448898d1676 0x22c40e889950f32 0x15cc26182c708be 0x117c0e889950f32)) (q (w 0x2de442941ad9162 0x38040f681e912e2 0x255a0f4c8911162 0x1e443948b550ae2) (w 0x113449c8cb511be 0x22c407680e502d2 0xd040c788910332 0xb1e487819f124a))))))))) (q (q (q (q (q (q (q (q (w 0x3abc17482ed19ad 0x2494458816913da 0x32d40cf88051122 0x40c781991272) (w 0xb1e22b82c68987 0xd040918cbb16a9 0x112c758890f12ae 0x5a416380010986)) (q (w 0x24940cc88b101ca 0x63c0f48b13033e 0x9fc1b141998332 0x1e84395846908ce) (w 0x14cc0cc8af4833f 0x83c402825a84ff 0x113c49c42c7842a 0x130e2278cc486c7))) (q (q (w 0xb3645881f90599 0x196420b872b18b5 0x22443fb898d1022 0xcc40f0828f0d3a) (w 0x246bf85e10c1a 0x14ac287827f124a 0x2bd44e581990b46 0xd040cc8dd509aa)) (q (w 0x12fa20bc27f124a 0x214c0fb8d1d0dde 0x175427e89710142 0x116c45885a3057e) (w 0x98431744bf8712 0x1a741cb87270c1a 0x1254405872502c6 0x2ea423a874d0e9e)))) (q (q (q (w 0x282c4b844e58246 0x1394275cd4303ee 0x38c287827f000a 0x116c458852f12ae) (w 0x15ba272c85301d2 0x21cc0f78b5d0c02 0x13ac68e450d92ae 0x214c28684e5074e)) (q (w 0x116c45881230a1e 0x11d2272c52f12ae 0x168c25f81e91392 0x255c071850f09ca) (w 0x3a422d88b10a5e 0x3af46e481991636 0xd04229892481c7 0x9fc0718457121e))) (q (q (w 0x140568aca81c7 0x9fe22a80e30012 0x143c56584a71645 0x25c42ea860a894f) (w 0x129c16681e90732 0x112449c84551162 0x1144487852f12ae 0x105c487427f84fe)) (q (w 0x2b413f80e308b2 0x38c00480051596 0x9fc0718416859b 0x7a468881ac81c7) (w 0x126c22583311272 0x27c2d9890f061e 0x37540718b230112 0x9fc16684d51596))))) (q (q (q (q (w 0x66457a81990a56 0x77429581e081c7 0x237a0ccc2bf0b5a 0x2e8a0d6cca51456) (w 0x20820eec3db07aa 0x5d40dd41e9963e 0x83c10b889112e2 0x2d2c4c6427f87d2)) (q (w 0xa941848a250992 0x96c04086110f32 0x116c3dc800113ee 0x25e442985050586) (w 0x206023820502ea 0x204088c2150221 0x19442ff898b0aee 0x201449c89db040a))) (q (q (w 0x25944928891089e 0x5d606b89708103 0x115409380e30102 0x184467f8cde8103) (w 0x1154102c009000a 0x78c0f282c6842b 0x24e422d821508aa 0x1fac3d08127089e)) (q (w 0xa9667f8c90842b 0x2ee413f860d03c6 0x1428b8455124a 0x113c07189650012) (w 0x2a544ab890f024e 0x83c10281e284ff 0x49c10a84550102 0xe9c672408192ae)))) (q (q (q (w 0x18244b8820d07ce 0x9fc3cc8ce31122 0x11540f18925040a 0x4444fb88530002) (w 0x816093844f1272 0x17fc1d4841b0b29 0x1f841f3825b0ba2 0x44bc88d50f32)) (q (w 0x20210ac04710a6 0x25c44ed821504fe 0x79410782171122 0x24e40718111040a) (w 0x255c4878127089e 0x49c6eb408188b6 0x25c2040c4590102 0x38c2d989db1cc6))) (q (q (w 0x277a102c081030e 0x259458983410a2e 0xd8a10ac92501c6 0x2e5c4ab42179d2a) (w 0x145c0dd427f8102 0x8bc4c6898b15aa 0x113c49c8805042a 0x65c0b480e312ca)) (q (w 0x243c0c38891000a 0x2040c3821704fe 0x2dfc4b8820508b2 0x65e09c839c8103) (w 0x6ee4ed81ff0bfd 0x1abc29681050ab9 0x32fc1db8b1104de 0x16cc18484551316)))))) (q (q (q (q (q (w 0x2475085ff131a 0x1f840dd881b12ca 0x337c24a85e30f8e 0x243c4398957000a) (w 0x25c40cb8de508b2 0x130c071808101ae 0x116c30880d712e2 0x27ea082c08101c6)) (q (w 0x24e41a087cf075e 0xce42278925105a 0x21cc22c8455121e 0x4144ab85170102) (w 0x5220ddc0e312ca 0x8161a083af16b2 0x25c2103c3af040d 0x6e20ddc1bb1afa))) (q (q (w 0x25c42b781ff08aa 0x255c28b80811d22 0x6ec0718965020a 0xd8c1d781e88373) (w 0x110c487885303f6 0x20443984590672 0x6ec0dc889112ae 0x143c60141b9820a)) (q (w 0x24e20ddcb4919d6 0x214c22787a1040e 0x40dd86911022 0x1154492834108b6) (w 0x6e409c8459121e 0x2044398005020a 0x41609582ae8103 0x103c09cc0a91c75)))) (q (q (q (w 0xe7a0dcc0811162 0x10940dc898d0bd2 0xf442288ba3124a 0x20445880e30792) (w 0x214c113893903ca 0x39d20dcc609044a 0x2f2c3868425080e 0x88443985e90d82)) (q (w 0x2a620ddc2271272 0x114c0fdc925084a 0x32a400081bb131a 0x38c0dc890f0a42) (w 0x88443980811162 0x89442982271272 0x8f20dcc3a70c12 0x115c00089f7011e))) (q (q (w 0xf9422884250377 0x22c407183a70372 0x24e411081e50102 0x18241128853044e) (w 0x262c1e081ba8373 0x22c4212885310e6 0x11ea0ddc0e30102 0x10940dd8139081e)) (q (w 0x20445880e3124a 0x89c49c822103ca 0x6e4304822510a6 0xebc041413988a2) (w 0x214c113893910e6 0x4e44878521044a 0x20445886090442 0x7ec6cb898c8373))))) (q (q (q (q (w 0x24e409c890f0372 0x1824110822710e6 0x4e604088b101c6 0x24920dccdfd10e5) (w 0x6ee45889651ce6 0x112c49c80e30102 0x254c11e41fb88a2 0x7fe458800113ee)) (q (w 0x1422b80ad14e1 0x1732103c0090102 0x28fc27085650af6 0x4543a78e6700d6) (w 0x25944bc851704e6 0x11c43989251162 0x255c283820680d7 0x17dc04080e300d6))) (q (q (w 0x11442258139034e 0x7ec4c68b5703f6 0x21cc3fe8d4280d7 0x204458806b03e2) (w 0x33c2035c44b1272 0x10945e441fb9016 0x20c4294207924a 0x24e41d78207044a)) (q (w 0x18240f28873044e 0x1ac4878dfd0a42 0x38c04088b10272 0x1d4c3a0828080d7) (w 0x1f543e7808b0f42 0x3b2a041c0470292 0x1d3453589651916 0x38c03589c3039e)))) (q (q (q (w 0x255a09cc0811162 0x4e669d81390ede 0x48c4ab80091701 0x1404088b10272) (w 0x263465a81ba8273 0x38c040844b1272 0x1ac09c890f08a2 0x2de44a98e3a8377)) (q (w 0x11cc43e811510e6 0x112c49c8cb51162 0x270c4b28c8b0a2e 0x4e448780e31162) (w 0xcd2035c08100d6 0x255c004813b0bca 0x6ec09c890f00d6 0x38c06b406b8c02))) (q (q (w 0x184423f413980d6 0xad20ddc1f9139e 0x22cc65f81e1008a 0x243088d85070a) (w 0xe9c0948353074a 0xd4c4938e130376 0x2a442984511316 0x25c40fc84570002)) (q (w 0x22c422589390272 0x332c4c641bb8102 0x115c49280011322 0x38c4b283d308a2) (w 0x4e44b880811162 0x12210ac44b1272 0x58c10e80ad15d2 0xe9422b826b02c2))))))) (q (q (q (q (q (q (w 0x4a404083530012 0x6fa024c00501fa 0x7fc10e807f1626 0x22c4225893903f2) (w 0x3f409c89710102 0xe9c10a81bb080e 0x12622b804902b6 0x6ec02484511009)) (q (w 0xd22024c44b042a 0x2c443f786e9095e 0x26a44bc898b0782 0x1f8475085ff0e9e) (w 0x7e44ab876d132a 0x259c6bd899082b7 0x24941dc815b073e 0x3a842d9898d08a2))) (q (q (w 0x26543cc87e10bfe 0x249c4ab856f0eda 0x24e40fc804910e6 0x38c4b2844b06a6) (w 0x4e44b880811162 0x16e4018898c8093 0x1c72018c9650b66 0xd9413c850f1cce)) (q (w 0xcec233846b0a12 0x366434f89390572 0x1dec1d383df1746 0x25e446a8ae71322) (w 0x1e643a787250246 0x100a0adcb55132a 0x1ffc40a86610492 0x2d2c26f85470f5a)))) (q (q (q (w 0x15f42bb815b131a 0x1f8401885ff0ade 0x1d344ca8a6b14a2 0x25c44b2897916aa) (w 0xc602386df12ae 0x59c1eb80431745 0xf7c11180fd07be 0x24e443988531122)) (q (w 0x7e40f981f703da 0x38c065803103ca 0x124487813912e2 0x59a0adc0811162) (w 0x58e10f80fd0086 0x16cc4c6843b1965 0x26543f085ff1d42 0x224442981f716aa))) (q (q (w 0x3940b041bb8f1e 0xe1c36486cb0bde 0x58c2478ba3069e 0x224410f80fd0376) (w 0x25c40ad8e130f1e 0x243c07189650272 0x20445889570092 0x11dc0728de882c7)) (q (w 0x3f40b1843702c2 0x384c3c78891043e 0x259409c897102b6 0x255c024890f01c6) (w 0xd220b1c0811162 0x1b9c2ff8ea106ce 0x265425589a90fc2 0x2d545af869f0e9e))))) (q (q (q (q (w 0x155c16986dc8377 0x3b406486ab008a 0x1fc0e481bf01d6 0x6ec0fb88530656) (w 0xf6c1ea81dd091e 0x25e410f8163074e 0x1e3c44880fd1316 0x4e44b8815b1c26)) (q (w 0x12448780e312ca 0x11604088b112ae 0x24e453f81f90375 0x3264c5890f12f2) (w 0x21cc0f983b70375 0x262c70980c9008a 0x25944bc895702b6 0x25c404088b101c6))) (q (q (w 0x116024890f0272 0x3a841b384b50691 0x1f8437386e90bfe 0x2d6c3a789951352) (w 0x43c2b840c9839e 0x25c44c580c90a62 0x25e407189650272 0x12448780811162)) (q (w 0x4ac2b840eb808a 0xedc0adc87301db 0x114298890f01d6 0x112075c0491316) (w 0x22c40f98873020a 0x3ac09c89710102 0x3ac076899e81d7 0x3ae02285310272)))) (q (q (q (w 0x147c53584df0b3d 0x16e40e784730e9a 0x26340f9858b0b1e 0x39c095850910e6) (w 0x25e40658571021e 0x25c404088b112ca 0x114298855f0272 0x24e2095c0eb01c6)) (q (w 0x1d4203843b1cea 0x17fc75085b3131a 0x1d5c4ca88910fc2 0x56c0f98113039e) (w 0x11429880eb0256 0x38c4b28049121e 0x4e44b880811162 0x126023871e808b))) (q (q (w 0x1eb203ac0470909 0x11c52940eb808e 0x56e02387ae8257 0x1c5a0b1c0470e25) (w 0x11c06941bb808e 0x7760238b6881a7 0x2f6a0f6c0470741 0x11c00b4215808e)) (q (w 0x15e0238056802f 0x18a08cc0470231 0x11c1fd4063808e 0x6160238184842f) (w 0x60a111c0470689 0x11c5594183808e 0x9ae02382808493 0xdaa04ac0470129)))))) (q (q (q (q (q (w 0x11c1534273808e 0x11e02381ea84f3 0x28620f5c3e901a9 0x72c375427f8396) (w 0xe00480028503 0xde2086c27f0219 0x7bc041427f8396 0x7be1748cd68107)) (q (w 0x1c626b80711369 0x24e2153c9ed1d5d 0x274429b42af817a 0x216405488b6856b) (w 0x374415a42c3927e 0x1c603884d70012 0x2494448876910a5 0x3a6c5aa42b59272))) (q (q (w 0x7946b542c78246 0x1c46ea8de2859b 0xc3e63280710486 0x4aa195c3b7008d) (w 0xe4c55c834302c6 0xd0e56381e2866b 0x238a1a2c3b117c1 0x78420086450da2)) (q (w 0x18aa1a4c2d70936 0x29bc3ec83491cc2 0x37f443c4349931a 0xfc402c83f286c7) (w 0x3f401f87de80b3 0x59610e816102ca 0x3520d7c1af08d1 0xd0434f836594e2)))) (q (q (q (w 0x8da1b5c425124a 0x22c08c405580aa 0x105416086fe8233 0x33c0098184846f) (w 0x922067c053029e 0x17fc25b80130b6e 0x1cfc3f3814f029a 0xe4c5ad80530f06)) (q (w 0x61608981f30b52 0x17fc009817d008d 0x1f9c0a781cf13f2 0x44c0f9873f0e52) (w 0x16dc34a8a268027 0x58c03a834702fa 0x3ec39a87370eee 0x12ec00a80d10a9e))) (q (q (w 0xd9c0f9814f029a 0x12d419a8222808f 0x17fc0be80190b6e 0x26543f581cf13f2) (w 0xd9c023873b0e82 0x1e0c3c986e9072a 0x44c0c280131046 0xc3a023c59103e6)) (q (w 0x3ee66380d189aa 0x51c2fb845b17a5 0x9442ac8588830b 0x42c1db8dcf155e) (w 0x2af445b88b500f2 0x199c40c8b8b0b4a 0x37fc41f8b3f0096 0xcdc3468af300ce))))) (q (q (q (q (w 0x434458844b1846 0x79427b80331ac6 0x12e0008675028e 0x17dc0f98185089e) (w 0x374015893880f3 0x82c0a381e500f2 0x61402580010cea 0x2e62015c5f703e6)) (q (w 0x614025802b089e 0xae2fb814703e6 0x12e42981f71161 0xe1c0728ae10da9) (w 0xb466d8087004e 0x41c1ea81610006 0x1e66b181e50866 0x21e1ea83db10a1))) (q (q (w 0xf542388bc70b49 0x6fa085c44f1ac6 0x1eec6f980e5010a 0x41c0b08003056e) (w 0x42c23b832d1a6e 0x11346b1844903ca 0x582001c44f1716 0x34dc0838085951e)) (q (w 0x11c45e340e588ee 0x2e2c00180e507ba 0xe2278d6303ca 0x139c5a289af0099) (w 0x278c415860d152a 0x197423b84070df6 0xf6c6c088b7157a 0xccc31e8d2f167a)))) (q (q (q (w 0xcc45083410006 0x1124225806703ca 0xe226844f1ac6 0x39621b843310a1) (w 0x308431180850379 0x2e2403c40858d0a 0x2824343864b18de 0x21440838085006e)) (q (w 0x112c0f28477065a 0x21a03cc0e51ac6 0x35d403c8471178e 0x19d4025800303ee) (w 0x113c22480011ac6 0x3232001c5f7089a 0x24e2001c003089e 0x47c429404b823e))) (q (q (w 0xc278804b041a 0x116c278404b8bee 0x324414c8d5c80f3 0x1164308816102be) (w 0x115422c82a4810b 0x2db454e868e810f 0x57a072c4f90c46 0x58407286310e4e)) (q (w 0x126c014410b84ea 0x37cc03781e10053 0x94c1ac82b701e2 0x214043810b04aa) (w 0x49c0c380fd03c6 0x3e22a8459001e 0x18445dc85170f79 0x3964278406f8c1a)))))))) (q (q (q (q (q (q (w 0x37c2042c5f70006 0x3a078cbb917e6 0x79403c808519ce 0x80c278802b02a2) (w 0x3e02585f70006 0x5a449884c501e1 0x78c72885011bda 0x245c0f280a705a2)) (q (w 0x78c4ae810a80f3 0x1e4121818701fa 0x116c03386110c1a 0x80c27881e5163a) (w 0x1e62788aed08aa 0x3940ae82951ae5 0x61c07e81e30216 0x794278820308b6))) (q (q (w 0x296c6704085894a 0x1e42528085118e 0x80c27881e515da 0x216051834280f3) (w 0x231c0c3808703c5 0x79422d84a5010a 0x13c403c8aed1cbe 0x396446340798406)) (q (w 0x83403c812d024e 0x544278804b001e 0x3e01585f70006 0x1f7a025c6111311) (w 0x20403cce231b9e 0x3c22d80010cea 0x2254403899281cb 0x1f6c2bf8a0f0e56)))) (q (q (q (w 0x145c1a08df11926 0x3fc31c86231626 0x1154088815502d2 0x10c13a81b5024e) (w 0x19c4ea82d51d12 0x79422d8e2308b2 0x339c2fb802b02a2 0x13f426284951596)) (q (w 0x27942508ded013e 0x842078c00f01ca 0x1df450b40ff824e 0x36b46fb8b8d145e) (w 0x934121848b1932 0x3fc463825111a2 0x37b407884b908aa 0x279456584950942))) (q (q (w 0x394711845b19ce 0x3c0f2809f08b2 0xae2fb802b02a2 0x3967118dcf1c5d) (w 0x392036c06d1161 0x2282072c00f0056 0x24fa078c91703f2 0x72207fc8b703f2)) (q (w 0x1ad203fc07f087e 0x4240b3410b9a7a 0x2ff470f80430536 0x35240f285f709e2) (w 0x43432381e0821b 0x387c5fe80431a1a 0x17dc0f2832509e2 0x4362dc87ca8087))))) (q (q (q (q (w 0x243a088cdf907ed 0x1c3c2c4411f9cda 0x44c5ad41278b66 0x5461a083b7028f) (w 0x55657289ff0411 0x57621e82d300c1 0x57e1e483d119f5 0x616498817f122d)) (q (w 0x61e18f831d09e1 0x22820dac10903c1 0x11341bd41bd989a 0x15ac14141c98896) (w 0x82e30880368407 0x37c0ac8a65181d 0x1ccc16e807f1512 0x109c23b83d50e1e))) (q (q (w 0x117c48e85b91256 0x7dc45b407f8b66 0x230a06fc97710b2 0x1c520acc2430482) (w 0x13da106c59d17e6 0x247a108c1e50c12 0x3fc4bb40f181e2 0x39ac5bc871881ff)) (q (w 0x9262a881e08447 0x2036c06d12e1 0x284000424d8606 0xa56687893c84eb) (w 0xa66000845700cd 0x214dc3230001 0x10a40df42a58652 0xd6c2024107820e)))) (q (q (q (w 0x5661288158837f 0x1dc45d48019072d 0x25a128c123132a 0x18fc14742c188ae) (w 0x27746c48d6685a3 0xb763ac800085ab 0x25a2181c0eb0fe5 0x614413431d8292)) (q (w 0x62443a43239262 0x290c3a784951352 0x62608a817f1342 0x55c45081a7008d) (w 0x11e47f88c11242 0x7b43fc867f0c6d 0x3a8428885b701d6 0x1f8425585650bfe))) (q (q (w 0x26543f789a9147e 0x227c4d0817f0e9e 0xf0c485890711fe 0x62444f41a7876e) (w 0x6260d3890711fe 0x1d3c06489a91401 0xcc0f6c9a102fe 0x1340c481a7008e)) (q (w 0x17fc00a832a808f 0x1e143f0814f072a 0x1f3c3e3817b0e82 0x17fa00ac5e316be) (w 0x1f840a680cf0352 0x1f3c3e387530e82 0x178c5af8381002a 0x16e40694015876e)))))) (q (q (q (q (q (w 0x28fc1a28564819f 0x24aa0a6c9a90e4a 0x399a086c91d021a 0x9aa0a7c5170b72) (w 0x1d041d78b2d02fa 0x230449087a10ea6 0x36c43e788ff122e 0x9aa0c4c1150292)) (q (w 0x5ec39f87290f32 0x35e45ad87830ee2 0x241c48e83af0682 0x62446789611262) (w 0x43448f4189822a 0x6a64d9895e834f 0x9ae6bc84610575 0x6bc3cc825103b9))) (q (q (w 0x103c1a08ba118ea 0x33c2d9831a8577 0x15fc48388bd01a6 0x28fc0a6831c8637) (w 0xc9651f8553063b 0x5fc4c0827908e5 0x15fc2be81230a2e 0xca60f58a4f0cde)) (q (w 0x25aa18dc31b1225 0x24c43ce8a830622 0x48c6d8832512d2 0x16cc23941eb83d6) (w 0x1cac1358c748657 0x1692135c7a10f0a 0x48c760432d97de 0xcd607187de8667)))) (q (q (q (w 0x33c509840f1189 0x53a1a1c57f0d62 0x15fc01a88b50246 0x2ed44584345949e) (w 0xd1e45188b514f2 0x36c204ac50b0129 0x6ec3e043598246 0x241c3a4888086b7)) (q (w 0x2cc44043678166 0xde6207838d02aa 0x7321c0c6b11525 0x241c44589690762) (w 0xe1e4c08a80839b 0x55e47f81571251 0x14442bf805d070d 0x2d0417e84b309be))) (q (q (w 0x1762dd84730eae 0xe54255802101b5 0x5ec3b885671a16 0x7643cc838b0b8e) (w 0xec42078a83045e 0xbf6285873c81b7 0x260206dc57f01b5 0x10340aa43879402)) (q (w 0xb1633182c48717 0x10fc23483ef1931 0xe4e1628407087a 0xe666368ae31a79) (w 0x244c4c9840f15c9 0x37f4436439f927a 0x72c09e81f10743 0x37f4442413d9262))))) (w 0x29621dcc867076f 0x3824130839d0406 0x25dc30880c91476 0x203930a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425454),(1,106112536551457),(3,9335137991967364071457),(5,131954348638238),(6,98967590600851),(7,9664471073),(8,14832820429),(9,71281879755114352782148243267682295833),(10,11053721301619393815416615307103829986468274839574),(11,309515236545769524621889232925),(15,12619041168280206852168),(17,130868802688602808906743815),(18,16711950537),(19,136353536188530),(20,16174882998),(21,105563787370529),(22,1728663),(23,986393881107906624),(24,2776769485512112659190157602347036366623424530),(25,10604134430),(26,9298276029016866521177),(27,1044959370579132584),(28,100615582785671),(29,69287875487295499042946359508211023889),(32,1581169),(33,72844864969728566370246689),(34,1080944732324888602),(35,167636615128448164002112410101709976683610310810214422),(36,1823976541990764550),(37,945858188544196722),(38,14362787926),(39,859166961513258265664530341919),(40,299610809168213914324107051039),(42,30225064158939170161885199),(43,14942074387581001416719),(44,1414163272303001611),(45,12953460790),(46,337576226720934541495828388132320079724566),(47,9335047883686570516513),(48,9335137989766931775669),(49,14351832620417824284678),(50,1135012671697158205),(51,12214255649),(52,1117016414861107254),(53,1080987615492989040),(54,8855446067260836151329),(55,68609897962403275251048470),(56,1794187),(57,13758505099),(58,1805998431794724936),(59,1292611164287197206),(60,131951194415216),(61,132504708554922),(62,284755831075917288663247339551),(63,19915112083744537878584850992942052852826351837242),(64,131952066846832),(65,1282428976984032725543442498211747406125645841),(66,1017901487387492491),(67,8338712035072651903110),(74,279803767026875183949909409798),(75,100066162573335),(77,100059182383134),(82,76473708761158930228445299),(84,19647258389713345988214801),(85,8519206292509740666384859980562462),(89,123707273224246),(91,9335133469124001595504),(92,14832853149),(94,12281847872),(95,1139532211961094177),(96,131953946181686),(97,16980517037),(98,1072180602567601174110311768096),(100,1349350269887736214376938461898709597021224982),(102,93702597957880921314410536),(103,309519770017737215563647959072),(104,14765744262),(105,284755528881373903497283780640),(106,14362820694),(107,15101280370),(108,9335047882586253582369),(109,1393961288191071237026515345867653634431639574),(110,1008911880117485601),(111,9298167906337228292129),(112,1843419),(113,131956093378672),(114,105562914955297),(117,1824012830304206920),(118,118211594100883),(120,8265006138415519318049),(121,37783396492984790827851801),(122,9335174030106943537182),(123,139104597450940),(124,61479310120983581664321861974965420066),(125,1802459),(127,9298167925029865488417),(128,10670751777),(129,1139547061341233185),(130,118207768846450),(131,56523960509000859153277068),(133,111062755410088),(134,41875103893066900871162440650368221206),(136,17833500702891379806879758),(140,117570065252510226595323919),(143,8855274924974552252467),(147,71334888480496226650529822),(149,1747451636638908488),(151,6862900447730471485473),(152,7626810007714493832351594782195768),(153,16711606407),(154,11437229051170372370439),(155,139104932528309),(156,131956496031856),(157,8855405529915917942896),(158,8302016723447221329951),(159,16712081633),(160,8043492068447883051041),(161,1117025214645305458),(163,16926990841650492131721241),(164,12618090910408166268950),(165,75262495293066586417733690),(166,1042382087327481035551121268758),(167,2535585955985303265378411156332566),(168,299616248301339463385859964953),(169,136905372344495),(170,299616248522722925113529073690),(171,5030592244737567328732507689680954),(172,9298275986130812846194),(173,1837523629186318408),(174,1139543210299138205),(175,9187460435143231373402),(177,1751918947952836614),(178,594266835237651577254507004016),(184,14228750535),(186,1080983764987674720),(193,14942272559708702466054),(194,8043645209524696244251),(195,8264938578374802260001),(196,36225357568351563639451569706118668313),(200,284755831075917288663650066470),(201,5111707018196975146580953457221654),(203,118208171499634),(204,66196584731170742476103795),(205,8855153307995283177584),(207,71946777714161043026866710741162213408),(208,11585573202866460909618),(209,66499000662538279307149450),(210,2535600816705977789725482202652727),(211,41875225666774144392830268248814780438),(212,8265123232001669980187),(213,9150404801458388541468),(214,29318849468124207614500886),(215,284745856294081232413839851546),(216,8265123215508995792923),(218,918844285683703957),(219,623994324093756131316914692244),(220,1080987616164053016),(221,1769933346462318598),(222,6862900449929494741025),(223,465521978768795551508016021619),(224,61356343022191452939870230),(226,7859263322892843270280),(227,108862993653874),(228,14429986930),(230,5030577378574623272927198748041247),(236,19647258430245742634549270),(237,1139543212044009646),(238,15089702383366206349318),(239,27505829673574941681926150),(240,14228750536),(243,8154420248466060157078),(244,284745856257174233466464870422),(245,337600155401039166311899621926522692304927),(246,164715609056293214607369159134857245483030),(247,160950341171321148146612125711),(250,309512515282083774287235506198),(253,126034796857414182844719159),(254,103367400765086945107173401),(255,4868209155767955255592982107389978),(256,9298276029017134923869),(257,188589250352122100391121867314338832237164542512283670),(258,2332702436106670095721047907311638),(259,39881261899389527615064919489227513878),(260,11806461178467179749408),(261,1044935180786401394),(262,309521584070553929409513275418),(264,105563720712225),(265,995413179554685074),(266,4132561611054912176172),(267,4237311745521495003114192187113910479922520098),(269,9150598470542459920441),(273,1013415479879106593),(276,36574175444400187866800160),(279,299610809352780439751368302624),(280,14698078355),(281,129757540262060),(283,114859537981668596111482906),(285,203417369329699),(286,19647110820264355939172366),(287,94018043199622),(288,98416089710726),(289,124804368777350),(291,574471885158684338592804446295),(292,121510196510920),(293,14905419600110310195234),(294,792727004046802990),(295,95117554827398),(296,124824800856404757194203143),(299,67706930159792552986853409),(301,96722920790031218923503648),(302,139103322218696),(303,2900067),(307,1324083581899038726),(309,71947000857815462659191851700164231190),(311,14228742343),(312,15168036999),(313,47688082829932397421023843468236267546),(314,9731956782),(316,14315123814493904920648),(318,963870386419859479),(319,100615783194655),(320,981886983817388059),(321,13288915058),(324,125732122414916735919767560),(325,986406529585971350),(326,846816880043695580120248672326),(327,139103053766856),(330,9150449838560012861473),(331,1135043459768008818),(332,3624255521),(333,475423383278327734429534240801),(334,1135044011470069875),(335,1085468126852882577),(338,132503030603822),(339,1318505194875462800580500705722382),(341,1121530462869315794),(343,131954281734208),(344,9335174027361318961352),(345,15168037003),(346,4868253730072293132584077790273550),(347,837765199746654346),(349,37361029557394780168056576227783341733437218488351),(350,284755831075894770665110487071),(351,121510733349021),(352,96217871876119),(353,5111642636853189628410691636690970),(354,139104395690141),(355,26297162157928485549760538),(356,1116998272919207993),(357,139103389319341),(358,123709756252193),(359,120409006915698),(360,1139547610560569563),(361,139103053611165),(362,2535600816705940878207542775513119),(363,16712081581),(364,5111711971772808855189187672096916),(365,98968060395688),(366,136902486597678),(367,1085495068377850032),(369,6369444173129812637842476311650351),(376,16712007737),(377,1139540461520126109),(378,1139547609620979900),(379,76171477301770368159645810),(380,2398324453952106733582),(382,74960485185565617902329913),(384,13288988786),(385,1598832848935682120),(388,1139547610090487922),(389,9150593953747551846433),(390,139103321718941),(391,120960977551494),(392,96723400707105666021908512),(397,41210956469843742044047777611876057120),(398,8539508527287539113596986302324758),(400,129757540417736),(401,36225357568333127520697930367193309209),(402,69955653855569445169670854628402978838),(403,98967590625448),(404,4326682165845732437578272700086630968409194527),(405,66796509210442440751923222),(406,76473450412155310601125918),(408,986399382491603098),(409,93695994163116321102151711),(410,1080984316354281584),(412,8855256894083166822423),(417,3894532165485191297845280232661024),(418,23021416385294900060815467984345680526790976036896),(419,614090802119094960404421672990),(420,1135044008986247280),(422,102816485367922),(423,99517816004722),(424,9150422813659485626426),(425,100617327632498),(426,1017931725836279922),(427,837769598330101906),(428,284753715345052498620269723679),(429,2656650920880624451590),(430,7018189138991282721664266175774751),(431,136902688039065),(433,1135030811692597272),(434,12483412054),(435,7018270861774328734662755027959839),(437,39881261899397687975279984808846163999),(439,123709890977992),(440,1135043457620263026),(441,1121528810581639282),(442,8043744285425212391538),(444,306284372701349540659086563992056210128922),(445,118209715224690),(446,616562451916671906465533198450),(447,139104395649138),(448,2535600816705940878208092799950874),(449,139103389253832),(450,124258908258418),(451,206724829847640),(453,299616248522718419313334919194),(454,37783396492986989851140125),(455,15101075613),(457,792358098851404515620589936672),(460,76473450484243144698560669),(461,113647624244424871515144248),(462,14429634674),(463,6369300612286909530330409959120922),(464,1013429773462618136),(465,14429511794),(469,139104932511858),(473,123708481183889),(474,57123921881760154756759566),(475,1013415479542808604),(476,1013415473569824792),(477,13651113095329869389874),(478,106115086336030),(482,2028399433919380983149711151349784),(485,98967590600871),(486,139104932995265),(487,9150449853955188408377),(497,9187523489386238115992),(501,13557440685),(502,6490995069910590485377454237941792),(508,9150404799260976144438),(512,16712106225),(520,120410080518298),(524,856729466342246424166632407071),(530,8855419042361449373723),(534,1008911871862104089),(535,37781108803955435071840278),(540,1139547058120007795),(544,7084401006901038776476),(546,12654984380961251581974),(547,1117015863091470423),(561,309519768837001462063827255318),(567,106108710928407),(569,27808651527870649867649046),(570,26297162157928485549760526),(572,614090801749844775826272550943),(574,160949132097927575430135726094),(577,1085466478256726191),(579,76473265746556739791331473),(581,1121528810447405224),(584,136905372270706),(585,626446022704158281875865084041),(587,179225227747334),(588,8458391237142673787398800298926106),(590,284755831075917288663582760974),(593,76170591763467142023053466),(595,8080624211638605840415),(606,309521584070576445756839034909),(608,118210990227606),(611,181425459003467),(613,14698602701),(615,3579439765654531617179110517549393493321203744),(627,124259512303790),(632,1008911880251637793),(633,284753715345052498620337020950),(634,136905372475545),(635,1008911880251703329),(643,15100780689),(654,16712081613),(656,83566574952471),(659,14698045554),(660,120410819158130),(662,117112149532786),(665,120410684416114),(667,8080637785666051260531),(672,284753715308100461477128036381),(676,16980517033),(677,96716463893623736394522639),(678,74962256302711064495333524),(695,8855446079355061403737),(708,9298167939323516395550),(710,72846488039983529633185824),(716,1425521),(722,810742502202261534),(740,131956428505135),(750,1135039062661112010),(753,12618009843414642122777),(762,8338712034522963239050),(764,16711958729),(766,1794263),(773,123709823328401),(775,3186787),(776,1859698),(777,1666451723256750181),(779,33853944681719847509622818),(787,517286689366230118061172669833153459150879),(801,1008905284121591904),(802,16712081577),(804,1117024664621220008),(806,16174669993),(808,12987052816778924843040),(811,124258572689581),(823,9150593986729276547159),(825,1135039063399170220),(827,26307592238),(832,1139531116678127770),(841,4584356940863936239962730404036722),(847,26296202859679909463449626),(849,14697521179),(850,12765583798204147130397),(852,134155586650226),(857,16175087821),(858,124258371403944),(863,3342435),(865,136905641074802),(866,1121520565586559090),(875,8265123232005697019962),(876,1135030266030686301),(877,1135044011469987955),(894,215421213946507966182341214239),(897,136905372278929),(900,136905372328081),(906,13651153631026661179442),(909,14315123789751604543522),(912,41210936098294595000270728518506381343),(913,15089887040847405711394),(914,3449143),(916,3514655),(917,3547451),(918,37782916774058281973399612),(919,14499591230488700059682),(920,3318025),(921,837768498281513018),(924,94905288935630121780789279),(926,9150449851753615007760),(929,136905372475567),(930,1135044011469906035),(936,9150593972441799458873),(937,3547423),(938,14647165183078376472610),(941,26576027694),(942,3187043),(943,120960977199243),(944,1116992773347090489),(947,1558366973212639306),(948,19647221500728248306376718),(951,215),(952,3383607),(953,132506319282349),(954,105563720744993),(957,139104932503705),(958,309521584070549424160954171448),(962,3547447),(963,16980222122),(965,3416379),(970,9150404784419448447030),(976,3547457),(977,3219811),(981,3252579),(986,132505849667754),(989,711649014735487006),(993,15839084658),(995,3383639),(997,284755528881373903497283764246),(998,3514711),(1000,9150296712870456139806),(1001,12618469225971206258775),(1004,16712081644),(1006,225331384312115152915699851293),(1007,1080944184179867760),(1011,3514721),(1014,1116972981198831736),(1016,842271545871089778),(1019,1067473522573025395),(1024,1017933926604423282),(1026,8855301948774091194429),(1027,11585118278274758623261),(1028,792356585258722879859044245536),(1029,3416435),(1030,3449203),(1033,990463861641951598581708914770),(1035,139104059367485),(1038,16711491737),(1039,36574286124867380446691360),(1040,11806208973589243494429),(1043,299616249482075199291347124249),(1046,12618009843415447429145),(1047,1950094376806252576),(1049,596758430023459518457370312736),(1051,37783211921946417352228890),(1054,1135044010866090099),(1055,16980517040),(1056,1008906379672862737),(1061,139104664559841),(1072,9335169523761758765171),(1082,15570878578),(1086,27808651527870649867649038),(1097,124259646742642),(1101,9298140884736309698590),(1102,1117015867252736089),(1113,124259109585010),(1116,57128644878783260614418486),(1119,819735405792378934),(1125,1540340479806816278),(1128,981864992377716826),(1129,1008886590141939808),(1132,136903627710578),(1133,42041297796418856933272514776873041942),(1139,819734304602726454),(1140,136905372319858),(1142,36574286124867380379582496),(1143,309514329630174497402702397472),(1144,7084369466306188484638),(1148,119861197480051),(1149,1761355),(1150,9298239962829606625341),(1160,8117553798412569755763),(1175,986399381619105906),(1181,1121530462801936498),(1193,8855148803294063091727),(1197,124259243835566),(1214,9298239943588489093232),(1215,1139534962686836850),(1220,8338874179505261527154),(1223,1139534963089514610),(1226,3383583),(1228,1121520564311597170),(1230,11437373169657520209951),(1232,10551947470165694996502),(1233,8338910223695174844530),(1234,13557424273),(1236,3449209),(1237,3088705),(1238,284754017687187866718277197846),(1239,7505105637502890508614596360028190),(1242,13557383282),(1244,2892063),(1245,68311614263863674535338006),(1247,3383611),(1248,136900943093874),(1249,8855419025868774957083),(1250,777520038599202472565867233302),(1251,14765744338),(1252,1654855),(1253,1761482),(1254,837771247731761298),(1258,1679502),(1259,1117015862554853489),(1260,13557407858),(1262,86441553801713007995387935),(1263,37782326473739374294351901),(1264,16376283250),(1268,10551947470165694996494),(1269,86441775180659589822799886),(1270,86742825904327641916506138),(1272,37782289463144991374442527),(1273,11437526296992653131814),(1274,11806479192865622130736),(1275,1080959577744744497),(1277,1950089428668399638),(1278,139104596893867),(1281,1441214007528095776),(1282,725165861937872960),(1283,8154325639884241059904),(1284,16980517096),(1285,123709823656089),(1287,76473708761177622731669619),(1288,19647258394216945615552526),(1291,9150670508343744839794),(1294,9150422813657874776121),(1298,3383643),(1299,29319845736440270149648410),(1300,2842939),(1301,2580767),(1302,37783211917454912755327005),(1305,8043744286519219970071),(1306,2629943),(1307,1445686270402805782),(1308,26297162157928486757777430),(1309,16926990787607296603275286),(1311,3449175),(1312,1044959370579157166),(1314,309521584070549423609117614102),(1315,240186664156269352916145717279),(1316,16624574865262352122691598),(1319,9150593984536427307062),(1320,3416445),(1326,13557424263),(1328,18136064257745605194104854),(1332,74959267578856266007511130),(1333,3416411),(1336,1761422),(1337,9150593972440189042721),(1339,1134992872366907451),(1340,9150449851754554531870),(1341,37782916774043986778521632),(1343,9150666030035837517881),(1344,3689727158897085054986),(1345,96718677800160054364004384),(1350,139102986518701),(1352,16174096433),(1354,3383667),(1355,3039553),(1359,37783211994006760236449824),(1360,37783211921949166198521888),(1365,1139531664151781490),(1366,37783396497499936803749944),(1368,864777999537676319),(1370,450406147259170826),(1371,15570616434),(1373,37783396492986988307562525),(1374,9298275992726473170974),(1375,3088755),(1376,1116976274834137143),(1377,284753715308100463677694885914),(1378,1654985),(1379,15167873163),(1380,14698463374),(1381,1794190),(1382,15167774859),(1383,1121520566325100658),(1385,1666466560019808306),(1387,139104597450972),(1388,1080987066475610142),(1389,73753367191880368671907904),(1390,8043618185727237677083),(1393,139104060407989),(1394,11585073225236054728730),(1396,1646734),(1397,16175169737),(1399,139104597278893),(1400,76472675473257231524511897),(1401,16174620817),(1402,14698561690),(1403,124255954870343),(1404,2804242887868810346502),(1405,1085470326144606353),(1406,14430052502),(1408,86441553801710807428620317),(1412,13557424287),(1413,68312352552513623454531698),(1414,15168102535),(1415,1080987068086222902),(1417,10403078258),(1418,1558357077607989274),(1419,26297162157915291007500302),(1424,856729468851143229779579912251),(1425,1794246),(1426,16712106153),(1427,6715263390866586460175),(1428,1292586425544015904),(1429,542278793642921171429886263318),(1432,113643491624268673533354039),(1435,16926990841650492131688462),(1439,16712081584),(1441,10551803340134145040406),(1446,35063091961364546388115530),(1447,123617277192009961460531234),(1448,139103389311181),(1449,15570755719),(1450,10551929453568162258970),(1453,16926990841650492131721238),(1454,26599578134303431016497166),(1455,26599578080272879938953242),(1456,8707773033831969702026),(1457,132506319249577),(1461,27808651550416138681237526),(1465,1139531116610953331),(1466,15101075609),(1467,284752505349182113926925770781),(1468,15100747921),(1470,132506319397033),(1471,15100797081),(1474,117269494144196338226946082),(1475,777474102996887604790609461278),(1479,3514715),(1484,1008911879848984609),(1485,7859141725703172726934),(1486,16711958697),(1489,1080962878159519856),(1490,136904365760681),(1492,10551929453568162258958),(1496,445875056015392774),(1497,123709823361169),(1498,4464621020978478514208),(1499,72846488039968136470396960),(1500,111829881506892948957519927),(1502,132504775688363),(1506,299616249518986732073845473305),(1510,16980582641),(1514,1666466567536140370),(1516,1499249),(1518,9187500967539676381337),(1519,1851531),(1521,15237528569424879747159),(1524,10552235715936553009183),(1526,12765709898993713274909),(1527,139104395952309),(1530,29319845722916825340444701),(1531,113652309244507547402698824),(1536,37783396492986988307603485),(1537,1666456664415027250),(1538,29319808829428677921341469),(1539,1558357077675171922),(1542,8043645193034236928064),(1545,36574286205931623916429337),(1548,136905372393625),(1550,136904366022857),(1552,1062973769357050028),(1553,132506721984657),(1556,819754099772031030),(1560,1855549574715605080),(1561,13758750865),(1562,132506319544525),(1563,7121289988699447361689),(1564,8782716688776668839248514517295126),(1565,309521584070576447957808676896),(1569,11806208971939439173661),(1570,1819479540909793286),(1571,29319808829438023770046493),(1572,15168250022),(1578,123709823656093),(1579,96718677800186443045756969),(1583,1139535513248047272),(1589,1135039062660710570),(1590,1139543211641249949),(1591,136904768495769),(1592,11806479192865622130720),(1593,1139544860908757149),(1594,11806479192865622065184),(1595,136905372745902),(1597,139102986395821),(1598,1679375),(1599,60149335690997480485543961),(1600,6789199049178161004692),(1601,139102986281117),(1603,16711606441),(1605,1843293),(1607,309521584070535900715809177632),(1609,27506309415048039130251290),(1611,139104395583657),(1612,1116991675178483832),(1614,75264524164654729448087584),(1616,139103389049005),(1619,1008893188419747873),(1622,1679558),(1623,1761485),(1624,614471),(1631,1017924578943811722),(1632,9150296712869919252510),(1633,10551947455322220896270),(1635,1794183),(1637,37782510941170765541007391),(1641,616564261504849560192244039702),(1643,19647258443765338347929626),(1644,2398324453952576544793),(1645,98416425255046),(1647,1017922379652120710),(1649,11806208973588706598929),(1651,1302663),(1652,9298140883638609731611),(1654,68006689561794613394997280),(1655,544759813427198308464242081834),(1656,111829918476942290041921591),(1661,981883686357368922),(1662,15167774855),(1664,4543710409148386094868209466605594),(1668,15168282794),(1669,12617969311018801094687),(1673,106390084357094681826557981),(1677,309521584070549423607439925273),(1678,26296202859679909463449614),(1679,139104395731113),(1680,864790096045736000),(1684,139103388950701),(1685,1080987068354658362),(1686,2129900615736198756450881027457048),(1687,139104395591849),(1689,13288915043),(1690,284752505349182113926925770778),(1692,132506319184045),(1693,1843233),(1694,124806650757288),(1697,8855301933380123099169),(1698,136905372827824),(1701,9150566947541339070491),(1702,9298275991627162722397),(1704,131951998918686),(1705,136904365695145),(1707,124258102984878),(1708,5829855727767865974814),(1711,9150548930945954291766),(1712,299616249518986732075724759071),(1714,131953609588783),(1715,916113412467674390415538610231),(1719,103367622207080622914215958),(1721,16174678185),(1722,16174817449),(1723,1400667868462891030),(1724,11437499272096421175318),(1726,15100797085),(1728,136905372475561),(1730,1017926228211253386),(1732,3039519),(1734,86445058993852977741291542),(1735,7896044219949998620695),(1737,8265123235304366096417),(1738,8043649714780571410522),(1740,11437373169657520111647),(1743,94911671369464737698267180),(1744,41875103893079899000691297442077204512),(1745,1932094823784398922),(1746,11585046203638290464813),(1747,16712081592),(1751,74962293128634769458602077),(1752,284753715345052498618726211606),(1753,9298140900131283918875),(1754,10551749296938616569873),(1758,708167595791243854139286085654),(1760,123617129618052973334986786),(1764,1794063),(1765,837769598262911122),(1767,1187975),(1769,5111781306086415294320222111416352),(1770,14765744275),(1773,623996740063539188497021026335),(1775,86446239720617418101612566),(1778,8855401009271242760281),(1782,14362001441),(1783,7896044216647773003834),(1784,12765664862997775466522),(1790,15100780697),(1791,16174882992),(1793,139104932823221),(1798,14429659271),(1800,14697603155),(1801,9150666047630171045977),(1802,9150593984536695742522),(1803,981871590654828571),(1804,9335137963375833579550),(1805,1135039057291722886),(1809,1187979),(1813,5239285192883954139162),(1814,1139531116342124698),(1821,1499182),(1822,2535600816706162261670369016897568),(1824,132506990493897),(1827,1302574),(1832,14698004615),(1833,8892393604103221469322),(1836,1302667),(1837,1117024659654721674),(1841,123709823377561),(1842,12765561280206010277919),(1843,27808651527885493341773846),(1847,284753715308032908034016804895),(1848,68311614263863674467983382),(1849,55312968343251016309014559),(1852,8892312527214696603738),(1853,1581102),(1854,75264524651112766155096154),(1856,15200680130468276559932),(1858,1008911880251736097),(1863,96723215973969593341706272),(1872,12987070831177367224352),(1877,6789108968389319221393),(1879,10551803340134145040398),(1882,108863530737809),(1883,7084369463005371957271),(1887,131952066560054),(1889,1531950),(1890,139103321710749),(1892,27506087995559712257204238),(1893,12765664863547799822362)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43c091839d01a9 0xf0c0fa82028787 0x5120fac3b102fe 0x59c0b0803f01d2) (w 0x72c09e8d9281d3 0x51612e8600827b 0x1dbc06a420395d6 0xf4641788108793)) (q (w 0x101c6978697060a 0x1c3c1eac3990d5e 0x34c2d986d715ae 0x230448b891f1c2a) (w 0x35428b860d0cc6 0x21f440b89ec87af 0x17c21edc17f13d2 0x3dc387855713aa))) (q (q (w 0xbb466b8407058a 0x198c1ed808905d2 0x32021eec17f0002 0x156c1cc8d2f0526) (w 0x2b6c606810f10c2 0x15fc0698db10b66 0x24cc49e832310ce 0x145c1eb83dd118a)) (q (w 0x115c507876f01aa 0x1f4c27d42938cc6 0x3b243a784c5147e 0x3ad2191c51713d2) (w 0x282441f80a50c46 0xf7e3048457141e 0x37f46c642938526 0xc744ca8e1506a2)))) (q (q (q (w 0xc4409187990f3a 0x35448b892911fe 0x16cc6418880863b 0xc6c0698c471852) (w 0x8e41a08909149e 0x1d6c3d5825f057a 0x145c33c82e1192e 0x24f42bf81ea8473)) (q (w 0x8e41ee89011266 0xc7410185170ede 0xa4c331876f01aa 0xd041d88d008407) (w 0x38aa11cca4f0afe 0x8e4149c3230112 0xc6e28b817f0396 0x33a18ec57f06b1))) (q (q (w 0x354460891f1c2a 0x28746c78a4486a3 0x220c1a88dfd10ca 0x1dbc06a8517145a) (w 0x24ac49486b10396 0x264a1a8c203122e 0xa4a1eec93d1ce6 0xf9628b817f0afe)) (q (w 0x37f403282c31c75 0x39cc4bb887916f2 0xeda161c17f0396 0x24cc49f8867071a) (w 0x145c41383e50586 0xf740bf876f01aa 0xd92161c20306a2 0x27a44ee83658112))))) (q (q (q (q (w 0x244c1cf87910e52 0xec434f439f82fe 0xc6c1bc89150682 0x24fa18dc51702fe) (w 0x35418d890105aa 0xb0c1a8839f0ede 0xa416942038406 0xb561a7897e8587)) (q (w 0x136458589d90215 0x21d218dc6110012 0x22cc0f0849b0c76 0x1dbc18d8a1706a6) (w 0x18445b18b0d0d66 0x247c70a8ea08637 0xd4e08a886686a3 0x7621bcc2030635))) (q (q (w 0x24521dbc28100ca 0x35ca0fac99303ea 0x22cc01383750906 0xc0424d81e10a5a) (w 0xacc50b86b31a72 0x1dbc180c61104e2 0xde40e5845d0406 0x2ec09481e68407)) (q (w 0x13fc5f7886d03c2 0x23441d383c1195a 0x2edc3118e791b9e 0x20fc0528e2315d6) (w 0x198c4b489311412 0x283c1ef80bb8cde 0x80c3b780d508ae 0x26ac37141e786fe)))) (q (q (q (w 0x1a1c182863518ea 0x1b8a1bcc6b10d1a 0x1e844d48c751522 0x197437d88351062) (w 0xde6358840f06f2 0x25a43b780d50cde 0x27b46da437f923a 0x8845bc8281109a)) (q (w 0xde42c3860910da 0x25a43b780d506fe 0x115c000891d081e 0x24c40f3831b12d6) (w 0xe840e641e78406 0x7ac06a866f0b0e 0x25a4498891d0ede 0x7ae10181e7120e))) (q (q (w 0xb0c555864d19f5 0x11743b780d5039a 0x24c448e81cb0186 0x8860f5820303ce) (w 0x28cc06d80d712bd 0x8844b5876f01aa 0x25a40f3890703d6 0x233c4b0891d1262)) (q (w 0xe6450740db8406 0x2bcc00381e78cc6 0x9fc0f5c1e50c12 0x36c0e58ab108ae) (w 0x3c46fe88648407 0x28942df8eca8443 0x4c4556881b042a 0x199c197868b0c6a)))))) (q (q (q (q (q (w 0xe9c1e3800d0572 0x19e42c1857902c2 0x582006c1290d62 0x2c52094c0fd0252) (w 0x125440d84fb144a 0x4a41d3877d0dce 0x388c12b80fd001a 0x37b428b8dcf03ca)) (q (w 0x1ac427b829f0ede 0x3fc2078a7301fe 0x80c110817f0c12 0x2ac409e81e503e2) (w 0x3606d827f0396 0x34b2094c45703d5 0x1cac37386e3046e 0x1f6c40d882b067e))) (q (q (w 0x15fc7658be3041a 0x145c21689330b72 0x24d4462876f1bda 0x16cc5e241318d62) (w 0x4c46fe860710ce 0x245c49e8129127e 0x37b40f2800d030a 0x72c558813d0ede)) (q (w 0x3606d827f0712 0x1c5558c6d0c85 0x4a60f2860915e6 0x3482006c00d0635) (w 0x2bcc0038aab18da 0x190a098c1e50c12 0x1824579800717de 0x72c55881e50206)))) (q (q (q (w 0xe02081c0db03f2 0x29cc07f81a9081e 0x1dbc6f681cb01e2 0x16cc6b041eb83f2) (w 0x181c14a88650407 0x7c408181eb16f2 0x4f43b78ded03ca 0x3403381cb1562)) (q (w 0x125458b410381b6 0x131427e84fb0112 0x245c49e804f1be2 0x4f428b8103030a) (w 0x37b400680670246 0xb62081c0db0ede 0x9bc44988b3069e 0x337c65f8b1301fa))) (q (q (w 0x18441808e23142e 0x79427b81eb9b9e 0x7e43ba81290ede 0x2ac408180d7001a) (w 0x7aa094c0db0396 0x35c27b81290262 0x2ac400681030eea 0x72c06d81e50ede)) (q (w 0x36e3b78e14801b 0x40e0068bd91249 0xc8a094cbd91315 0x1dbc098c0d51c26) (w 0x214c22b8001011e 0x143c47d85a083d7 0x1d34250857514d6 0x2644f481310276))))) (q (q (q (q (w 0xa2204cc17f0112 0x12c42578a6b077e 0x10246f88c930496 0x1240b1812b0816) (w 0x16dc08d8cd715f2 0xbbc04880930b6a 0x34c6d882e905da 0x35470981310a2e)) (q (w 0x115c000809914e2 0x25c446a897903d6 0x15fc1e4409982fe 0x4a45ec80988257) (w 0x259204cc103001a 0x3404c812997b2 0xf040dc82b48133 0x40ff89f7011e))) (q (q (w 0x5fc0e5885308ae 0x2f6409c80791316 0x4a400680990206 0xc543aa4079801a) (w 0x224429823d0eb6 0xdac20584090142 0x262c53f81550002 0x23544bc842508f2)) (q (w 0x1e4006890f124a 0x24a41e78bb48133 0x4644d0410381b6 0x3e4408875313d2) (w 0x8f208cc3410e36 0x4641d6869f06ca 0xc640d7840b0812 0xca208cc34102fe)))) (q (q (q (w 0x145c1ac82bd0c1e 0x244c1a0897501aa 0x215c0508a710253 0x244c1cf86f50232) (w 0x19d4000898111ba 0x4c603c80990206 0xf2209cc2fd0ea1 0x210c427813b8452)) (q (w 0x35409188408373 0x2244ca89a114e2 0xc64235823d0f32 0x40c0bf81390372) (w 0x293c28b8e2a8273 0x5fc1d88a7101aa 0x35411c8bb48373 0x4e405081b914e2))) (q (q (w 0x4081817f0262 0x1e40e580990cea 0x257c09d89068263 0x34098896912ca) (w 0x260408c413180f2 0x4e6489892911ba 0x2de4164852116b5 0xd0437a813910ae)) (q (w 0x24a4489839f02fe 0x842c1835a8273 0x342c0be81790ad2 0x145c5aa81231b32) (w 0x1dc43e3876f01aa 0xc642358799132a 0x16cc5d941b99182 0x48c1638b6b0502))))))) (q (q (q (q (q (q (w 0x131424a80d50a2e 0x2844d284ff14e2 0x19d400081b9108a 0x26409c88ff079e) (w 0x2be20dcc0790262 0x26846f885c10236 0x1e6c4ca8a250076 0x338c046808b0f32)) (q (w 0x220406a840d0ed2 0x22f405983190ede 0x5fc09c83b10e7a 0x170457c41398cea) (w 0x46c512803b1be2 0x23404587990f36 0x10343b48c4303b2 0x2cc42188810632))) (q (q (w 0x35469a817f117a 0x5fc33a81390ede 0xb1c5bc83f8811b 0x35424a85171c56) (w 0x40508a7109fe 0x6e40bf808d0cea 0x23609880790132 0x1dbc3b88a331af1)) (q (w 0x259418c846b0f32 0x141c0e64099920e 0x21340508a7101aa 0xec433a80010132) (w 0x24744b48965120e 0x3403c8131011a 0x2365ec897080f3 0x232c280409983f2)))) (q (q (q (w 0x426287cd0142 0x35e433a85a10f06 0x19c3a88123009e 0x6a44b885170132) (w 0x3c45398d9309e2 0x7e46f6800d0396 0x21ca04cc0790ede 0x1e208dcd4316f2)) (q (w 0x7ea03cc0991a76 0x277434f874d0dc2 0xd043b780d506b2 0x61449880bd1202) (w 0x341574099922e 0x269427840bd80f2 0x37c400084c50c12 0x2f4033804f0cea))) (q (q (w 0x2640f2876f1bda 0x61448b893d1272 0x340e580791262 0x2c345ef87de809f) (w 0x2f6421280450c22 0x249203cc04f001a 0x35c03c800d0206 0xe747094099809e)) (q (w 0x26241e1802d03da 0x1144b8890f14fe 0x35c03c800d1316 0x2640bf804f0c22) (w 0x8742498166817b 0x10340fa81ab01fa 0x1d841d38b13081e 0x87407483848207))))) (q (q (q (q (w 0xfcc0d5833b01fa 0x3544eb810300ba 0x72c1d38761020a 0x1e2c06b897502fe) (w 0xacc3f689a10e9a 0xf0c33a800104e2 0x2f404c80791226 0x78202ec04f0c22)) (q (w 0x312445988571866 0x11ac130833b0632 0x402e8a3b16b6 0x26844ca86750f32) (w 0x1e430889130786 0x2f404c817f009e 0x142c050873c80bb 0x2202081c9a100ee))) (q (q (w 0x239c3418c051d56 0x3545278103021e 0x1d843a888bf020a 0x1e406b83a70762) (w 0x9c402e80bd0132 0x41602786110566 0xe6a098ca4f1769 0x1d3c19d8ab71352)) (q (w 0x28ec4ee869f04c2 0x5fc30881310786 0x4142cc413181aa 0x2f402e876f0262) (w 0x1e402780d70132 0x35c09d895e80bb 0x174483896912ca 0x176027800d00f2)))) (q (q (q (w 0x7b203cc00d055e 0x19d42bf80010206 0xf0c499876f01aa 0x245c498804f01ae) (w 0x24040068939127a 0x153202ec05d00f2 0x184455b8c49036a 0x1ce0398d8480f3)) (q (w 0x13c00680d70119 0xdd2046c05d03f2 0x2663088d2905aa 0xfd4189833d00a9) (w 0x103c62b89f50e72 0x1e640ea809901fe 0x1dfc3b887290f16 0x9841348d990f06))) (q (q (w 0x9c4159807904ae 0x1d4433a80011866 0x13c44b881a912da 0x13dc0788a731b26) (w 0x79400680d70c22 0x7e402781cb0eea 0x37b404680670246 0x6da02ac05d0ede)) (q (w 0xbec57487c305ee 0x28403c82690132 0x39400080fd1866 0x13dc27889330cea) (w 0x1dd40f280d70c22 0x3449c804f0396 0x3602e876f00aa 0x1c426a86631ca5)))))) (q (q (q (q (q (w 0xe9419d8dda809f 0x126c3148231057e 0xe427d80fb0fda 0x115c273804f09aa) (w 0x14056403980e2 0x2a40b48acb0a6e 0x1c426a81cb10ae 0x31fc43b40558002)) (q (w 0xe456584fb113a 0x25d426a845700aa 0x264c20785fd01aa 0x225201cc929009e) (w 0x22424d8eaf057e 0x265456584fb01f6 0xe41d38c710f32 0x1354494804f1326))) (q (q (w 0xafc0328c3a8073 0x3ea02ac0fb0b66 0xba4000405d857e 0x2fd413981d108ae) (w 0x225c0d1816b0b66 0x24ac470898500ba 0x13c06a857f00aa 0x2b1403881cb0bfa)) (q (w 0xbb4153407989aa 0x68c0b585b3106e 0x247c20781cb111a 0x115c000805d0d62) (w 0x2b14027807912ee 0x3403884d50072 0x1e633a89248073 0x19d40388cc70669)))) (q (q (q (w 0x3401c84570002 0x6b402e88948073 0x17f41a080d50246 0xe4494891312ea) (w 0x23600684d5158a 0x534595874f17d1 0x23fc2fe80d50246 0x3ea04cc4d501b6)) (q (w 0x5a434f40a1851e 0x245419883410762 0x2452054c40f00ca 0x2a42bf8c3b045e) (w 0x2b62d980fa8153 0x17f405080d50152 0x135456280390132 0x118a046c08d001a))) (q (q (w 0x28406a89770246 0x247c48487510bfa 0x3426a8ac5011a 0x149c11f40398072) (w 0x18444da84e704e2 0x3426a80710072 0x24fc2bf80548073 0x17f4562804f01aa)) (q (w 0x24cc49e82af09aa 0x2d7a046c039001a 0x48c59581691392 0x24042fe80d50afe) (w 0xe4499893d011a 0x13f2046c00d09aa 0xe426a808d005e 0x37f444a402f801a))))) (q (q (q (q (w 0x84c14b403990ee 0x23630885cf0bba 0x20042948b130095 0x2b141b740998c22) (w 0x34070802e8153 0x1354562805c805f 0xb401f81c4817b 0xafc4e3830f1222)) (q (w 0x79400684d5158a 0x13c474284f70ede 0xc3a01fc1cb005e 0x139c5628a5d057e) (w 0x3a1401f861109aa 0xfe017800d0396 0x3401f82cd0445 0xcca006c02f0396))) (q (q (w 0x1dc41288049188a 0x11a40d7879902f6 0x1b5c2cf402f8682 0x1c6a01fc91d0502) (w 0x3f60bf806312c2 0x1ce2031c0630e35 0x26fc5128a510c4e 0x40e20787990f36)) (q (w 0x2a7a082c5d501a1 0x2b432841318cba 0x4e672080a0815b 0x1e6c66180b119c5) (w 0x10342dd803b04e6 0x242c45e88431102 0x135433181388077 0x73c0b48b2a8163)))) (q (q (q (w 0x4ee6e48ba88273 0x12420b3c1e50619 0x1b340f0416b8c8a 0x101c179880482f7) (w 0xeb418b846a835f 0x6de0ee815a836b 0x35120dcc74503c1 0x103c1d386af0262)) (q (w 0x24546d3840102a6 0x9842878cd28263 0x2bf4318856d021e 0x11020a9c63f093e) (w 0x157433586f10366 0x1b3417a86810a46 0x6ce14781e10562 0xaaa0e2cb51183a))) (q (q (w 0x1a6434e86af0a1e 0x5dc04a41cd8c1a 0x105407e405380a6 0x3f613683ca812b) (w 0xb3a09cc9b90271 0x143c00f4177889a 0xcc457a87b70952 0x4840b481dd1102)) (q (w 0x1f1c0e981d11d5e 0x2b43f587e10ea6 0x244c45e80d509aa 0x37242fb844b149e) (w 0x138c0758c44803f 0x17fc28984ab0042 0x4865ae83870ace 0x7465ae8e110bfd)))))))) (q (q (q (q (q (q (q (w 0x18341fb86a30d39 0x74e00084e705d6 0x202c3928333089a 0x2ea43a6874f0f16) (w 0x372400f834101aa 0x135405489c6803f 0x1d3c51f85650a1e 0x25c1fc88811686)) (q (w 0x112c4848b7500d2 0x104c39740698396 0x63c3b18ae5111a 0x842d8826702d2) (w 0x48c5ae85670a1e 0x8d451f874d0f16 0x1d3c392833304f6 0x25b41a08d1d1752))) (q (q (w 0x18340d085b08043 0x135434d86990a1e 0x234c37080208343 0x34741b6807112ea) (w 0xc3c0d080a90682 0xccc0e982e114ba 0x1d3c3c5880b0e4a 0x13541a08ba90e9a)) (q (w 0x35400f80691b92 0x15fc09c401f82ee 0x68a010c4d5015a 0x8448f80a918aa) (w 0x48c03881cb09aa 0x24a406a844b11fe 0xfda00fc5fd003e 0x99425584e3036e)))) (q (q (q (w 0xccc2b3865105d6 0x1e2c3928a3f0fc2 0x1d343a789950a26 0xd040918ba916ba) (w 0x9ec09040698afe 0x1c9451f87e10666 0x2cdc3a789951352 0x4861a081231752)) (q (w 0x6400d8d77072d 0x18ec5be820a8037 0x19d42378db08273 0x112c527890f120e) (w 0xc744c541b78bee 0x14c5aa41d392ca 0x22400d88cf00ee 0xd04091812106b2))) (q (q (w 0x19bc2bf81288037 0x6dc0e986750036 0x6e2fb844b01aa 0x1a644b586b112d1) (w 0x7c3b7801a80a7 0x6c02089248037 0x112c020890e8037 0x2b340b285f48243)) (q (w 0x1dc1d3802d10e6 0x2d54064804b008e 0x262c02289791c26 0x19d421289650e42) (w 0x17dc0e580010c22 0xe12064c0d50246 0x2ca2094c02d19b6 0x5962fb8ddf0db2))))) (q (q (q (q (w 0x21b400a84951ce1 0x352c0bf88cf12c2 0x113406440158246 0x6c00f844b0242) (w 0x145c149401b8ede 0x23fc527890715ba 0x32606a85f70896 0x1f3427f84950519)) (q (w 0x22417783970f06 0x233c4b0896900d2 0xd0409181cb06b2 0x347c6d78d3c80d3) (w 0xd1473380c3141e 0x1a4337857f0a2e 0x72c225844d0002 0x6c06481230bee))) (q (q (w 0x182034c0d5003e 0x35d427f87330936 0x30c5ae85b30112 0x43428b87cb0876) (w 0x1a448e80db02ae 0x112c06a80c90246 0x6c2fb801f0396 0x9c0a140618ede)) (q (w 0x16e4513868d0a1e 0x18440ed805b122a 0x17dc52780610036 0x112c00f8add120e) (w 0x2c4c0e14027889a 0x16e225846d139a 0xb601680e70095 0x87c084805b02c1)))) (q (q (q (w 0x16e30888931166 0x1dc24a8cfd19bd 0x16c00a8b5516be 0x76c091801f02ca) (w 0x1acc0f088b3005a 0x184308801b0052 0x16c6e940158896 0xb400a857f088e)) (q (w 0xa40f088b30676 0x112c30881db0d66 0x18400d85f70396 0x5606a8027089a) (w 0x9e02d802d1165 0x1acc014886503c2 0x24744948611008e 0x112c2fb815701b6))) (q (q (w 0x35400a88ff0246 0x6c00f81cb0896 0x112c1bd401580c2 0x1840e480148037) (w 0x11e17683f6802b 0x21cc06a82031415 0x24944c581510ede 0x25c4487842512ca)) (q (w 0x19d400a801f0896 0x2f14431405b8002 0x182406a85b3045a 0x241c56e876f0c02) (w 0x18622589131212 0x257c217838f1115 0x25da034c34112d6 0x18045728cf10dee)))))) (q (q (q (q (q (w 0x1d342d9878b1016 0x5fc28b89dd1cce 0x36f2034c12300d2 0x1abc19b86991b12) (w 0x183462f870b107e 0x1a43318d1f141e 0x1841a080010246 0xf2400f801500b6)) (q (w 0x37f45bc8da080d3 0x145c49580f310ca 0x9745f74077923a 0x30c331873315d6) (w 0x1dbc6ba80d500ee 0x1840348929123e 0x5400f81cb00b6 0x19d40ba405b8002))) (q (q (w 0x2422034c00100c3 0xcec4e2407781ae 0x1d3c459878b0e4a 0x268401481e10e9a) (w 0x257c0d4891f0d66 0x1dc30880d70786 0x112c000805b00d2 0x562268015003e)) (q (w 0x139c0718cc70485 0x7e03880010cea 0x12644c64029889a 0x145c0a7874d1cce) (w 0x24941e4812313ba 0x25c4487842512ca 0xa422680010cea 0xc0c12f405b8896)))) (q (q (q (w 0x322c73340c9895a 0x1dbc06a81230a2e 0x19d44878965124a 0x16c014844b0002) (w 0x1b6c4e34029889a 0x53c48a405b853a 0xfc2073c909120e 0x25ac35b83f7012a)) (q (w 0x8d4175826504c6 0xd041998bb90d32 0x1e2c405872501ce 0x9f46de874d0e9e) (w 0x72c22580d518de 0x43204acc23079a 0x31bc48f8def04fa 0x18343b780d5012a))) (q (q (w 0x4fc02d8001006e 0xf340e5844b0e86 0x540148d810c72 0xc428c8e668053) (w 0x259406a83c30b72 0x243c492898d084a 0x1a433a83090036 0x112c000861101ae)) (q (w 0x113400a802902ee 0x1d0c22583728037 0x5600a801b0052 0x1f7c001809d1ca1) (w 0x34ec33a80e312e2 0x6e000801500e2 0x48c58b82ef1471 0xc63c283328053))))) (q (q (q (q (w 0x2ee424e881105de 0xa424a8d570c1a 0x47c21289650a2e 0x1dbc6f68675124a) (w 0x4225801500ce 0x170c4ef401b8036 0x22444c68517012b 0x177c02f40e792ca)) (q (w 0x6e226801a80bf 0x42661186231645 0x5a404782eb1491 0xcc442786b119de) (w 0x3c18580df057e 0x28402d8109194e 0x72c26a84e7158a 0xd043b78ded0246))) (q (q (w 0x54000844b00ce 0x11c0ea40a18036 0x1e0c3bf87290f16 0xbbc1da8476808f) (w 0x35e419983a705d6 0x30dc0a040df808e 0x5fc0d48cfb1b2a 0x37a090c1e50396)) (q (w 0x1dbc6f6812303ca 0x37e22580670682 0x199c06f81210501 0x457983370d1a) (w 0x37e05080150036 0x127424a82611a65 0x11c04780290666 0x257c0d4884f0a2e)))) (q (q (q (w 0x1dbc6f68123001e 0x5422580670682 0x113406f80a10002 0x28627a8e148053) (w 0x24ac5f186b11861 0x1fc31a891d1252 0x308c05e8b3f107e 0x211419b80a115e6)) (q (w 0x247c0de812f03ee 0x37b40f281cb0052 0x6e00d80150ede 0x442014cdfd1115) (w 0x5203fc2eb05de 0x6e00d80a19a76 0x13e466f40df82ee 0x112c0134111813a))) (q (q (w 0x44457440278c22 0x1cc71181e1197e 0x27341bb80e880e7 0x1144d183570096) (w 0x7cc0018873084a 0x430880690cea 0x1dbc0f281cb0896 0x37c226801b002a)) (q (w 0x11630881388007 0x184404c8c3503c1 0xa04013814080d3 0x1a40e5817f0352) (w 0x11430886b303c2 0x112c001801b002a 0x11c03f839681bf 0x784459833b01be))))))) (q (q (q (q (q (q (w 0x37b403381230d66 0x11430880010ede 0x112c00d8003002a 0x9c0394003889a) (w 0x211400d86110896 0x247c0de812f03ee 0x113400180150396 0x14cc04686068007)) (q (w 0x2840014015852e 0x6e2538af48007 0x9e0928bb11771 0x11e48e83511255) (w 0x2c4039c0030015 0x2a540d0407f889e 0x2b43f587e10e56 0x16c06a88b5157a))) (q (q (w 0x1cc45083410bfa 0x22ac00180330006 0x1fe227807f0006 0x34a046c6630465) (w 0x317c06a81270afe 0x22640468d1f0ede 0x22d433188a91156 0x30c0198003079a)) (q (w 0x33a046c00300e6 0x1dbc06a80a18afe 0x37e00188a91132 0x3540698c6f1ab1) (w 0x37c45a876f0c72 0x2c45b88a91132 0x2342c480330006 0x113c00188ab00fe)))) (q (q (q (w 0x2e001844b077a 0x240ce84db0a6d 0xd045dc805280ff 0x23629780ec80a7) (w 0x16bc2878c03158d 0x2343dd84db0b56 0xc3c562828e811b 0x1ce227807281bf)) (q (w 0x232074cb090001 0x7f44b5408d9c1a 0x1c40d140ed90f2 0x44626a80a909aa) (w 0xada090c2a90001 0xb8422e412f85c2 0x50617f80008273 0x20a1c31f0001))) (q (q (w 0x269400041518cae 0xde170803682af 0x31da0b0cc330001 0xb8466f416585c2) (w 0x5de1708c2082eb 0x139a0cec9c10001 0xb840ed41a185c2 0x6de61c80008347)) (q (w 0x20decd530001 0xacc00041c39a52 0x72e170895a8393 0x1a4a052c2e10149) (w 0xb846c241d385c2 0x76e1708a4083b3 0x20eec2e104b5 0x1c2400041eb84e2))))) (q (q (q (q (w 0x7ce17088e883db 0x82a0c3c1870001 0xb845b041f585c2 0x10e021800083ef) (w 0x21a0fdc2c10001 0x325c000408785c2 0x7fe17082ce83fb 0x79a05dc2e10175)) (q (w 0xb8400f41e785c2 0x1161708044803f 0x2101ca5d0001 0x1dbc6f640018262) (w 0x82e55e8cf08263 0x1692084c1090341 0x198c68f800715c6 0x2c21c80411162))) (q (q (w 0x1b8a020c0030066 0x42431a89af157e 0x19d400788b11846 0x15fc02088b7157a) (w 0x39ec0058131116a 0xcc45083411156 0x5ec37840418006 0x18e461141098c7e)) (q (w 0x10433a800f1162 0xc4558e7b0016 0x2ee4308400b889e 0xc1de400f8c1a) (w 0x132005c00b0896 0x8362c080418ede 0x2982109c0e10015 0x212c07b421d84c2)))) (q (q (q (w 0x347c2d28435043f 0x1cc00580030186 0x88e304800a8443 0x21ec60082131151) (w 0x88445b8223044e 0xc45a88a10016 0x4fc22780030066 0xc1de800b00e6)) (q (w 0x60c12540038896 0x2a840d281308017 0x22dc20788a90b12 0x60e0538aca80e7) (w 0x1e7c36c87e70159 0x225c53b8821045e 0x37240c242138762 0x228c0018b551752))) (q (q (w 0xc09c42218006 0x88672382208447 0x2282113ce471145 0x8d403142299c8e) (w 0x2ea41998b550032 0x331c2ee830e80c7 0x5f455a422d89aa 0x8c632584fc845f)) (q (w 0x36920a3c3af028d 0x24c210ac215137e 0x1ce20a7c933029e 0x1cb2119c9dd1456) (w 0x196c32a84c50cba 0x228c091814e846b 0x1bcc3688e7c846f 0xe9c11981b90de2)))))) (q (q (q (q (q (w 0x6e61a0812308c6 0x21946f78117034d 0x69e48f8389009a 0x1f3c1d7811713f5) (w 0x1f2a076c0ed10f2 0x391c27842398b02 0x24c409189ac847b 0x101c07b423f9146)) (q (w 0xebc08b84628497 0x119c51a899c84a3 0x98e091842e84b7 0x13544e582210099) (w 0x15fc1a342218712 0x13472388b51156 0x1dbc0018389001a 0x1354101810484cf))) (q (q (w 0x330413e88da820b 0x22d402685e91bfa 0x82c54b8a8284d3 0x22a428b8269116e) (w 0x22d41c4804d020a 0x385c1c5887a84d3 0x228445182690222 0xc00688b511e2)) (q (w 0x99e1c4876f04ce 0x99a134c0a9061d 0x11146b742679c8e 0x2e605c8dd484db) (w 0x1ce45a8abd00e5 0x2bc4249829b018d 0x2ba41698e2b02d2 0x2e4454851700e6)))) (q (q (q (w 0x22ac2bf80e504ea 0x79427884f71d0a 0x22d447882670262 0x3445188a10712) (w 0x203405540c78006 0x22dc105840f034a 0x4144548167116a 0xe2445a88f10262)) (q (w 0x228406387751146 0x391c1338003001a 0x2de406c8e628157 0x1dbc419804c818f) (w 0x4ac64788b70cc6 0x22841c488b511e2 0x366001800d1146 0x7f4162843d0b49))) (q (q (w 0x16cc04641058186 0x1e6455087d1152a 0x1cc541840f191e 0x23c408288b7157a) (w 0xd044518389116a 0x198c419408d9156 0x4162bf8c8f116e 0xa8426087b50515)) (q (w 0x26fc4f983f104c2 0x1e640878e170ee2 0x103441081e902aa 0x414026808d10f6) (w 0x228c1c488b511e2 0xcb2046c8ab0682 0x662082c0c3000e 0x414039818f1bfe))))) (q (q (q (q (w 0x3a1402182a501ca 0x22ac046876f09e2 0x228c1c488b511e2 0x17a40fe832c8087) (w 0x13a410a408d8186 0x2a843cc85450b26 0x2a0c2078c8f153e 0x217404688b7157a)) (q (w 0xd0445a86791bfa 0x3341228d9e811b 0x7402487650ed6 0x5bc3b889bf13e6) (w 0x7a40aa879902e6 0x23443d840d1042 0x34ec1a08899116a 0x23c445088a30086))) (q (q (w 0xc0068389116a 0x133c647401d8156 0x25ac08b826c8087 0x13cc503408d86c6) (w 0x3adc690858717de 0x30c37a838910ce 0x76723801c8157 0x19d449c40cd80f2)) (q (w 0x45e001801d01cb 0x128427f80a31cb5 0xc0068d510102 0x2bda051c01d0cea) (w 0x158c0078b3104c2 0x1f1c54a89a913e6 0x59e3cc879d0ee2 0x1d7412f82e70321)))) (q (q (q (w 0x8242358409170a 0xec41a0851702ce 0x5be0c187de82cf 0x384c0b3896500fe) (w 0x2044b880a3009a 0xe2433a88d512f2 0xc006801d1aa2 0x262a051c117019a)) (q (w 0x7405181738cea 0x7a45bf83388147 0xec41c48ec51122 0x10c1f641998cea) (w 0x1dbc0268199131a 0x35441c483b10cea 0xd04001800d003a 0x5cc08b80a3019a))) (q (q (w 0x3b140634043803a 0x31e01585c88147 0xc006801d1aa2 0x2fc30341998086) (w 0x14da051c1e50146 0xb8c4fa41a589aa 0x103c3d087850e56 0x7f630681a083d3)) (q (w 0x20441dd869912ca 0x28c4c6897d03d2 0x66406683410cea 0x3400e8d510762) (w 0x45c02181310006 0x3482021c01d02e6 0x16cc061854917de 0x2314058893101a6))))))))) (q (q (q (q (q (q (q (q (w 0x1042051c12b0006 0x2214066c4d50316 0x24fc1a184bd1262 0x4ac3b7804d0146) (w 0x245c02183891266 0xc00688a3127a 0x152416480aa8147 0x17dc49e838916fe)) (q (w 0x2aec60983b88157 0x24fc35880e11262 0x28c3b7804d0156 0x245c49e88a30682) (w 0x10c001800d0712 0x2c41eb891c8147 0x2ae00181a30ede 0x16cc2dc80fb1239))) (q (q (w 0x2ac49586b1103e 0x24a41e7891f01b6 0x92c1f840ab8006 0x27cc34c82eb0d5e) (w 0x1e643b889bf152a 0x2c8206dc3410622 0x203c3d08b8f0726 0x25a428b8bb91022)) (q (w 0x36c3b780b1009a 0x2ac05181a30c1a 0x3ee1c4801d0086 0xc00680d91155) (w 0x59c066896a81b3 0x23844c280350426 0x3361c4804d12ee 0x7a42b088110e29)))) (q (q (q (w 0x1340668c8f08c6 0xd041c483b10ede 0xcc2066c01d01b2 0xfac09741178316) (w 0x128c31187b505be 0x60c1878a691646 0x13540d08ac5022e 0x9a08bc59700e2)) (q (w 0x47440889bf00b2 0x31c423181e90f32 0x29ea013c40f0682 0x3ac3918b850cbe) (w 0x1663f987f50eba 0x1e84415821718e9 0x97c0298811152a 0x9c1d683a900b2))) (q (q (w 0x80406985770afa 0x1dbc026811712d2 0x23744c089751326 0x2ac07d80d9019a) (w 0x7405180430712 0x182410c80a480a7 0x3cc5bf886480b3 0x247428b80591256)) (q (w 0x22843b780e1009a 0x74001800d0712 0x36a055c04300a6 0x552066c1a30c1a) (w 0xc046806519d2 0x103c676408d8762 0x384026808d0d62 0xec405580cd0ede))))) (q (q (q (q (w 0x28c021801d0712 0x25401c408d80a6 0x25a44c9851704a2 0x1dbc0708059009a) (w 0x23449488b50682 0x341c480a300a6 0xe6021801d0006 0xc078802b123d)) (q (w 0x236092813480a7 0x28e451802b1265 0x2ae2788af30209 0xfdc20382c50361) (w 0x64417382eb08ca 0x1d44058895f0682 0x3c40887a10e56 0x2ac01580b112be))) (q (q (w 0x740d1860d0146 0x10c01c80530262 0x10e1c48003001a 0x1ce74280bd00e5) (w 0x359c34c81fd12bd 0x25dc35881e91022 0x4c41d880730056 0x14c02180a30682)) (q (w 0xc0068039003a 0x22d40158974803b 0xe4001800d003a 0x1b9c5f1881a803b) (w 0x7469d80388087 0x347238032803b 0x74a01cc01d0006 0x18441d1839d032e)))) (q (q (q (w 0x159c24a817480a7 0x7d2039c10f025a 0xd5c24482550c92 0x68402589a30a6a) (w 0x14c30886750102 0x28e001800d0066 0x7401c86110346 0x28c72340398712)) (q (w 0x3400e80330712 0xd5c1b840a38006 0x18ec299803704aa 0x184404c8069052e) (w 0xc00680331c8e 0xdc0778dca80d3 0x1abc31a89e10d52 0x15fc30888ed0dd2))) (q (q (w 0x22141078b9a8157 0x336459833b100e 0x784673849b02e9 0xb2403980cd01b3) (w 0x1f1c4d480ab074e 0x1fac3f087e50e56 0x15fc35985b91d42 0x245c499893f1262)) (q (w 0x391c029804d0c22 0x1a4001800d0066 0x1f944d480aa80e7 0x24ac48e80470b72) (w 0x391c029804d123e 0x1a4001800d0066 0x9542968356808f 0x18d4357803713c2)))))) (q (q (q (q (q (w 0x15fc1d88b310dce 0x340198053009a 0x184445983890006 0xb9c1c840ab803a) (w 0x20943d0878508d6 0x1844459833b0156 0x7400680331c8e 0x362055c3b10006)) (q (w 0x184405580cd8d66 0x3401983891c8e 0xe42055c003003a 0x1dc44df83f105d6) (w 0x2a0c45987990676 0x2ac4bb80cd081e 0x184403983b1008e 0xc00680331c8e))) (q (q (w 0xe41c4801d0146 0x27842968158808f 0x2a843578ce71cb2 0x85c2344073881e) (w 0x2a055c7991056 0x2341f883f30546 0x3a82005c771137e 0x2c3f080ab0afa)) (q (w 0xcec03983ad0752 0x103c066853d1166 0x23744c089751326 0x25a41008929127a) (w 0x18440518069008e 0xe47238053009a 0x74001800d0066 0x7fc06b40478712)))) (q (q (q (w 0x340198e47008e 0x2ada023c01d0006 0x78a029c2610c6a 0x2140028b13010e) (w 0x234a039c61103ca 0xb4042807319ce 0x184401580cd1166 0x340198e4703ca)) (q (w 0x7405180470006 0x1a400a402d8712 0xe401680d70132 0x7402381e50ede) (w 0x177c63940158712 0x7140268b77110a 0x1b3c00189170712 0x1dec433401d802a))) (q (q (w 0x740c28b5b0226 0xc48b8341002a 0xb61d38136803b 0x6f40e18d21003a) (w 0x88200ec0150006 0x38b201cc8110ea6 0x2ddc34f888502d2 0x1a740e6850f009a)) (q (w 0xd0400a83890072 0x11e3068003122e 0x11c0c2869f0081 0xc48b83410712) (w 0x1a6435786f08083 0x245c1a080150072 0x13201cc60d0006 0x24c4023c76f00fa))))) (q (q (q (q (w 0x183402083a70072 0x245c4518341003a 0x761c480030272 0xf8a01cc4d50215) (w 0xe43bd8e0305a2 0x5409c81c3037a 0x33ea020c3890006 0x52034c7331cde)) (q (w 0x62443240738ef6 0x21602680031bde 0x258446781b501f1 0x102c0bf880b0f32) (w 0x96c34f877f0ee2 0x1cc04283411af2 0x48c103806906c2 0x1b7c1c4876f009a))) (q (q (w 0x70c00a81bd0dea 0x9f42c084f280d3 0x1dbc3bd804d10ba 0x1a445085a51152) (w 0x70c0de801d0082 0xe2400180150272 0x5409b80388083 0x5409c81c3037a)) (q (w 0x70201cc3890006 0x1ccc67d810b0a2e 0x1dbc0268123026e 0x70c00a81bd0712) (w 0x1dec42e4069874e 0xebc01c80690b4a 0x6f40e18041074e 0xe2400180150272)))) (q (q (q (w 0x54c0d94039803a 0x37a020c0150006 0xc09c84d50406 0x92415540698712) (w 0x21e36788f91c06 0x21c334801115c5 0xaaa043c0150023 0x7843668aef0aa2)) (q (w 0x266090878711f2 0x128416e40a3802a 0x34f206cc015019b 0x21e04380d90146) (w 0x101c04482310e15 0x212051c25b1a3a 0xb405140d98ef6 0x13436780d90682))) (q (q (w 0x7401c8069010e 0xe2400180150272 0x145c3b38c82805b 0x28a01fc91d007e) (w 0x204401f834115a6 0x48c30681b70fb6 0x19ac32c84c5009a 0x1a401c80870242)) (q (w 0xe240018139003a 0x28e08486f2807f 0x48401f83a70f0e 0xe2400180150272) (w 0x28c63e8474807f 0x2474042851707c2 0x2161c4804d002a 0x102c204880b01f1))))))) (q (q (q (q (q (q (w 0x96c3bf8961119e 0x2141a08d7900de 0x13409186f50dbe 0x125413b8389010e) (w 0x1904178801505ba 0x4e4016803f1a7a 0x741c48003002a 0x34f2016c0690072)) (q (w 0x4600880cd0132 0x49c01fcc070cb1 0x34f43358121087e 0x20b442e877b103a) (w 0x1cac3e68b8f170e 0x3c28b8811101e 0x22a41a08011009a 0xe4034802d1142))) (q (q (w 0xc00a8139003a 0x1cc32140118712 0x21bc00a81bd0386 0xc49981a9028e) (w 0x11a00ec91f0682 0x1a44af801d0c1a 0x4448f88ab0682 0x2f341c480030272)) (q (w 0xc0724011802a 0x1c3c3af81f6803b 0xb633485db09a2 0xc0e2860d0081) (w 0x2040b74039802a 0xe4020c07f0cea 0xb60088e47005a 0x21cc6f283390409)))) (q (q (q (w 0x24945d189650ef6 0x7400a8b9d0cea 0x27f201cc389009a 0x1954276863f02f6) (w 0x19ac16586b5006e 0x1dbc01c825904a6 0x540088e470712 0x207469e4037805a)) (q (w 0x1f3441688730ef6 0x259428b8bb9101e 0x1343068675124a 0xdc00a8e470ede) (w 0xe61c48011005a 0x3b2c2cd818103bd 0x1a944488c830b66 0x203c3c28b8f011a))) (q (q (w 0x259428b8bb91022 0x19d446a8925023e 0x18343b7804d0072 0x391c1c4802d006e) (w 0x4472385c90022 0x4e2008c015179a 0x7e42d2402d8056 0x70c27b877b1a42)) (q (w 0xb201bce47037a 0xc01b80030712 0x2f7201bc011002a 0x2dcc02f80a31906) (w 0x121a01cc77b0ede 0x207469e866b0242 0x13dc742877b0536 0x540018e4709e2))))) (q (q (q (q (w 0x2fc63940478022 0x17e367877b01ba 0xc01b802d008d 0x70a016c0110712) (w 0x17c5ce86430cea 0x25c40018011002a 0xe47424037805a 0x104723403989ee)) (q (w 0x443b780150072 0x22aa01cc0370006 0x145c33a8e47057a 0xdc306803912be) (w 0xb448f89710682 0x545e680110262 0x1804012825c8023 0x4600a8011005b))) (q (q (w 0x8b201bc40f07e1 0x4400a805b0022 0x2284078813a8073 0x4bc32c40418006) (w 0x280a023c07109aa 0x6c3cc818f00ca 0x10445080f1132a 0x3a12020c003122e)) (q (w 0x188c41e405f8172 0x80c0a0830f1592 0xe433984d50cb2 0x19cc02380150022) (w 0xa742d540658022 0x1943ec864b0db6 0xe601c8011002a 0x134432c814109f9)))) (q (q (q (w 0x132c3fb40658072 0x11c01c806500d3 0x11a201cc03900d2 0x140c341815b169e) (w 0x6d4069857d0aee 0xac07840478b72 0x166c3ed87a1008e 0x24ac48e85b90a2e)) (q (w 0x248448b8925123e 0x19600880031182 0x2b0a034c237127d 0x1be45b896b1b66) (w 0x22c44548899008d 0x10941898062808f 0x11c455406396aa 0x31c463a83ad00c6))) (q (q (w 0x1c9440687990c26 0x1e443c689bf0e52 0x1a4037840f07e2 0x1941a080110006) (w 0xd847238389009a 0x31ac0de82a1064e 0x11e01c8011002a 0x18e45b807d12d5)) (q (w 0x1a7428d8683005d 0x96c13583ad1022 0x258445488cf1466 0xd041c4804d12ca) (w 0x1a0c1e8402f881e 0xbc119800f1162 0x18341a08389009a 0x1340348063081e)))))) (q (q (q (q (q (w 0x1be30683410712 0x4400180471c8e 0xe2402684c500ca 0x28a41f840738072) (w 0x228c2c4840f0b36 0x145c1a08ac302fe 0x203c2c48da280fb 0x1954306800f057a)) (q (w 0x3fc28b807d0542 0x1cc72383411b26 0x4400184c500ca 0x1ce1c4804d0072) (w 0x11cc0be85031501 0x3a4450407d8246 0x34c2be857700fa 0x16e449289211182))) (q (q (w 0x145c008892b123e 0xe243b7804d123a 0x21672380f080ff 0x134001806500fe) (w 0xda03fc3890ede 0xaf440888a30e56 0x1bc6c98517001e 0x1fc1a080e900c6)) (q (w 0x194c32c860d0542 0xc3b7804d00e6 0x4433980390712 0x48c28b8192801f) (w 0x25da01bc8b712d6 0xaec3df407381da 0x25ac45488cf098e 0x11d203fc96512c2)))) (q (q (q (w 0x22403f84950a2e 0x1ad427e8361195a 0x1bc03481bd008e 0xe240018caf009a) (w 0x34ac26684dd002a 0xe4007816115b2 0xaec35f40478022 0x25844b588cf005e)) (q (w 0xbe1c4804d12ca 0x3c02384cd01d1 0x3c0018161047a 0x25944f888b0801f) (w 0x11e33a8939131a 0x4403fc00300f2 0xeb400580aa810f 0x15dc013857d0752))) (q (q (w 0x16e4207834101a6 0x29c4053819a8017 0x26344b2800b009a 0x23544bc89390102) (w 0x172404380790cea 0x9e00883890006 0xc036c67500d9 0x9e0018027018e)) (q (w 0x52a007c039001e 0x440d38da7103a 0x54007876f0072 0x6e42c48c9c8103) (w 0x19dc3d1825f00c6 0xe4008800300d2 0x1dbc026851d0cf2 0xd041c4800f002a))))) (q (q (q (q (w 0x7b411e8e470102 0x21e00a800f0006 0x122a046c5b91939 0x2666d3881d07b2) (w 0x8e2039c073127d 0x24c44338eb70b72 0x217c00540a79266 0x944436886f10e2)) (q (w 0xd0404c8073014e 0xc3b78081009a 0x3c01c80110712 0x1f62005c087002a) (w 0x1a3c04f81db0462 0x18e404c84f71732 0xc00780870016 0x2212005c0150712))) (q (q (w 0xd0400d8017031e 0x24d4499893f044e 0x440018917118a 0x2c26a8203049e) (w 0x44020400f80e2 0x63c0d68896802f 0x6e45b801b0246 0x6e00d868314f5)) (q (w 0x48c37f826b1069 0x25b44bb88ab081e 0x3c00b83410036 0xc3c02680e30b66) (w 0x19743b78e47049e 0x1c426a86590406 0x2c09080110712 0x1347238068801f)))) (q (q (q (w 0xe2400189170ede 0x1f200bc00f0022 0x34c032857d0aee 0x1dbc450804d0a2e) (w 0x24ac48e85b91c8e 0x23044908925123e 0x6e00780110712 0x1d74239857d04f1)) (q (w 0x97c0bf83590246 0x25ac03188b70a2e 0xba01cc341130a 0xd04119825b0752) (w 0xbe2078389009a 0x22a42c485170469 0x48401c840f005e 0x1bc1c4804d0016))) (q (q (w 0x3c3b7801b002e 0x22aa01cc0030022 0x4401c8977005e 0x1dbc00d8017001e) (w 0x7c013400f9c8e 0x2c00a82d7001e 0x3a1405c8256801f 0xc00e8e470406)) (q (w 0x16c26a8071001e 0x93a00bc011002a 0x1c41018e4700be 0xac6a8401b89aa) (w 0x16c00d801703f2 0x44005800f002a 0x16c00d85c90006 0x2c00880150006)))))))) (q (q (q (q (w 0x9840184017801e 0x9d4732824d0fb6 0x145c27881871146 0x24fc4988e470b72) (w 0x4400189171266 0x48400b800f0262 0xc042401b8016 0x18941788190803b)) (q (w 0x93413082350c1a 0x162428b8275081e 0x364c27880ff030e 0x391c0fc81210262) (w 0x6a410e824c803f 0x61c45582750246 0x484098800309e2 0x25dc2078e47003a))) (q (q (w 0x6c00e8341003e 0x2c00880150006 0x9a007c017001e 0x2c00a800f05ae) (w 0x4e4101400b802e 0x16bc302830f03ae 0x3e00184d50152 0x37f43578a2d1105)) (q (w 0xe9c1d788650de2 0x5e0018917002a 0x73c2b4817906b5 0x22c3cc89950f8e) (w 0x161417c846b0032 0x219418c808319b2 0xedc1d98dfd108a 0x23040128123002e)))) (q (q (q (w 0x24ac00189171242 0x3c48e85170022 0x54005876f009a 0x5e49282290712) (w 0x16f42df80c9058d 0x145c1ac8185057a 0x24fc49888a3047e 0x1340088003126a)) (q (w 0xe24005800f0ede 0x55c42c40198682 0x22dc01b8119098a 0x23844c2898d12d6) (w 0x1dbc02680110dbe 0xe2400a800b001e 0x21b200dc0170032 0x7611982630052))) (q (w 0x145c6fe809510f5 0x94400e88a910ba 0x1dbc02680190036 0xd041c4800b001e) (w 0x1e400bce47002e 0x33 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,5111783787104280605602260137132064),(1,1581242),(3,9335137991967364071457),(5,123157785501751),(6,136352328269855),(7,123709756489910),(8,139100704104503),(9,71281879755114352782148243267682295833),(10,16644522039),(11,8855274888136885649440),(12,8855274888137087049760),(16,66193153172863779785138198),(17,130868802688602808906743815),(18,16711950537),(22,16980582625),(25,10604134430),(26,9298276029016866521177),(29,2029580173191316914665725804332656413078970394),(31,12766209841983732277330),(33,299616552598996368924254855224),(34,1085478023329628207),(35,623994323392653730430839021600),(36,1823976541990764550),(37,945858188544196722),(38,14362787926),(39,1139543211574247607),(40,299610809168213914324107051039),(41,7651270695),(42,343041017529647929168184859921976404934688),(43,14942074387581001416719),(44,626472622171562585115738398767),(45,1135044011470053491),(46,14698479773),(48,1080983764987543599),(51,12214255649),(53,1080987615492989040),(54,8855446067260835618849),(56,1794187),(58,1805998431794724936),(59,981884781976092726),(61,132504708554922),(63,76171182054764002543001632),(70,616566981956874075930924376096),(75,100066162573335),(76,136905372303513),(77,100059182383134),(80,309521584070576447407985541152),(81,139104932692152),(82,76473708761158928214941743),(83,37222805922695227324210720966225428512),(85,37635061093973892901918832062380410165777196662816),(86,12987494182736882229280),(88,16980517083),(89,123707273224246),(91,9335133469124001595504),(93,23112760260769443291329943723272769295355583258656),(94,1794205),(96,131953946181686),(97,16980517037),(98,1072180602567601174110311768096),(103,309519770017737215563647959072),(104,14765744262),(105,284755528881373903497283780640),(106,14362820694),(107,15101280370),(111,139102919409798),(112,1843419),(113,131956093378672),(114,131954280759343),(115,5111761497231291000490481943011378),(122,9335174030106943537182),(123,139104597450940),(126,98967590592647),(127,9298167925029865488417),(128,10670751777),(129,6510963002542203947807878729392159),(131,56523960509000859153277068),(134,41875103893066900871162440650368221206),(136,1013430325165146268),(141,72543851076488917170790424),(144,11611234350),(147,71334888480496226650529822),(148,1017896538175750258),(149,102262702350425),(152,704545),(153,16711606407),(158,981890277923102751),(159,16712081633),(161,97318390079534),(162,16980385992),(164,12618090910408166268950),(166,1042382087327481035551121268758),(167,304929226118578165891489679120082112077846),(168,124258572673070),(172,9298275986130812846194),(174,1139543210299138205),(175,9187460435143231373402),(176,13758505006),(177,1751918947952836614),(178,136905372745775),(181,16712081522),(184,14228750535),(186,1017922379651792943),(187,1062973769357033519),(193,14698143879),(206,136900539990062),(207,71946777714161043026866710741162213408),(209,1139543212044009519),(210,986405976474271859),(213,9150404801458388541468),(215,626470204135343325131421122621),(221,1769933346462318598),(222,136904365645870),(223,465521978768795551508016021619),(225,139103388934190),(227,108862993653874),(228,15167741998),(229,124259243835439),(232,7139950427542293130232330484629518),(236,1017926228210958383),(238,96722920654879799057440800),(240,14228750536),(243,5132063720829256202810744724414511),(245,15167709230),(247,160950341171321148146612125711),(249,136905371828271),(253,86871619518487),(255,120409006424111),(256,9298276029017134923869),(262,100062068416537),(264,105563720712225),(269,9150598470542459920441),(271,139104395993276),(273,102266796490799),(278,138554573078747),(279,30226503176130749723303963),(285,203417369329699),(288,98416089710726),(289,124804368777350),(291,574471885158684338592804446295),(294,792727004046802990),(299,67706930159792552986853409),(302,139103322218696),(303,2900067),(308,123709756620934),(314,9731956782),(318,963870386419859479),(321,13288915058),(332,3624255521),(335,1085468126852882577),(343,131954281734208),(354,139104395690141),(356,1116998272919207993),(361,139103053611165),(363,16712081581),(365,98968060395688),(376,16712007737),(380,2398324453952106733582),(391,120960977551494),(392,96723400707105666021908512),(400,129757540417736),(401,284753715345052498618726211598),(402,69955653855569445169670854628402978838),(405,66796509210442440751923222),(410,1080984316354281584),(420,1135044008986247280),(422,102816485367922),(425,7084234319280879165463),(426,1017931725836279922),(427,837769598330101906),(430,7018189138991282721664266175774751),(431,136902688039065),(435,7018270861774328734662755027959839),(439,123709890977992),(444,596724882332046277840820723744),(446,616562451916671906465533198450),(449,139103389253832),(450,124258908258418),(454,37783396492986989851140125),(457,792358098851404515620589936672),(462,14429634674),(465,14429511794),(469,139104932511858),(482,2028399433919380983149711151349784),(490,23112726809653140937742669113510934500290423431200),(493,42041622240694298802386727563319042062),(495,626472622171562585117550895219),(512,16712106225),(524,856729466342246424166632407071),(530,8855419042361449373723),(534,1008911871862104089),(569,27808651527870649867649046),(570,26297162157928485549760526),(572,614090801749844775826272550943),(574,160949132097927575430135726094),(587,179225227747334),(632,1008911880251637793),(635,1008911880251703329),(643,15100780689),(654,16712081613),(662,117112149532786),(672,284753715308100461477128036381),(677,96716463893623736394522639),(695,8855446079355061403737),(708,9298167939323516395550),(710,72846488039983529633185824),(740,131956428505135),(753,12618009843414642122777),(764,16711958729),(766,1794263),(773,123709823328401),(776,1859698),(777,1666451723256750181),(779,33853944681719847509622818),(801,1008905284121591904),(823,9150593986729276547159),(825,1135039063399170220),(857,16175087821),(858,124258371403944),(865,136905641074802),(866,1121520565586559090),(894,215421213946507966182341214239),(897,136905372278929),(909,14315123789751604543522),(914,3449143),(920,3318025),(936,9150593972441799458873),(937,3547423),(951,215),(953,132506319282349),(954,105563720744993),(957,139104932503705),(962,3547447),(963,16980222122),(970,9150404784419448447030),(995,3383639),(1006,225331384312115152915699851293),(1007,1080944184179867760),(1016,842271545871089778),(1024,1017933926604423282),(1028,792356585258722879859044245536),(1029,3416435),(1033,990463861641951598581708914770),(1038,16711491737),(1039,36574286124867380446691360),(1049,596758430023459518457370312736),(1055,16980517040),(1082,15570878578),(1086,27808651527870649867649038),(1101,9298140884736309698590),(1113,124259109585010),(1116,57128644878783260614418486),(1132,136903627710578),(1139,819734304602726454),(1142,36574286124867380379582496),(1143,309514329630174497402702397472),(1150,9298239962829606625341),(1175,986399381619105906),(1181,1121530462801936498),(1193,8855148803294063091727),(1215,1139534962686836850),(1223,1139534963089514610),(1226,3383583),(1228,1121520564311597170),(1233,8338910223695174844530),(1236,3449209),(1245,68311614263863674535338006),(1249,8855419025868774957083),(1258,1679502),(1269,86441775180659589822799886),(1282,725165861937872960),(1288,19647258394216945615552526),(1298,3383643),(1306,2629943),(1307,1445686270402805782),(1311,3449175),(1315,240186664156269352916145717279),(1319,9150593984536427307062),(1320,3416445),(1333,3416411),(1336,1761422),(1337,9150593972440189042721),(1340,9150449851754554531870),(1350,139102986518701),(1355,3039553),(1359,37783211994006760236449824),(1368,864777999537676319),(1374,9298275992726473170974),(1376,1116976274834137143),(1378,1654985),(1380,14698463374),(1381,1794190),(1383,1121520566325100658),(1387,139104597450972),(1390,8043618185727237677083),(1396,1646734),(1397,16175169737),(1401,16174620817),(1405,1085470326144606353),(1408,86441553801710807428620317),(1415,1080987068086222902),(1426,16712106153),(1427,6715263390866586460175),(1446,35063091961364546388115530),(1449,15570755719),(1454,26599578134303431016497166),(1461,27808651550416138681237526),(1466,15101075609),(1468,15100747921),(1471,15100797081),(1489,1080962878159519856),(1490,136904365760681),(1492,10551929453568162258958),(1499,72846488039968136470396960),(1502,132504775688363),(1510,16980582641),(1514,1666466567536140370),(1519,1851531),(1521,15237528569424879747159),(1526,12765709898993713274909),(1531,113652309244507547402698824),(1545,36574286205931623916429337),(1548,136905372393625),(1556,819754099772031030),(1562,132506319544525),(1565,309521584070576447957808676896),(1571,29319808829438023770046493),(1572,15168250022),(1594,11806479192865622065184),(1597,139102986395821),(1603,16711606441),(1607,309521584070535900715809177632),(1612,1116991675178483832),(1614,75264524164654729448087584),(1616,139103389049005),(1624,614471),(1632,9150296712869919252510),(1637,37782510941170765541007391),(1641,616564261504849560192244039702),(1644,2398324453952576544793),(1662,15167774855),(1668,15168282794),(1673,106390084357094681826557981),(1677,309521584070549423607439925273),(1680,864790096045736000),(1693,1843233),(1702,9298275991627162722397),(1704,131951998918686),(1711,9150548930945954291766),(1714,131953609588783),(1719,103367622207080622914215958),(1726,15100797085),(1735,7896044219949998620695),(1740,11437373169657520111647),(1747,16712081592),(1752,284753715345052498618726211606),(1760,123617129618052973334986786),(1764,1794063),(1767,1187975),(1783,7896044216647773003834),(1790,15100780697),(1793,139104932823221),(1804,9335137963375833579550),(1805,1135039057291722886),(1809,1187979),(1821,1499182),(1822,2535600816706162261670369016897568),(1827,1302574),(1832,14698004615),(1848,68311614263863674467983382),(1849,55312968343251016309014559),(1856,15200680130468276559932),(1858,1008911880251736097),(1863,96723215973969593341706272),(1872,12987070831177367224352),(1887,131952066560054),(1889,1531950),(1892,27506087995559712257204238)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x3c0088003008d 0x6400b83890016 0x35f433a80e68037 0x5c00c83410036) (w 0x3c3b7804d0022 0x2c69d83890016 0x2e0058015027e 0x782007c52d159d)) (q (w 0xe74007837d02a2 0x7ac0e48e1b0252 0x18442fc822d033a 0x5e33a898c8023) (w 0x2400781d903c1 0x123433981768013 0x268c1ab853504b2 0x17e400880090096))) (q (q (w 0x1dbc30883ab045a 0x5ac0058389002a 0x2af2005c0150016 0x3482007c003001a) (w 0x38ec44f401582ba 0x391c001800d0016 0x2b2c13a8b0e8033 0x380c0fd832a8037)) (q (w 0x1894126401d87b2 0x30a409081c30286 0x1bc43768b25003a 0x58457481e10d9a) (w 0x380c614401d913e 0x6f42fc81c305a6 0x145c00e88e6803f 0x243c4848add009a)))) (q (q (q (w 0x227c00d876f120e 0x204a00ec00b0032 0x7c40580750c1a 0x1d342be857709c2) (w 0xc8c43e8ec90076 0x74044827513d6 0x242448586df0dea 0x241c026851715ba)) (q (w 0x23fc44f801b0ede 0x2c00c80031202 0x1a0c0818c74803b 0x241c00e89150b72) (w 0x243c484889f0036 0x2c001890111fe 0x4200dce471c76 0x38ec00c801b0756))) (q (q (w 0x32008c00b0532 0x44001889f005a 0x289406240198016 0x24541b385c30fb6) (w 0x3406b89070032 0xc480889f0222 0x354059888111fe 0x391c00580110ede)) (q (w 0x4600582991c76 0x24040088bcd0001 0x600588ff0006 0xc000800d0135) (w 0x2c14c8e3b0016 0x21ec1ea8ad68003 0x34c62385b3024e 0x13c30680bb0a2e))))) (q (q (q (q (w 0x1dbc06a81a30cc6 0x19d445888ab0256 0x444c889f0066 0x22d445088a30016) (w 0x342008c003001a 0x33c61d88a90b66 0x35400888b7081e 0xcc455812b0ede)) (q (w 0x22d445088991146 0x227a00cc003001a 0x34019800b07be 0x37f443d401b8006) (w 0x22dc1bc838d1982 0x35445485170036 0x19d4458876f01c2 0x22d445088a30066))) (q (q (w 0x6e001800d0002 0x30ec31d80551135 0x4ac45b8b53081e 0x6c45580110032) (w 0x401986751162 0x227c45188a1116a 0x46001800d0016 0x79a00cc6750001)) (q (w 0x1e0018e85000e 0x3c2078be31d01 0x22a400388b71136 0x22ac14f80bd0256) (w 0x427b8e8509e2 0x228445a800b113e 0xcc00881311146 0xc00680191162)))) (q (q (q (w 0x1e00881e50c12 0x360058019121d 0x34007c459000d 0x24542d98e3c801b) (w 0x60c26a80b1061e 0x1c47f80031202 0x4600589130256 0x101c34b8a971011)) (q (w 0xb1430686af15e6 0x22040d18ad703ce 0x145c2dd89150b66 0x4448380cf01a6) (w 0x2404000876f01aa 0x244c09588bd0006 0x67c3f540118016 0x23bc750830705ca))) (q (q (w 0x68c4838915081e 0x4008861103fe 0x242c47f80031202 0x242400589130256) (w 0x36007800d0016 0x86c48a8d5f191d 0x243c304805916fe 0x240400380010cea)) (q (w 0x343b788ff0006 0x7fc03b400f8016 0x17dc000800b001e 0x360038459001a) (w 0x2c00684591225 0x2c0038101000e 0x361118000800f 0x37a007c0191249)))))) (q (q (q (q (q (w 0xc157401189aa 0x28a00ec00d0037 0x4546d8401f87a6 0xf6a013c56f10e6) (w 0x19a415081af03de 0x9c1af801f0f0e 0x22c44b284250a2e 0x35400e800f0032)) (q (w 0x400180110ede 0x7e003800d0266 0x403886750669 0x9e003800d0266) (w 0x25c44c68ccb12c9 0x9c00f80010032 0x46a8800f003a 0x1dbc12089a2801f))) (q (q (w 0x266400486b509b2 0x18440ff8ba50bf2 0x340998001001e 0x321c5d14009800e) (w 0x1ac3ef84d9151a 0x4cc12e8e030032 0x240038025001a 0x4cc26a8268801f)) (q (w 0x1fa00ec007001a 0x2400e8001001e 0x26004801d01ae 0x6c00081f90b91) (w 0x46a88009001a 0x16a004c0091a76 0x3e0038009179a 0x247c6c78def0219)))) (q (q (q (w 0xd4c0a7401b81aa 0x19e41a4401d927e 0x369a012c007003f 0x9473982d702be) (w 0x306428e801b003a 0x245e6876f01aa 0x3c0018007001a 0x24003800103e6)) (q (w 0x327402d8588801f 0xcc4518bcd116e 0x1c001800f1142 0x4fc003400f8012) (w 0x13da007c009001e 0x2400680031832 0x3c69d800f000e 0x2c00c8ebe8013))) (q (q (w 0x2f34003400d8012 0x23402d8906801f 0x4007891503e6 0x23fc0018901000e) (w 0x3400589090016 0x32000c00908b2 0x4040038001027e 0x219a000c00b0012)) (q (w 0x24fa001c9311ade 0x1e49e89331a26 0x2004c4490001 0xd34000400b8696) (w 0x3e2158000801b 0x200cc4290001 0x1fc4000401b855a 0x960ca8000803b))))) (q (q (q (q (w 0x2013c18d0001 0x10c40004029880a 0xb622880008057 0x2017cec30001) (w 0xff4000403188aa 0xe61ff8000806f 0x201dc92f0001 0x22e4000404198f6)) (q (w 0x12e4c78000808f 0x2027cafb0001 0x1dcc00040559942 0x17e1aa800080b3) (w 0x2031c0c10001 0x41c0004065816e 0x60df800080d3 0x1ae4808b011261))) (q (q (w 0x293c48485cb1875 0x1be48989151102 0x24042bf81230649 0xe52039c04d127a) (w 0x44c1d782f905ce 0x1de33a802e80eb 0x2945db8b791981 0x1dbc45388331156)) (q (w 0x198c00488a3005e 0x30c07a8e1914f2 0x394400840798012 0xbc03c8d508023) (w 0xae01582c480f3 0x19ac00085a70cb1 0x1945d1801b0082 0x6071877b103a)))) (q (q (q (w 0x24032c0e5005d 0xfa03fcbcd00fb 0x6c020866b0b66 0x145c3bd881d1746) (w 0x1d4439800112ca 0x1d3c53587250cea 0x1340178ba90e9a 0xe9c52389708003)) (q (w 0x336443980a316f2 0x254c4ea82ef05d2 0x1fc00080890cea 0xbc3b7804d179a) (w 0x19d423c400180f2 0x1065bc80a4807f 0x161c2bf88671266 0x221203fc93d005e))) (q (q (w 0x1ac5798aeb002a 0xc94047874f108e 0x24c428b807f16ba 0x1f406186630162) (w 0x48c0008009005e 0x5603c876f009a 0x1e4000803f005d 0x32c43ee406b802a)) (q (w 0xe4c28b889508ea 0x26543cc831112d2 0x28d4747407d9752 0x2b0417782e9072a) (w 0x3c36980f680ff 0x2bcc5758c9903c2 0x3e331885713aa 0x3c1d88a370621))))))) (q (q (q (q (q (q (w 0x1f4044808f05de 0x5403580c30162 0x43b7804d0246 0x243a000c02f00f2) (w 0x3e0008077179a 0x2d74203821f149d 0x13400489011422 0x11c38740158ede)) (q (w 0x242452780d30b66 0x104023c04d117a 0x145c1828015012e 0x198c0588907107e) (w 0x240178077121e 0x1dbc026800f113e 0x51402340158002 0x1dc487866315d6))) (q (q (w 0x540448011120e 0x6000800f0ede 0x772007c017005d 0x129447e8501013a) (w 0x38c0d28243004a 0x4626a8071045a 0x15dc239822f0b35 0x37f44b840158b72)) (q (w 0x11d444884ad002a 0x259428b814917da 0x1e6403a88730022 0x26545358725147e) (w 0x48c5d4874d0e9e 0x25e449c876f009a 0x46007802f0cea 0x90a00bc08914e1)))) (q (q (q (w 0x8b40718ac9094a 0x1f1c055402580e2 0x1c6c24b841d0ad2 0xeb41d4857d0aee) (w 0x1ecc2dc8a4701a6 0x141c0b181bb12e2 0x24c04889c302f2 0x48c46a8979005e)) (q (w 0x25c2020c9650a2e 0x11cc2d985b90c16 0x944b285170082 0x21cc538804d0246) (w 0xba449c895319b2 0x3c017867505de 0x2400080110112 0x5945ea8400801f))) (q (q (w 0xbc423e40118a2e 0x18e402d80111262 0x1d344058123005e 0x5344c940119752) (w 0x2212012c93f006a 0x15dc0554007800e 0x7446a6841f0afa 0x1d440d588dd1302)) (q (w 0x94003847d0762 0x13540708ac500ba 0x1f843a78123005e 0x1340088ba9132a) (w 0x24cc3a8847c800f 0x145c23a84ad002a 0x184c53580250cde 0x48c192874d1016))))) (q (q (q (q (w 0x560268ba90e9e 0x24fc4c983b108f9 0xc502835c804b 0x1062001c931127a) (w 0x2b044b48dfd0a2e 0x94001847d0762 0x1c00a85f70c12 0x1d3c5358a3f0022)) (q (w 0x1340918ba90e9a 0x4007802f0ede 0x1e16b80988007 0x1c4364011814e) (w 0x1c0c12380d2802b 0x21bc41c885f0b72 0x1643068cd2804b 0x5428b80250132))) (q (q (w 0x16c00f801119b2 0x48c09f86390a3a 0x1444c94011809a 0x24f200ac93f12ee) (w 0x231449889330142 0x257c0288968803f 0x131424a8b6a804b 0xd604484fd09fe)) (q (w 0xd410083b10df9 0x5400f80250a2e 0x89444240158246 0x24c442385170fba) (w 0x21342a0883a803f 0x7c03f822b1bfa 0x5427e8609098a 0x13409180111b92)))) (q (q (q (w 0x23c17782e9002e 0x3c01780030112 0xa1c37140038002 0xe0048002801f) (w 0xc008cd51005d 0x1fec2408bf6802b 0x108c1438dc10c2e 0x207c37c86e306d2)) (q (w 0x172c52889a91876 0x2b443d87e30fca 0x2af445a805d0afe 0x16c56288a71156) (w 0x226426a85fd01c2 0xc00088b7115a 0x1ea00bc0150cf2 0x1abc00d8b4d098a))) (q (q (w 0x217400dc0990c1a 0x22d410681650802 0x22ac2c480a101a6 0x445b8899005e) (w 0x1dbc4538517002a 0x7e00180171152 0x163432e841f153d 0x2dd445a88a314f2)) (q (w 0x304c42e8dfd10f6 0x7c09f8abd116a 0x5c454876f114e 0xc00088b7002a) (w 0xf1200ac0630007 0x10844d488ed001e 0x1f942e5841f0846 0x2b4440806f022a)))))) (q (q (q (q (q (w 0x1e54527805d0042 0x135402d8ac51226 0x13448a890b117a 0x218a007c9090ede) (w 0x8340b284010036 0x28428b80d31226 0x242400789070b72 0x13448a88bd005e)) (q (w 0x2de4593400f8ede 0x5b428b886310fa 0x220448385b31a36 0x2cc07086011226) (w 0x2454017800f027e 0x227c00a876f009a 0x601680010006 0xe00080bd1d09))) (q (q (w 0x4007c06d005d 0x7c408d40158012 0x401786751272 0xf200ac009002a) (w 0x8c6cc8285096e 0x1fcc398804904ca 0x202c11d869704be 0x15a43e787c90f0a)) (q (w 0x5e35881230a2e 0x2c01480b51779 0x2bcc321801900d2 0x13ec27f8027009e) (w 0x1cc3eb859a8017 0x131400581f90b72 0x145c3b781e509f6 0x5a005c131027a)))) (q (q (q (w 0x1fcc02b81d502fa 0x202c11d869704be 0x15a43e787c90ea6 0x3fc358800b092a) (w 0x388c12b80cb0056 0x2bc01780670246 0x1c5398dcf085a 0x145c5588e8509ee)) (q (w 0x4c400a8003027a 0x794304802d0002 0x44005c0090002 0x2af42c480428023) (w 0x29e400188a90056 0x13dc00388b50afe 0x409880111d0a 0x1824016800b1156))) (q (q (w 0xc4004800103ca 0xe5402986e88003 0x1f3c3e387851036 0x184473884950bc6) (w 0x3f40ba40038b02 0x1541c1849b1892 0xbc308897f1166 0x71a003c001005a)) (q (w 0x15400e82db094a 0x1844003804b17be 0x184411640078002 0x152a005c001000e) (w 0xebc009847d0f3e 0x25e446a856f12ca 0x359433a806110e6 0xbc01980d700ca))))) (q (q (q (q (w 0xb43b7800b04fa 0x40b540118002 0xdbc06b40118022 0x26ec49986010936) (w 0x1342c386110006 0x4449e82c90ede 0x401689010226 0x562001c8a310ce)) (q (w 0x1354565803b19fa 0x4e03880010c22 0x740ba88b302e1 0x56000802d005e) (w 0xa0c006829105b5 0x1425289a310ea 0x1643598005802a 0x1dbc308801317be))) (q (q (w 0x1c017867508f2 0x4001802d0022 0xc410880010066 0xe445940038012) (w 0x1140f040079002 0x1844003802f186a 0x1e016800b0002 0x78470d84d30d89)) (q (w 0x23641d1805f103a 0x2e00086110006 0xe14287847500c5 0x13ec01b8089092a) (w 0x7842778d0909fa 0x2c02685f90642 0x18441d5893b0d86 0x192005c0010066)))) (q (q (w 0xcc005802f007e 0x12005c02d0002 0x1640e586b317be 0x1c000802f0c22) (w 0x3c002c02d0016 0x1acc6e78014800f 0x430880071c46 0xa000c00509e2)) (w 0x143ba80011bfa 0x90062 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1873 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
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
  have u51 := (R u115 Z2594 115)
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
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3817,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z791,(R u95 Z1487 95),(R (R (R (R Z2482 u104 104) u108 108) u111 111) u128 128)⟩,⟨⟨Z288,Z3944,Z288,Z288⟩,(R u18 Z982 18),(R u34 Z1719 34),(R u55 Z2866 55)⟩,⟨⟨Z489,Z4035,Z489,Z489⟩,(R u95 Z1172 95),(R (R (R u103 Z2010 103) u111 111) u119 119),Z3220⟩,⟨⟨Z637,Z4149,Z637,Z637⟩,(R u82 Z1331 82),Z2230,Z3575⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R u1 Z104 1),(R u1 Z104 1)⟩,Z816,Z1519,(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨(R u103 Z336 103),Z3965,(R u103 Z336 103),(R u103 Z336 103)⟩,Z1023,(R u115 (R u103 Z1789 103) 115),Z2947⟩,⟨⟨Z530,Z4057,Z530,Z530⟩,Z1212,Z2089,Z3327⟩,⟨Z664,Z1381,(R (R Z2302 u47 47) u61 61),Z3619⟩⟩,⟨⟨⟨Z176,Z3900,Z176,Z176⟩,(R u82 (R u65 Z864 65) 82),Z1547,(R u115 Z2682 115)⟩,⟨⟨Z400,Z3985,Z400,Z400⟩,(R u18 Z1083 18),(R u98 Z1841 98),Z2992⟩,⟨⟨Z560,Z4081,Z560,Z560⟩,Z1248,(R u34 Z2122 34),Z3439⟩,⟨Z719,Z1413,Z2338,Z3690⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3922,(R u65 Z225 65),(R u65 Z225 65)⟩,Z917,Z1617,(R Z2776 u53 53)⟩,⟨⟨(R u65 Z440 65),Z4015,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1129,(R u34 Z1910 34),Z3087⟩,⟨⟨(R Z614 u108 108),Z4125,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1288,Z2174,Z3498⟩,⟨(R u95 Z767 95),Z1440,Z2367,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3833,(R u65 Z28 65),(R u65 Z28 65)⟩,Z795,Z1501,(R (R (R (R Z2486 u104 104) u108 108) u111 111) u128 128)⟩,⟨⟨Z300,Z3950,Z300,Z300⟩,Z995,(R u98 Z1736 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z498,Z4041,Z498,Z498⟩,Z1187,(R u40 Z2029 40),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z646,Z4162,Z646,Z646⟩,Z1341,Z2235,Z3589⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R u65 Z117 65),(R u65 Z117 65)⟩,Z820,Z1532,(R u115 Z2636 115)⟩,⟨⟨(R u103 Z345 103),Z3971,(R u103 Z345 103),(R u103 Z345 103)⟩,(R u117 Z1053 117),Z1799,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z541,Z4063,Z541,Z541⟩,Z1218,Z2096,Z3337⟩,⟨Z678,Z1395,Z2320,Z3635⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3904,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z894 18),(R u127 (R u95 Z1583 95) 127),Z2699⟩,⟨⟨(R Z405 u104 104),Z3991,(R Z405 u104 104),(R Z405 u104 104)⟩,(R u18 Z1094 18),(R (R Z1875 u39 39) u53 53),Z2998⟩,⟨⟨Z571,Z4097,Z571,Z571⟩,Z1265,(R u34 Z2132 34),Z3456⟩,⟨Z723,Z1424,Z2344,Z3718⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3926,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u115 Z950 115),(R (R Z1630 u31 31) u64 64),(R u117 Z2787 117)⟩,⟨⟨(R u65 Z447 65),Z4019,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u55 Z1139 55),(R u34 Z1922 34),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z618,Z4131,Z618,Z618⟩,(R u18 Z1299 18),(R (R Z2196 u47 47) u59 59),Z3521⟩,⟨Z779,Z1447,Z2371,Z3763⟩⟩⟩,⟨⟨⟨⟨Z88,Z3841,Z88,Z88⟩,Z805,Z1507,(R u117 (R u115 Z2525 115) 117)⟩,⟨⟨Z314,Z3957,Z314,Z314⟩,(R u82 Z1000 82),(R u98 Z1742 98),(R (R Z2911 u104 104) u128 128)⟩,⟨⟨Z513,Z4047,Z513,Z513⟩,Z1196,Z2065,(R Z3229 u128 128)⟩,⟨⟨Z652,Z4166,Z652,Z652⟩,(R (R Z1363 u31 31) u59 59),Z2242,Z3595⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,(R u65 Z127 65),(R u65 Z127 65)⟩,Z824,Z1536,(R (R (R u115 Z2645 115) u119 119) u123 123)⟩,⟨⟨(R u40 Z363 40),Z3977,(R u40 Z363 40),(R u40 Z363 40)⟩,(R u117 Z1064 117),(R u34 Z1803 34),Z2966⟩,⟨⟨Z545,Z4069,Z545,Z545⟩,Z1225,Z2106,Z3357⟩,⟨Z702,Z1401,(R (R Z2328 u111 111) u125 125),Z3642⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3911,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z903 82),(R u127 (R u95 Z1592 95) 127),(R u117 Z2745 117)⟩,⟨⟨(R u1 Z414 1),Z3998,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1109 82),(R u117 Z1886 117),Z3007⟩,⟨⟨Z591,Z4115,Z591,Z591⟩,Z1274,(R u98 Z2148 98),Z3465⟩,⟨(R (R Z748 u31 31) u47 47),Z1429,Z2357,Z3730⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3932,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u115 Z962 115),(R u95 Z1637 95),Z2794⟩,⟨⟨Z455,Z4025,Z455,Z455⟩,(R Z1150 u31 31),(R u98 Z1938 98),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z625,Z4137,Z625,Z625⟩,(R u18 Z1306 18),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3540⟩,⟨Z783,(R (R Z1469 u31 31) u61 61),Z2377,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3854,(R u1 Z100 1),(R u1 Z100 1)⟩,Z812,Z1513,(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨(R u103 Z330 103),Z3961,(R u103 Z330 103),(R u103 Z330 103)⟩,(R u82 Z1010 82),(R u103 Z1777 103),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z524,Z4051,Z524,Z524⟩,Z1202,Z2077,Z3321⟩,⟨Z657,(R u95 Z1368 95),Z2283,Z3614⟩⟩,⟨⟨⟨Z139,Z3895,Z139,Z139⟩,(R u18 (R u1 Z838 1) 18),Z1541,(R u115 Z2678 115)⟩,⟨⟨Z385,Z3981,Z385,Z385⟩,Z1076,(R u34 Z1813 34),Z2978⟩,⟨⟨Z551,Z4075,Z551,Z551⟩,Z1229,(R Z2115 u97 97),Z3420⟩,⟨Z714,Z1406,Z2332,Z3661⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3917,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z910 82),(R u127 (R u95 Z1598 95) 127),(R (R (R u117 Z2750 117) u119 119) u125 125)⟩,⟨⟨(R u1 Z423 1),Z4011,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1119 82),(R u117 (R u103 Z1894 103) 117),Z3015⟩,⟨⟨Z605,Z4121,Z605,Z605⟩,Z1283,(R u98 Z2161 98),Z3491⟩,⟨(R u95 Z756 95),Z1436,Z2362,Z3739⟩⟩,⟨⟨⟨Z275,Z3939,Z275,Z275⟩,(R u18 Z971 18),(R u34 (R u1 Z1663 1) 34),Z2859⟩,⟨⟨(R Z483 u2 2),Z4031,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u95 Z1163 95),(R u103 Z1997 103),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z631,Z4145,Z631,Z631⟩,(R u82 Z1323 82),Z2226,Z3559⟩,⟨Z787,(R u95 Z1474 95),(R u40 Z2446 40),Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3820,(R u65 Z24 65),(R u65 Z24 65)⟩,Z792,Z1490,(R (R (R Z2483 u104 104) u108 108) u111 111)⟩,⟨⟨Z293,Z3945,Z293,Z293⟩,(R u18 Z983 18),(R u34 Z1720 34),(R u55 (R u40 Z2869 40) 55)⟩,⟨⟨Z491,Z4036,Z491,Z491⟩,(R Z1178 u119 119),(R u40 Z2025 40),Z3221⟩,⟨⟨Z638,Z4150,Z638,Z638⟩,(R u82 Z1332 82),Z2231,Z3578⟩⟩,⟨⟨⟨Z113,Z3863,Z113,Z113⟩,Z817,Z1520,(R u115 Z2623 115)⟩,⟨⟨(R u103 Z341 103),Z3966,(R u103 Z341 103),(R u103 Z341 103)⟩,Z1025,(R u103 Z1790 103),Z2948⟩,⟨⟨Z531,Z4058,Z531,Z531⟩,Z1214,Z2091,Z3328⟩,⟨Z665,(R u95 Z1384 95),Z2307,Z3620⟩⟩,⟨⟨⟨Z184,Z3901,Z184,Z184⟩,(R u82 (R u65 Z866 65) 82),Z1548,Z2690⟩,⟨⟨(R Z401 u104 104),Z3986,(R Z401 u104 104),(R Z401 u104 104)⟩,(R u18 Z1087 18),(R (R Z1850 u104 104) u108 108),Z2994⟩,⟨⟨Z562,Z4083,Z562,Z562⟩,Z1251,(R u34 Z2125 34),Z3445⟩,⟨Z720,Z1414,Z2339,Z3697⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3923,(R u65 Z226 65),(R u65 Z226 65)⟩,Z922,(R Z1627 u31 31),(R u117 Z2781 117)⟩,⟨⟨(R u65 Z441 65),Z4016,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1130,(R u40 (R u34 Z1916 34) 40),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R Z615 u108 108),Z4126,(R Z615 u108 108),(R Z615 u108 108)⟩,(R u18 Z1290 18),(R (R Z2191 u47 47) u59 59),Z3500⟩,⟨(R Z772 u111 111),Z1441,Z2368,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3835,(R u65 Z29 65),(R u65 Z29 65)⟩,Z796,Z1502,(R (R (R Z2487 u104 104) u108 108) u128 128)⟩,⟨⟨Z302,Z3951,Z302,Z302⟩,(R u82 Z997 82),(R u98 Z1737 98),(R (R Z2908 u104 104) u119 119)⟩,⟨⟨Z504,Z4042,Z504,Z504⟩,Z1190,(R u40 Z2031 40),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z648,Z4163,Z648,Z648⟩,Z1343,Z2236,Z3591⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,(R u65 Z118 65),(R u65 Z118 65)⟩,Z821,Z1533,(R (R (R u115 Z2641 115) u119 119) u123 123)⟩,⟨⟨(R u103 Z346 103),Z3972,(R u103 Z346 103),(R u103 Z346 103)⟩,Z1057,(R u40 (R u34 Z1800 34) 40),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z542,Z4064,Z542,Z542⟩,Z1222,Z2097,Z3339⟩,⟨Z694,Z1398,(R (R Z2323 u111 111) u125 125),Z3637⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3907,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 (R Z900 u2 2) 18),(R u127 (R u95 Z1586 95) 127),(R u117 Z2732 117)⟩,⟨⟨Z406,Z3995,Z406,Z406⟩,(R u82 Z1103 82),(R u103 Z1880 103),Z3001⟩,⟨⟨Z584,Z4099,Z584,Z584⟩,Z1267,(R u34 Z2134 34),Z3460⟩,⟨Z724,Z1426,Z2345,Z3719⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3929,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u115 Z952 115),(R (R Z1631 u31 31) u64 64),(R u117 Z2788 117)⟩,⟨⟨(R u65 Z449 65),Z4020,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u55 Z1142 55),(R u34 Z1924 34),Z3112⟩,⟨⟨Z621,Z4132,Z621,Z621⟩,(R u18 Z1302 18),Z2211,Z3524⟩,⟨Z780,Z1452,Z2374,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3847,(R u1 Z89 1),(R u1 Z89 1)⟩,Z807,Z1508,(R u34 (R u18 Z2551 18) 34)⟩,⟨⟨Z317,Z3958,Z317,Z317⟩,(R u82 Z1007 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2912⟩,⟨⟨Z518,Z4048,Z518,Z518⟩,Z1197,Z2067,Z3317⟩,⟨⟨Z653,Z4167,Z653,Z653⟩,(R (R Z1364 u31 31) u59 59),Z2243,Z3596⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,(R u65 Z128 65),(R u65 Z128 65)⟩,Z828,Z1538,(R (R (R u115 Z2646 115) u119 119) u123 123)⟩,⟨⟨Z380,Z3978,Z380,Z380⟩,(R u117 Z1065 117),(R u40 (R u34 Z1810 34) 40),Z2968⟩,⟨⟨Z546,Z4070,Z546,Z546⟩,Z1226,Z2109,Z3385⟩,⟨Z703,Z1402,Z2329,Z3644⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3914,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z906 82),(R u127 (R u95 Z1594 95) 127),(R (R (R u117 Z2747 117) u119 119) u125 125)⟩,⟨⟨(R u1 Z417 1),Z4000,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1113 82),(R u117 Z1888 117),Z3010⟩,⟨⟨Z593,Z4116,Z593,Z593⟩,Z1277,(R u98 Z2151 98),Z3467⟩,⟨(R (R Z749 u31 31) u47 47),Z1430,Z2358,Z3733⟩⟩,⟨⟨⟨Z244,Z3936,Z244,Z244⟩,(R u115 Z963 115),(R u95 Z1638 95),Z2805⟩,⟨⟨Z459,Z4026,Z459,Z459⟩,Z1156,(R u98 Z1948 98),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z626,Z4138,Z626,Z626⟩,(R u82 Z1316 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3543⟩,⟨Z784,(R (R Z1470 u31 31) u61 61),Z2380,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3858,(R u1 Z101 1),(R u1 Z101 1)⟩,Z813,Z1514,(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨Z331,Z3962,Z331,Z331⟩,(R u82 Z1011 82),(R u115 (R u103 Z1778 103) 115),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z525,Z4054,Z525,Z525⟩,Z1205,Z2080,Z3323⟩,⟨Z658,(R u95 Z1372 95),(R (R Z2297 u47 47) u61 61),Z3615⟩⟩,⟨⟨⟨Z158,Z3896,Z158,Z158⟩,(R u18 (R u1 Z840 1) 18),Z1542,(R u115 Z2679 115)⟩,⟨⟨Z387,Z3982,Z387,Z387⟩,(R u18 Z1077 18),(R u34 Z1815 34),Z2989⟩,⟨⟨Z554,Z4076,Z554,Z554⟩,Z1235,(R Z2116 u97 97),Z3432⟩,⟨Z715,Z1407,Z2333,Z3663⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3918,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z912 82),(R u127 (R u95 Z1599 95) 127),(R (R (R u117 Z2752 117) u119 119) u125 125)⟩,⟨⟨(R u1 Z424 1),Z4012,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1120 82),(R u117 Z1898 117),Z3016⟩,⟨⟨Z608,Z4122,Z608,Z608⟩,Z1285,(R u98 Z2163 98),Z3493⟩,⟨(R u95 Z758 95),Z1437,Z2363,Z3741⟩⟩,⟨⟨⟨Z277,Z3940,Z277,Z277⟩,(R u18 Z972 18),(R u34 (R u1 Z1666 1) 34),(R u55 (R u40 Z2862 40) 55)⟩,⟨⟨(R Z484 u2 2),Z4032,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u95 Z1166 95),(R (R (R (R u103 Z2005 103) u104 104) u111 111) u119 119),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z632,Z4146,Z632,Z632⟩,(R u82 Z1325 82),Z2227,Z3560⟩,⟨Z788,Z1478,(R u40 Z2450 40),Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3821,(R u65 Z25 65),(R u65 Z25 65)⟩,Z793,(R Z1498 u125 125),(R (R (R Z2484 u108 108) u111 111) u128 128)⟩,⟨⟨(R Z296 u66 66),Z3946,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z984 18),(R u34 (R Z1729 u2 2) 34),Z2898⟩,⟨⟨Z492,Z4039,Z492,Z492⟩,Z1182,(R u40 Z2026 40),Z3222⟩,⟨⟨Z643,Z4151,Z643,Z643⟩,(R u82 Z1334 82),Z2232,Z3579⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3864,(R u65 Z115 65),(R u65 Z115 65)⟩,Z818,Z1525,(R u115 Z2624 115)⟩,⟨⟨(R u103 Z342 103),Z3967,(R u103 Z342 103),(R u103 Z342 103)⟩,Z1037,(R u115 (R u103 Z1791 103) 115),Z2958⟩,⟨⟨Z532,Z4061,Z532,Z532⟩,Z1215,Z2093,Z3333⟩,⟨Z670,(R Z1391 u123 123),Z2309,Z3632⟩⟩,⟨⟨⟨Z185,Z3902,Z185,Z185⟩,(R u18 Z890 18),Z1549,Z2691⟩,⟨⟨(R Z403 u104 104),Z3987,(R Z403 u104 104),(R Z403 u104 104)⟩,(R u18 Z1088 18),Z1852,Z2995⟩,⟨⟨Z564,Z4085,Z564,Z564⟩,Z1259,(R u34 Z2128 34),Z3451⟩,⟨Z721,Z1415,Z2341,Z3706⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3924,(R u65 Z227 65),(R u65 Z227 65)⟩,Z934,(R (R Z1628 u31 31) u64 64),(R u117 Z2782 117)⟩,⟨⟨(R u65 Z443 65),Z4017,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u55 Z1133 55),(R u40 (R u34 Z1917 34) 40),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R Z616 u108 108),Z4129,(R Z616 u108 108),(R Z616 u108 108)⟩,(R u18 Z1293 18),(R (R Z2193 u47 47) u59 59),Z3505⟩,⟨Z777,Z1443,Z2369,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3837,(R u65 Z31 65),(R u65 Z31 65)⟩,Z797,Z1503,Z2488⟩,⟨⟨Z305,Z3952,Z305,Z305⟩,(R u82 Z998 82),(R u98 Z1739 98),(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨(R Z510 u66 66),Z4043,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1191,(R u40 (R Z2034 u39 39) 40),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z650,Z4164,Z650,Z650⟩,Z1349,Z2240,Z3593⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3874,(R u65 Z125 65),(R u65 Z125 65)⟩,Z822,Z1534,(R (R (R u115 Z2642 115) u119 119) u123 123)⟩,⟨⟨Z347,Z3973,Z347,Z347⟩,(R u117 Z1058 117),(R u34 Z1801 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z543,Z4065,Z543,Z543⟩,Z1223,Z2100,Z3341⟩,⟨Z695,Z1399,(R (R Z2325 u111 111) u125 125),Z3639⟩⟩,⟨⟨⟨Z194,Z3908,Z194,Z194⟩,(R u82 Z901 82),(R u127 (R u95 Z1588 95) 127),(R u117 Z2733 117)⟩,⟨⟨(R u1 Z408 1),Z3996,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1107 82),(R u117 (R u103 Z1881 103) 117),Z3003⟩,⟨⟨Z588,Z4101,Z588,Z588⟩,Z1268,(R u34 Z2135 34),Z3462⟩,⟨Z725,Z1427,Z2355,Z3722⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3930,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u115 Z953 115),(R u95 Z1633 95),(R u117 Z2789 117)⟩,⟨⟨(R u65 Z450 65),Z4023,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u55 Z1145 55),(R u98 Z1936 98),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z622,Z4133,Z622,Z622⟩,(R u18 Z1303 18),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3525⟩,⟨Z781,Z1453,Z2375,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3848,(R u1 Z91 1),(R u1 Z91 1)⟩,Z808,Z1509,(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨(R Z323 u39 39),Z3959,(R Z323 u39 39),(R Z323 u39 39)⟩,(R u82 Z1008 82),Z1746,Z2922⟩,⟨⟨Z519,Z4049,Z519,Z519⟩,Z1199,Z2070,Z3318⟩,⟨Z654,(R (R Z1366 u31 31) u59 59),Z2247,Z3602⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 (R u1 Z833 1) 18),Z1539,Z2647⟩,⟨⟨Z382,Z3979,Z382,Z382⟩,(R u117 Z1069 117),(R u40 (R u34 Z1811 34) 40),Z2971⟩,⟨⟨Z547,Z4071,Z547,Z547⟩,Z1227,(R Z2112 u97 97),Z3412⟩,⟨Z704,Z1403,Z2330,Z3649⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3915,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z907 82),(R u127 (R u95 Z1595 95) 127),(R (R (R u117 Z2748 117) u119 119) u125 125)⟩,⟨⟨(R u1 Z420 1),Z4009,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1114 82),(R u117 (R u103 Z1892 103) 117),Z3012⟩,⟨⟨Z594,Z4117,Z594,Z594⟩,Z1280,(R u98 Z2152 98),Z3488⟩,⟨(R (R Z750 u31 31) u47 47),Z1432,Z2359,Z3735⟩⟩,⟨⟨⟨Z247,Z3937,Z247,Z247⟩,Z964,(R u95 Z1640 95),(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨Z460,Z4027,Z460,Z460⟩,(R u95 Z1157 95),(R u98 Z1949 98),Z3177⟩,⟨⟨Z628,Z4139,Z628,Z628⟩,(R u82 Z1319 82),(R (R Z2222 u111 111) u123 123),Z3547⟩,⟨Z785,(R (R Z1471 u31 31) u61 61),Z2381,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3859,(R u1 Z102 1),(R u1 Z102 1)⟩,Z814,Z1515,(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨(R u103 Z333 103),Z3963,(R u103 Z333 103),(R u103 Z333 103)⟩,(R u82 Z1012 82),(R u103 Z1779 103),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z528,Z4055,Z528,Z528⟩,Z1210,Z2086,Z3324⟩,⟨Z659,(R u95 Z1378 95),(R (R Z2299 u47 47) u61 61),Z3616⟩⟩,⟨⟨⟨(R Z167 u2 2),Z3897,(R Z167 u2 2),(R Z167 u2 2)⟩,(R u82 (R u65 Z859 65) 82),Z1545,(R u115 Z2680 115)⟩,⟨⟨Z391,Z3983,Z391,Z391⟩,(R u18 Z1081 18),(R u98 Z1828 98),Z2990⟩,⟨⟨Z558,Z4077,Z558,Z558⟩,Z1236,Z2117,Z3434⟩,⟨Z716,Z1411,Z2335,Z3665⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3919,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z914 82),(R u95 Z1600 95),Z2753⟩,⟨⟨(R u1 Z426 1),Z4013,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1121 82),Z1905,Z3017⟩,⟨⟨Z612,Z4123,Z612,Z612⟩,Z1286,(R Z2166 u108 108),Z3495⟩,⟨Z761,Z1438,Z2364,Z3745⟩⟩,⟨⟨⟨Z282,Z3942,Z282,Z282⟩,(R u18 Z974 18),(R u34 (R u1 Z1668 1) 34),(R u55 Z2863 55)⟩,⟨⟨Z486,Z4033,Z486,Z486⟩,Z1167,(R (R (R (R u103 Z2008 103) u104 104) u111 111) u119 119),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z633,Z4147,Z633,Z633⟩,(R u82 Z1328 82),Z2228,Z3572⟩,⟨Z789,(R u95 Z1484 95),(R u40 Z2453 40),Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,Z794,Z1500,(R (R (R Z2485 u104 104) u111 111) u128 128)⟩,⟨⟨(R Z298 u66 66),Z3947,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z985 18),(R u98 Z1735 98),(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨Z497,Z4040,Z497,Z497⟩,Z1184,(R u40 Z2028 40),Z3223⟩,⟨⟨Z645,Z4152,Z645,Z645⟩,Z1337,Z2233,Z3582⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R u65 Z116 65),(R u65 Z116 65)⟩,Z819,Z1529,(R u115 Z2630 115)⟩,⟨⟨(R u103 Z344 103),Z3970,(R u103 Z344 103),(R u103 Z344 103)⟩,(R Z1046 u53 53),(R u115 Z1792 115),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z539,Z4062,Z539,Z539⟩,Z1217,Z2094,Z3335⟩,⟨Z671,Z1394,Z2311,Z3633⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3903,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u18 Z891 18),Z1550,Z2692⟩,⟨⟨(R Z404 u104 104),Z3988,(R Z404 u104 104),(R Z404 u104 104)⟩,(R u18 Z1089 18),(R (R Z1873 u39 39) u53 53),Z2997⟩,⟨⟨Z565,Z4095,Z565,Z565⟩,Z1260,(R u34 Z2131 34),Z3452⟩,⟨Z722,Z1423,Z2343,Z3716⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3925,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z940 u51 51),(R (R Z1629 u31 31) u64 64),(R u117 Z2783 117)⟩,⟨⟨(R u65 Z446 65),Z4018,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u55 Z1136 55),(R u40 (R u34 Z1918 34) 40),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R Z617 u108 108),Z4130,(R Z617 u108 108),(R Z617 u108 108)⟩,(R u18 Z1297 18),(R (R Z2195 u47 47) u59 59),Z3509⟩,⟨Z778,Z1445,Z2370,Z3762⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3840,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z804,Z1504,(R (R Z2511 u51 51) u53 53)⟩,⟨⟨Z308,Z3954,Z308,Z308⟩,(R u82 Z999 82),(R u98 Z1740 98),(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨Z512,Z4046,Z512,Z512⟩,Z1192,Z2064,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z651,Z4165,Z651,Z651⟩,(R Z1362 u31 31),Z2241,Z3594⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R u65 Z126 65),(R u65 Z126 65)⟩,Z823,Z1535,(R (R u115 Z2643 115) u119 119)⟩,⟨⟨Z353,Z3974,Z353,Z353⟩,(R u117 Z1059 117),(R u34 Z1802 34),Z2965⟩,⟨⟨Z544,Z4068,Z544,Z544⟩,Z1224,Z2103,Z3349⟩,⟨Z701,Z1400,(R (R Z2326 u111 111) u125 125),Z3641⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3909,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z902 82),(R u127 (R u95 Z1589 95) 127),(R u117 Z2736 117)⟩,⟨⟨(R u1 Z411 1),Z3997,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1108 82),(R u103 Z1882 103),Z3004⟩,⟨⟨Z590,Z4114,Z590,Z590⟩,Z1271,(R u34 Z2137 34),Z3463⟩,⟨(R (R Z747 u31 31) u47 47),Z1428,Z2356,Z3724⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3931,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u115 Z961 115),(R u95 Z1634 95),Z2793⟩,⟨⟨(R u65 Z452 65),Z4024,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u55 Z1148 55),(R u98 Z1937 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z624,Z4134,Z624,Z624⟩,(R u18 Z1305 18),(R (R Z2218 u108 108) u111 111),Z3539⟩,⟨Z782,Z1455,Z2376,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3849,(R u1 Z99 1),(R u1 Z99 1)⟩,Z810,Z1510,(R u34 (R u18 Z2560 18) 34)⟩,⟨⟨Z328,Z3960,Z328,Z328⟩,(R u82 Z1009 82),(R (R Z1769 u39 39) u51 51),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z522,Z4050,Z522,Z522⟩,Z1200,Z2076,Z3319⟩,⟨Z656,(R (R Z1367 u31 31) u59 59),Z2276,Z3613⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 (R u1 Z836 1) 18),Z1540,(R Z2670 u51 51)⟩,⟨⟨Z384,Z3980,Z384,Z384⟩,Z1070,(R u40 (R u34 Z1812 34) 40),Z2972⟩,⟨⟨Z548,Z4072,Z548,Z548⟩,Z1228,(R Z2114 u97 97),Z3417⟩,⟨Z705,Z1404,Z2331,Z3651⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3916,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z909 82),(R u127 (R u95 Z1597 95) 127),(R (R u117 Z2749 117) u119 119)⟩,⟨⟨(R u1 Z421 1),Z4010,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1115 82),(R u103 Z1893 103),Z3013⟩,⟨⟨Z599,Z4120,Z599,Z599⟩,Z1282,(R u98 Z2160 98),Z3489⟩,⟨(R u95 Z753 95),Z1433,Z2361,Z3737⟩⟩,⟨⟨⟨Z262,Z3938,Z262,Z262⟩,Z970,(R Z1658 u128 128),(R u55 (R (R (R Z2829 u39 39) u51 51) u53 53) 55)⟩,⟨⟨Z472,Z4030,Z472,Z472⟩,(R u95 Z1160 95),(R u98 Z1950 98),Z3196⟩,⟨⟨Z630,Z4140,Z630,Z630⟩,(R u82 Z1322 82),Z2224,Z3553⟩,⟨Z786,(R (R Z1473 u31 31) u61 61),Z2435,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3860,(R u1 Z103 1),(R u1 Z103 1)⟩,Z815,Z1516,(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨(R u103 Z335 103),Z3964,(R u103 Z335 103),(R u103 Z335 103)⟩,Z1021,(R u115 Z1780 115),Z2946⟩,⟨⟨Z529,Z4056,Z529,Z529⟩,Z1211,Z2088,Z3325⟩,⟨Z663,(R u95 Z1379 95),(R (R Z2300 u47 47) u61 61),Z3618⟩⟩,⟨⟨⟨Z172,Z3899,Z172,Z172⟩,(R u82 (R u65 Z862 65) 82),Z1546,(R u115 Z2681 115)⟩,⟨⟨Z396,Z3984,Z396,Z396⟩,(R u18 Z1082 18),(R u98 Z1829 98),Z2991⟩,⟨⟨Z559,Z4078,Z559,Z559⟩,Z1242,(R u34 Z2119 34),Z3437⟩,⟨Z718,Z1412,Z2337,Z3670⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3920,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 (R Z916 u66 66) 82),Z1606,Z2773⟩,⟨⟨(R u65 Z437 65),Z4014,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1126,(R u40 (R u34 Z1906 34) 40),Z3071⟩,⟨⟨(R Z613 u108 108),Z4124,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1287,Z2170,Z3496⟩,⟨(R u95 Z764 95),Z1439,Z2365,Z3756⟩⟩,⟨⟨⟨Z287,Z3943,Z287,Z287⟩,(R u18 Z981 18),(R u34 (R u1 Z1669 1) 34),(R u55 (R u40 Z2865 40) 55)⟩,⟨⟨Z488,Z4034,Z488,Z488⟩,(R u95 Z1169 95),(R (R (R (R u103 Z2009 103) u104 104) u111 111) u119 119),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z634,Z4148,Z634,Z634⟩,(R u82 Z1329 82),Z2229,Z3574⟩,⟨Z790,(R u95 Z1485 95),(R (R Z2458 u47 47) u64 64),Z3816⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
