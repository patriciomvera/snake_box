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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 136355683172466) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315267629) (lf 16443482325) (lf 3408193)) (node (lf 1140973577) (lf 7852204085) (lf 139103322218701) (lf 3375485)) (node (lf 32437673615371) (lf 68723839311901) (lf 13429734148748914294828) (lf 123155906297886)) (node (lf 123708011454621) (lf 1646729) (lf 2072701) (lf 126456320278586))) (node (node (lf 10134610055) (lf 97318524510351) (lf 16711868617) (lf 3342675)) (node (lf 5570256915) (lf 1396146124410372118) (lf 827491) (lf 119856431841296)) (node (lf 1286173) (lf 1532079) (lf 925801) (lf 1335363)) (node (lf 1482915) (lf 761933) (lf 3285391) (lf 14362001475))) (node (node (lf 2885902347) (lf 97318524526737) (lf 1558296054712582170) (lf 3490145)) (node (lf 99516339658901) (lf 66524816023577) (lf 128108608413863) (lf 119856968712216)) (node (lf 10805829775) (lf 614467) (lf 133605898215603) (lf 12886327360)) (node (lf 127005338427527) (lf 7584096329) (lf 3490077) (lf 138552827412566))) (node (node (lf 918828892453707914) (lf 92487031319405306755432466) (lf 68725718605853) (lf 3391859)) (node (lf 118209782145171) (lf 12685107371) (lf 136905372803241) (lf 123155772080156)) (node (lf 53328528777241) (lf 13490512007) (lf 139104664576213) (lf 119858981978166)) (node (lf 15637881001) (lf 133605092909203) (lf 3162419) (lf 15436914790)))) (node (node (node (lf 1204363) (lf 12684992683) (lf 188022327492678) (lf 3547567)) (node (lf 97317584773263) (lf 12685058227) (lf 139103053652125) (lf 3506557)) (node (lf 50031738707979) (lf 139101174472885) (lf 16980484301) (lf 131951999451166)) (node (lf 8265006124671624741008) (lf 14698520779) (lf 1711436585662906428) (lf 138550948364346))) (node (node (lf 40133852274697) (lf 11745452199) (lf 15101239449) (lf 3490135)) (node (lf 12013707411) (lf 828762948696850582) (lf 1876195) (lf 131951059927056)) (node (lf 121506840682651) (lf 1433759) (lf 132506990739632) (lf 14631067738)) (node (lf 1482925) (lf 15906480331) (lf 3449251) (lf 16107044931))) (node (node (lf 13624254603) (lf 132504104607919) (lf 120960977617098) (lf 3195235)) (node (lf 17044108140551) (lf 106115288604825) (lf 127558852591782) (lf 131951596797976)) (node (lf 18144022470681) (lf 11953940565911115726914) (lf 1099011914909499570) (lf 15033811040)) (node (lf 1384489) (lf 63228026200147) (lf 3490079) (lf 126458467762266))) (node (node (lf 96216999387275) (lf 133603213631667) (lf 105181121531399715324264476) (lf 3277173)) (node (lf 10330428900450345598996) (lf 102816351084699) (lf 9150666052578913616040) (lf 133051376877596)) (node (lf 35736342700049) (lf 15503777927) (lf 139104933028021) (lf 126456051843126)) (node (lf 11745468587) (lf 1744981) (lf 3359031) (lf 16242221170)))) (node (node (node (lf 1006706695) (lf 11879686285) (lf 14430134471) (lf 3293509)) (node (lf 792721505079361672) (lf 16443220149) (lf 1843297) (lf 85771570872336)) (node (lf 102814874558603) (lf 139100905906333) (lf 139104396091565) (lf 1425443)) (node (lf 811043) (lf 1794251) (lf 139104664395965) (lf 123158187999296))) (node (node (lf 110511187435657) (lf 792729753094504590) (lf 16711950489) (lf 3440987)) (node (lf 14161207443) (lf 35737953558569) (lf 1892455) (lf 85772107743256)) (node (lf 8117414157133615939724) (lf 11806208974138999439392) (lf 64329148424243) (lf 16107462768)) (node (lf 1368103) (lf 13624729743) (lf 3178773) (lf 119861129461846))) (node (node (lf 11476885643) (lf 106114751733905) (lf 120410617757850) (lf 3178861)) (node (lf 30238650327059) (lf 9150449853405433495704) (lf 66527500755017) (lf 86871887822876)) (node (lf 18144022437905) (lf 1745101) (lf 66528306159701) (lf 16107552880)) (node (lf 3288670217) (lf 102157552558725185994768402) (lf 3260709) (lf 138553095848026))) (node (node (lf 10671497359) (lf 8929061901273753084066) (lf 123709890977949) (lf 3375481)) (node (lf 1269787) (lf 35738222026781) (lf 15235375275) (lf 10940039198)) (node (lf 123705863954589) (lf 598087) (lf 2039929) (lf 138550679928886)) (node (lf 12550758539) (lf 6241820693) (lf 3522871) (lf 16913309820)))) (node (node (node (lf 2617368583) (lf 15906218125) (lf 14430150809) (lf 3342663)) (node (lf 1812127763) (lf 11437233557518980268054) (lf 1859683) (lf 102264245534736)) (node (lf 120409073868947) (lf 1581239) (lf 1974385) (lf 12482723875)) (node (lf 1859747) (lf 1679437) (lf 139104060407996) (lf 131954281152576))) (node (node (lf 2885787659) (lf 35737416572945) (lf 1117015867118911640) (lf 3318163)) (node (lf 7748434236364146507923) (lf 66524279136281) (lf 6913024071) (lf 102264782405656)) (node (lf 1288047087694594070) (lf 1441187618644951072) (lf 1666395090623021106) (lf 16644333688)) (node (lf 127005338443943) (lf 1622158) (lf 3424537) (lf 126458199326806))) (node (node (lf 42333143965709) (lf 1466419) (lf 68725987057755) (lf 3211631)) (node (lf 100615582834835) (lf 1414163272303001626) (lf 132506789404841) (lf 105563585773596)) (node (lf 53328528793617) (lf 1630279) (lf 112434676557187076642734132) (lf 102266795671606)) (node (lf 11342766217) (lf 120410819158163) (lf 3309863) (lf 131956428636256))) (node (node (lf 10671480967) (lf 3825639475) (lf 121510733389981) (lf 3506553)) (node (lf 32437539397643) (lf 68723570860061) (lf 15839346858) (lf 105563719991326)) (node (lf 106113677893785) (lf 1646791) (lf 206716307046456) (lf 119859250413626)) (node (lf 3020251149) (lf 16443416787) (lf 3506491) (lf 138553901154406))))) (node (node (node (node (node (lf 1138823) (lf 138554706460786) (lf 1138823) (lf 1138823)) (lf 7315365933) (lf 14832803989) (lf 3440961)) (node (lf 3288473615) (lf 4094074901) (lf 123709890863261) (lf 3391869)) (node (lf 50029859659787) (lf 106115557187741) (lf 16980517101) (lf 10604027934)) (node (lf 106113677861009) (lf 1663051) (lf 68727329235005) (lf 131953878499386))) (node (node (lf 11208351879) (lf 11879702695) (lf 14430052505) (lf 3359063)) (node (lf 5570453523) (lf 12282388647) (lf 860261) (lf 123154966773776)) (node (lf 51131384569877) (lf 1532063) (lf 7584161841) (lf 14362001443)) (node (lf 1417385) (lf 893005) (lf 3293443) (lf 14630469699))) (node (node (lf 5033385995) (lf 132503030849709) (lf 1558295504352788506) (lf 3514795)) (node (lf 117108525703317) (lf 66524279021593) (lf 127008828350631) (lf 123155503644696)) (node (lf 10671579279) (lf 680003) (lf 134156727894226) (lf 1425475)) (node (lf 6715398561535624495238) (lf 6510157841) (lf 3359007) (lf 123159932829786))) (node (node (lf 1171471) (lf 133602945179827) (lf 68725987057749) (lf 3424627)) (node (lf 7896026202252887867526) (lf 103916399648939) (lf 132506789159081) (lf 15369207836)) (node (lf 35736342732817) (lf 127008023060679) (lf 139104664576181) (lf 123157516910646)) (node (lf 8560118009301034123400) (lf 133605361344659) (lf 3277107) (lf 16107044965)))) (node (node (node (lf 1335435) (lf 11611234445) (lf 188022327492630) (lf 3178821)) (node (lf 97317584773261) (lf 12148170901) (lf 9298167940976811344076) (lf 3539325)) (node (lf 120407194837147) (lf 106115557073053) (lf 16980484269) (lf 133051511095326)) (node (lf 319523) (lf 1679563) (lf 1711436585126035516) (lf 12885450816))) (node (node (lf 40134926082057) (lf 96218744414351) (lf 16711852185) (lf 3539287)) (node (lf 14161191059) (lf 1515577) (lf 1908965) (lf 133050571571216)) (node (lf 6936696433977169445004) (lf 864793395251757214) (lf 16175169712) (lf 15033720928)) (node (lf 1876141) (lf 13758980237) (lf 3514795) (lf 16241279043))) (node (node (lf 10403045515) (lf 132503030849681) (lf 990912328639266970) (lf 3228003)) (node (lf 30238650343447) (lf 136902151184537) (lf 127008761233574) (lf 133051108442136)) (node (lf 18144022470673) (lf 1679561) (lf 133605831098546) (lf 1425509)) (node (lf 3288670247) (lf 63228026216531) (lf 3522847) (lf 131956025983066))) (node (node (lf 9731956875) (lf 133602945163411) (lf 123709890978005) (lf 3309941)) (node (lf 10330428896601853558792) (lf 1548349) (lf 15906660555) (lf 136349911810076)) (node (lf 53328528744465) (lf 127008023044231) (lf 9298276040563618513076) (lf 131953610063926)) (node (lf 11611234443) (lf 6241820755) (lf 3408183) (lf 16643981413)))) (node (node (node (lf 2617319431) (lf 15906250925) (lf 118211594469526) (lf 3162439)) (node (lf 1204243) (lf 16443154581) (lf 6510321697) (lf 86871082516496)) (node (lf 120407060603019) (lf 7084401006900703232156) (lf 9298240007367613317292) (lf 1425571)) (node (lf 1368227) (lf 14698504331) (lf 139104597410012) (lf 12885729344))) (node (node (lf 900812294115631238) (lf 1450033) (lf 16711753881) (lf 3490139)) (node (lf 12013756563) (lf 35737953558553) (lf 7047274595) (lf 86871619387416)) (node (lf 8117414155484147122316) (lf 1441187618913452080) (lf 1666395641519816786) (lf 16241279011)) (node (lf 56628540153895) (lf 1654982) (lf 3227925) (lf 123159664394326))) (node (node (lf 13624369291) (lf 132503030800529) (lf 1810525) (lf 3244397)) (node (lf 30238650327047) (lf 1531963) (lf 66527500754985) (lf 11678220316)) (node (lf 35736342749209) (lf 1876173) (lf 68727597867061) (lf 16241770610)) (node (lf 7046832169) (lf 102158438002440724053245970) (lf 3309861) (lf 15033213024))) (node (node (lf 11745239183) (lf 8929061900174174208146) (lf 139103053766869) (lf 3408249)) (node (lf 32437673631771) (lf 68723839311931) (lf 15839543498) (lf 11678236702)) (node (lf 123705863954577) (lf 860233) (lf 206716307144808) (lf 105565599039546)) (node (lf 6862972516324592599178) (lf 7852433429) (lf 3359035) (lf 131956831289446)))) (node (node (node (lf 2617434119) (lf 8707709976289488486540) (lf 15101255881) (lf 3260747)) (node (lf 3422740499) (lf 1396146674501828646) (lf 13060754226330580041762) (lf 105562780467216)) (node (lf 120409073868939) (lf 1581231) (lf 7584194665) (lf 12483584058)) (node (lf 368681) (lf 630859) (lf 1139544861982818492) (lf 133053792796736))) (node (node (lf 1812062219) (lf 62126769446953) (lf 1794139) (lf 3375457)) (node (lf 46731190542357) (lf 35737953542169) (lf 6913024039) (lf 105563317338136)) (node (lf 1288047087694594062) (lf 12953559217) (lf 134706483716307) (lf 16912449571)) (node (lf 127005875314855) (lf 13557612686) (lf 3490073) (lf 131955757547606))) (node (node (lf 95118293082253) (lf 63225878470707) (lf 53332555816989) (lf 3244399)) (node (lf 118207768879251) (lf 1414163272302936090) (lf 136904835915977) (lf 10469531676)) (node (lf 53330676293663) (lf 12027736542807803314182) (lf 139104933028083) (lf 105565330604086)) (node (lf 15637749927) (lf 133604958691475) (lf 3244331) (lf 133055940280416))) (node (node (lf 11745222791) (lf 4094074931) (lf 139103053766813) (lf 3539321)) (node (lf 50031738724379) (lf 68723839311925) (lf 129757540335786) (lf 10603749406)) (node (lf 123705863938201) (lf 15638012103) (lf 16712114409) (lf 123157785346106)) (node (lf 7315234859) (lf 1810645) (lf 3522875) (lf 133057014022256))))) (node (node (node (node (node (lf 1204359) (lf 138555109113976) (lf 1204359) (lf 1204359)) (lf 7315234829) (lf 16443416725) (lf 3506497)) (node (lf 1140957193) (lf 7852236853) (lf 139103322218653) (lf 3416479)) (node (lf 50031738740763) (lf 139100906021021) (lf 16175177933) (lf 15369224222)) (node (lf 123705863905425) (lf 1486237360156401730) (lf 1711436585663037532) (lf 133053390143546))) (node (node (lf 13355835527) (lf 97318524477583) (lf 16711868569) (lf 3408215)) (node (lf 10134659219) (lf 12282388631) (lf 893029) (lf 15369109520)) (node (lf 85837127537679366701088780) (lf 1499311) (lf 925745) (lf 14362632278)) (node (lf 1482921) (lf 7315496973) (lf 3326211) (lf 15033172035))) (node (node (lf 5033517067) (lf 97318524493969) (lf 121510733439179) (lf 3539297)) (node (lf 1237015) (lf 106115288703129) (lf 127558852821190) (lf 15369175064)) (node (lf 720663361889681550) (lf 811075) (lf 134156727894194) (lf 14362722390)) (node (lf 8486285992611741450374) (lf 7584096273) (lf 3408159) (lf 14630559834))) (node (node (lf 17043571204107) (lf 133603213615283) (lf 68725987057741) (lf 3506547)) (node (lf 7896026205551422750854) (lf 12550824107) (lf 8855486620552901755048) (lf 126454307012636)) (node (lf 53328528777233) (lf 15503909063) (lf 134706483601589) (lf 12214640694)) (node (lf 1400875) (lf 981902380739747986) (lf 3309875) (lf 16108003440)))) (node (node (node (lf 1335443) (lf 15906218155) (lf 188022327394326) (lf 3195205)) (node (lf 720655664502898824) (lf 16443154611) (lf 9298154428528259072156) (lf 3383707)) (node (lf 102814874558611) (lf 139101174472861) (lf 15906480301) (lf 136350046027806)) (node (lf 352291) (lf 14698520779) (lf 139104664527069) (lf 117660629778496))) (node (node (lf 84122371432583) (lf 11745452175) (lf 16711950537) (lf 3359067)) (node (lf 10403111059) (lf 35737953558581) (lf 1941733) (lf 136349106503696)) (node (lf 8117288054694580748428) (lf 1581121) (lf 16175136944) (lf 15436374118)) (node (lf 1876149) (lf 15906611405) (lf 3547567) (lf 16643981379))) (node (node (lf 11476787339) (lf 106114751766673) (lf 120960977617050) (lf 3309923)) (node (lf 47830836387863) (lf 7084382990303170461848) (lf 1908841) (lf 136349643374616)) (node (lf 35736342749213) (lf 1745097) (lf 2007157) (lf 1876142)) (node (lf 7046766631) (lf 63227757748243) (lf 3178789) (lf 133055537627226))) (node (node (lf 96216999387271) (lf 133603213598867) (lf 123709890977997) (lf 3342709)) (node (lf 10330428900450345598984) (lf 35738222026805) (lf 15906660523) (lf 138548935098396)) (node (lf 53330676293657) (lf 1035945575462789254) (lf 9150688575524852891828) (lf 133053121708086)) (node (lf 12550791339) (lf 7852433491) (lf 3424567) (lf 16644874360)))) (node (node (node (lf 4764803079) (lf 12684992653) (lf 15101255893) (lf 3211591)) (node (lf 1812111379) (lf 9002857885867424759956) (lf 193520556802080) (lf 11678122000)) (node (lf 120409073885339) (lf 9298023808194401697964) (lf 925799) (lf 12214255651)) (node (lf 1400995) (lf 1663115) (lf 139104597409980) (lf 15369502784))) (node (node (lf 1138699) (lf 35737416605713) (lf 1117015867253227720) (lf 3539291)) (node (lf 14161240211) (lf 66524816023607) (lf 7047274567) (lf 11678187544)) (node (lf 8117414157133615890572) (lf 1441187618913452064) (lf 1666395641519816754) (lf 16241680498)) (node (lf 56628540137479) (lf 13557612686) (lf 3277077) (lf 14362124374))) (node (node (lf 13624500363) (lf 132504104607889) (lf 53332555817045) (lf 3309933)) (node (lf 47830836371463) (lf 33539064487963) (lf 136905372803303) (lf 100066027552796)) (node (lf 53328528793625) (lf 1876181) (lf 112434528969722038816768052) (lf 16644423800)) (node (lf 11879653543) (lf 133605092925651) (lf 3326245) (lf 15369764960))) (node (node (lf 10671480971) (lf 8929061901273685835922) (lf 121510733455517) (lf 3424633)) (node (lf 50029859676187) (lf 68723570860085) (lf 15839543466) (lf 100066161770526)) (node (lf 123708011454623) (lf 598025) (lf 1693419988130267192) (lf 12482797626)) (node (lf 3288703019) (lf 1745107) (lf 3391803) (lf 133056342933606)))) (node (node (node (lf 4764917767) (lf 97318524510375) (lf 16711950551) (lf 3342667)) (node (lf 5570224147) (lf 1396146674501828630) (lf 16309346531) (lf 9664225296)) (node (lf 6862900449933387776138) (lf 1581215) (lf 925805) (lf 12885426211)) (node (lf 10773348927599370633250) (lf 6241755211) (lf 3162371) (lf 136352327729216))) (node (node (lf 2885804043) (lf 62126769446929) (lf 1558296054712647754) (lf 3408225)) (node (lf 10182981059645553156114) (lf 66524816023605) (lf 6912794663) (lf 10201096216)) (node (lf 1288047087694561294) (lf 869298094524989600) (lf 134706483716275) (lf 12215238710)) (node (lf 127004935774343) (lf 7584096333) (lf 3522841) (lf 133055269191766))) (node (node (lf 112710479126669) (lf 63225610002451) (lf 68725718605909) (lf 3285391)) (node (lf 118207768879239) (lf 1414162721943142426) (lf 136904835915945) (lf 117658213859356)) (node (lf 18143888220177) (lf 14430052551) (lf 136905641320661) (lf 12214362166)) (node (lf 12416589993) (lf 133605361377491) (lf 3309867) (lf 136354475212896))) (node (node (lf 11745353871) (lf 3557187605) (lf 139103322218709) (lf 3187075)) (node (lf 32437673615379) (lf 35738221912093) (lf 15168258218) (lf 117658348077086)) (node (lf 106113677893777) (lf 13490512009) (lf 16712114361) (lf 12483076154)) (node (lf 4094042157) (lf 2007253) (lf 3350935) (lf 136355548954736))))) (node (node (node (node (lf 1335431) (lf 11879686315) (lf 1761367) (lf 3522881)) (node (lf 3288473609) (lf 12416622771) (lf 139103053717661) (lf 3441021)) (node (lf 50031738707987) (lf 106115557138589) (lf 16175177901) (lf 126454441230366)) (node (lf 123708011454617) (lf 1486229663507824650) (lf 1711436585663037500) (lf 136351925076026))) (node (node (lf 13356032135) (lf 11879702671) (lf 16711950549) (lf 3424599)) (node (lf 10403094675) (lf 12282290327) (lf 958565) (lf 126453501706256)) (node (lf 85837127663781805736280076) (lf 1499295) (lf 16175169768) (lf 14630469667)) (node (lf 1876137) (lf 14832738507) (lf 3350935) (lf 15435874371))) (node (node (lf 10403029131) (lf 132503030849705) (lf 120410684874907) (lf 3162467)) (node (lf 17044108140563) (lf 136902151184565) (lf 127558852821158) (lf 126454038577176)) (node (lf 1318945) (lf 630857) (lf 134156727763122) (lf 14631157850)) (node (lf 8486322021408760414342) (lf 1728595) (lf 3440927) (lf 15369715802))) (node (node (lf 17043571204103) (lf 133602810945683) (lf 68725987057693) (lf 3539315)) (node (lf 10330320810210796666888) (lf 12550758555) (lf 9150634525732254580904) (lf 131951865233436)) (node (lf 53330676293661) (lf 14430036103) (lf 139104933028053) (lf 15369420854)) (node (lf 1342096881098178570) (lf 1089988771796639890) (lf 3326259) (lf 16241279077)))) (node (node (node (lf 89070240874630) (lf 12685025453) (lf 1540278906820018198) (lf 3260741)) (node (lf 792721505079378056) (lf 16443187381) (lf 9298167940976408625308) (lf 83572547584016)) (node (lf 120407060603027) (lf 139100905971869) (lf 139104396091597) (lf 138549069316126)) (node (lf 417827) (lf 13758980235) (lf 139104664527037) (lf 119859653066816))) (node (node (lf 92919001391241) (lf 11745419407) (lf 15101141145) (lf 3391835)) (node (lf 12013723795) (lf 66524279136309) (lf 2007269) (lf 138548129792016)) (node (lf 8117414157133615939732) (lf 35738222010417) (lf 1990771) (lf 16107044899)) (node (lf 1026919682631073954) (lf 15906480269) (lf 3383707) (lf 16912449603))) (node (node (lf 13624270987) (lf 132503030833297) (lf 120960977551514) (lf 3342691)) (node (lf 47832447000599) (lf 9150449853405433594008) (lf 66528037642343) (lf 138548666662936)) (node (lf 53328528793629) (lf 1876169) (lf 68727597867123) (lf 15436464230)) (node (lf 3825606697) (lf 63228026183699) (lf 3227941) (lf 136354072559706))) (node (node (lf 9731956871) (lf 6863008549520194945170) (lf 139103322218715) (lf 3252619)) (node (lf 6789122479188201341064) (lf 35738222026797) (lf 15906463915) (lf 10603487262)) (node (lf 53330676293649) (lf 1646665) (lf 9298276040562678857908) (lf 136351656640566)) (node (lf 11745452171) (lf 5704933397) (lf 3506487) (lf 16912449637)))) (node (node (node (lf 1543626759) (lf 15906349229) (lf 16711868629) (lf 3293511)) (node (lf 3422724115) (lf 1499191) (lf 15101296800) (lf 100065222246416)) (node (lf 120407194820755) (lf 1581243) (lf 24562761830) (lf 12215148598)) (node (lf 1466531) (lf 14698504331) (lf 139104597278908) (lf 126456722931776))) (node (node (lf 1006739467) (lf 62126769446957) (lf 1117010369560772760) (lf 3277149)) (node (lf 14161436819) (lf 66524279136297) (lf 7047274535) (lf 100065759117336)) (node (lf 1302559) (lf 1441187618913386528) (lf 1666395641519685682) (lf 16643981347)) (node (lf 10847144904496058220550) (lf 1654926) (lf 3375385) (lf 15369683030))) (node (node (lf 1155085) (lf 7084346957107568115856) (lf 53332555817037) (lf 3342701)) (node (lf 47832447049751) (lf 1414163272303001642) (lf 132506789404873) (lf 102265050841116)) (node (lf 35736342749201) (lf 125358554317000) (lf 112434676543674628493180980) (lf 16912859260)) (node (lf 12416524455) (lf 133605361361107) (lf 3162407) (lf 126458870415456))) (node (node (lf 11745222795) (lf 1482805) (lf 139103053766861) (lf 3449251)) (node (lf 32437539397651) (lf 68723570860077) (lf 129757540335786) (lf 102265185058846)) (node (lf 88521223381137) (lf 7047028745) (lf 206716307144760) (lf 117660227125306)) (node (lf 4094009387) (lf 14832804051) (lf 3440955) (lf 136354877866086)))) (node (node (node (lf 4765048839) (lf 11879702699) (lf 15101255833) (lf 3162451)) (node (lf 3422773267) (lf 1396146674501730326) (lf 1089997568963535010) (lf 117657408552976)) (node (lf 8043618172539877081226) (lf 1532087) (lf 7584194609) (lf 12886237248)) (node (lf 1417379) (lf 7315497035) (lf 3187075) (lf 138551351017536))) (node (node (lf 5033287691) (lf 106114751783085) (lf 1558296054712647706) (lf 3440993)) (node (lf 86321931657363) (lf 66524816023593) (lf 128108608643271) (lf 117657945423896)) (node (lf 1288046537603203086) (lf 581699) (lf 134706483585203) (lf 12483674170)) (node (lf 127005875364007) (lf 6510190609) (lf 3391773) (lf 136353804124246))) (node (node (lf 918828891648401546) (lf 92484965266054652776169490) (lf 68725718605901) (lf 3359091)) (node (lf 118208171532435) (lf 12685107379) (lf 136905372803273) (lf 119857237147676)) (node (lf 35736342732825) (lf 15503794375) (lf 136905641320629) (lf 117659958689846)) (node (lf 15637815465) (lf 120410953375891) (lf 3326251) (lf 138553498501216))) (node (node (lf 6420178585566483398790) (lf 7852171315) (lf 123709890928797) (lf 3219847)) (node (lf 50029859659795) (lf 68723839311917) (lf 1941613) (lf 119857371365406)) (node (lf 123705863938193) (lf 1908937) (lf 136905574121656) (lf 15369453626)) (node (lf 3288702989) (lf 1745045) (lf 3375425) (lf 138554572243056))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x201e34a823d0e81 0x14543a780730d4d 0x1d3c28a87509013 0x203634685c29017) (w 0x204609c880f8bfe 0x17fa409c04d076d 0x41409c48158d1a 0x206603983b6902f)) (q (w 0x1812303c5ad0c0d 0x206e2e483390b56 0x180c40ec6770ce9 0x208619c8575103f) (w 0x1312411c1050ef5 0x108c1ab4825893a 0x20a633b863e904f 0x4143c0482b8cea))) (q (q (w 0x203431d482d8f92 0x20c603183b6905f 0x17ca419c68d0c75 0x20d631d85f38d1a) (w 0x67430886390ba5 0xe4422448378692 0x20ee1ac83b29073 0x13a241ec3650765)) (q (w 0x16ac33c483f83b6 0x210e02583b69083 0x172a422c38b076d 0xf1435645cb8b5a) (w 0x8c1dc48478fba 0x1f2c22d86e69093 0x213606b88169097 0xee2427c2f10dcd)))) (q (q (q (w 0xd64204485186b2 0x1bcc0f686f690a7 0x215e03883b890ab 0x56c42cc1050275) (w 0x56c0ab86a290b7 0x65c136800e90bb 0x178633e85e090bf 0xcca430c2b50535)) (q (w 0xa3c2b7433385e6 0x554065813c851f 0xa1e143826e90c7 0xb5c432c5f30bfd) (w 0x219e0ad82f3066a 0x1e3c3c8846f0f3d 0x21ae281852690d3 0x125a2d9c66f0b65))) (q (q (w 0x6fc263486d830e 0x21c62ad854690df 0x4f2439c50309e5 0x18f243ac337101e) (w 0x1bca43bc6830d0a 0x1c0243cc31d0636 0x1c94007487b82f6 0x21fe03e873c90fb)) (q (w 0x1902440c5af0d01 0x221630288838c86 0x170a2f6c5a90bd9 0x1a1430048879102) (w 0x222e19b88898d06 0x22360878113001d 0x18ec447c68d0c59 0x224e2d585f89123))))) (q (q (q (q (w 0x17142fac6850be9 0x224e4498632912b 0x225e38d888d0ef1 0x444394c729001d) (w 0x44644b8115021a 0x3a08ac88f0d01 0x1cac007471f8e3e 0x1c6e38d800e8e57)) (q (w 0x10a41ab8481092d 0x11f41ab4897885e 0xe2422748998902 0x1064413489b88ee) (w 0x22763e38896904f 0x15da44fc68d0bd1 0x207c2bb48419082 0x228e44f85fe9143))) (q (q (w 0x17ba452c25905b1 0x172414f88a78b56 0x12b425785929153 0x22b633b86269157) (w 0x22c620688af8b8e 0x19c4459c68d0c45 0x22de2f685c6916b 0x3a072c0ad01c9)) (q (w 0x210431447178e2e 0x1d7c15a87be9083 0x11dc1ab48b98f1a 0x22f634286829177) (w 0x188a2d5c5ab0b91 0xad43ee45c9902a 0x178a40ac7630f22 0x16862e882610b42)))) (q (q (q (w 0x17463db8725035d 0x16522f1c60b0691 0x1752392c4ad095e 0x10322d3c19d0b4e) (w 0x12bc2a245d58c46 0x221419b46238952 0x230603a871e917f 0xa8416c85f50bd5)) (q (w 0x23162ad85449187 0x13d2463c051001d 0x1a1431748c9893a 0x10fc466c6251197) (w 0x23461b283b8919f 0xd5a469c35d0771 0x235624b83b3074e 0x1bcc3a288b10279))) (q (q (w 0x23661e587c891af 0x236e17982f10dd9 0x23763c082f10dc9 0x237e37482f10f09) (w 0x238636983010ead 0x3a471c81b0279 0x12bc2a148e58e26 0x143427b48e78952)) (q (w 0x71227bc38b03d2 0xdfc29641c58326 0x82410b84f891d3 0x23b61b483b891d7) (w 0xb3a477c4cd0a59 0x198a167c2d1034a 0x198e2fb82d18cee 0xcd2478c68d0cbd)))))) (q (q (q (q (q (w 0x23d62c488f39112 0x23de33086850bd5 0x15e2440c8810cbd 0xf143dd48f98ce2) (w 0x16242d4868691f7 0x219416c45a98cea 0x23f633e859c8ceb 0x23fe0ce80010b9a)) (q (w 0x15da480c4cd0ae9 0x153c38649038aa2 0x19863428660920b 0x197e2d7865f0a69) (w 0xca483c4ff0a4d 0x241438740338702 0x167c2ce8000920b 0x167e1c983b68b3b))) (q (q (w 0x1b32484c54f0a6d 0x1d02485c2b3056a 0x1d62486c73d056a 0x16b42fd490f8566) (w 0x17ee15c85768b5b 0x127e0cc84a9093d 0xeda488c5f30d01 0x13c27e49138722)) (q (w 0x133c47c4915809a 0x245e28184f491f3 0x165a48cc54d0a69 0x164a48dc54d05d6) (w 0xf14384491d8a06 0x248615a86f8923f 0x14e2491c8fb0d3d 0x11cc45d492584b6)))) (q (q (q (w 0xeca493c4491177 0x228c14e492986ba 0x166414885929257 0x24be12d82d8925b) (w 0x149a498c35f0771 0x10042cc493389ae 0x182c33e861e926b 0x1e403e88e48c3f)) (q (w 0x24e61c88450926f 0x78a49dc5670b2d 0x1d420f1c37d06f6 0xae43ce437d900e) (w 0xd7420a8356927b 0xfd41ab493f8826 0x250e1ee84509283 0x113a4a2c3650775))) (q (q (w 0x11b41ab494788da 0x252e23684489293 0xd5a4a6c2f90db1 0x1f41db494f87f6) (w 0x1e603c88c092a3 0x149c29581df09cd 0xff41c083569183 0x105420d835692a7)) (q (w 0x255e1b3841292ab 0xd5a4acc171092d 0xde41ab495b885a 0x11ae235894892bb) (w 0x162a1dac0210769 0x182a2d7c5af0d02 0x182e1a4800111fa 0x16462c882910add))))) (q (q (q (q (w 0x112247ec3fd0b25 0xacc35a494987ea 0x22fc24a495f8e7a 0x25862008542917f) (w 0xeca4b1c3d7089a 0x11bc2cb49658722 0x25a61bc841292cf 0x243414e88a30671)) (q (w 0x25ae39e87410eaa 0x16522d0c5a10339 0x20bc24a42e185c2 0x4e24b7c13912db) (w 0x1a142e24971819a 0x25d644a813a92e7 0x25de179815705b2 0xb6a4bcc49d0a85))) (q (q (w 0x22dc09e497b912a 0xc0419a497d853a 0x2606450833492ff 0x16be21e85af0c59) (w 0x18ba4c1c4d50a59 0x110440b897392e6 0x10a41ab4985820a 0x8cc4774987885e)) (q (w 0x262619c857911df 0x109c4ad498b8582 0x2636079813892b7 0x263e347814b0d61) (w 0x11024c8c3650825 0x14c421499388b2 0x210e448849480a7 0x190c3324891887e)))) (q (q (q (w 0x18724cac6330a66 0x41c385a50bfa 0x266628484f2932f 0x229c314499b8716) (w 0xa724cec29d114f 0x267e09c88b7916e 0x12524d0c5030ead 0xa82313c6271052)) (q (w 0x190432185ef097a 0x22bc09e482981ae 0x22c409c49a38816 0x131a4d2c0d71163) (w 0x1b4a4d3c1bb09b2 0x4cc36949a9829e 0x16142c3846105d6 0x11644d0880a9357))) (q (q (w 0x1a3431d8495135b 0x1bcc39f88170b86 0x26be18286d28b87 0x26c622c845b0eae) (w 0x18ec414868d0ba9 0x131a2eac0d7092a 0x5542e14829804e 0x26b444845c38de6)) (q (w 0x16942fe862107a6 0x55406480c70002 0x1d0c20c86b50b86 0x41420383e90e22) (w 0xeda064c73f0de6 0xd601a80c900ea 0x3263a682a5127d 0x3c06480350e91))))))) (q (q (q (q (q (q (w 0xff42a3826b04d2 0xd61a8852f0e26 0xa7424a88330bd1 0x162a064c0cb02aa) (w 0x5b419a82699112 0x21e43a042a585e6 0xc8c39f82a50b87 0x1d5c22c80c90de6)) (q (w 0x96427f880b0a06 0x1cf420c86b50572 0x105c3aa83fd0a8e 0x1d2201ac747006a) (w 0xd443a6803512aa 0x326179873e806b 0xae42bc42a58e82 0xd41b683b28bd3))) (q (q (w 0x18a63218628806b 0x7ca0f8c1f110bd 0x162a388c26f0012 0x1cfc17c82d91222) (w 0x964059800f0236 0x1c4c44686d301e2 0x11cc20087570a8e 0xd4228844908a6)) (q (w 0xc8c379403589fe 0x20ce1fe854288e7 0xd601a888d89d6 0xeca2f8c6090be1) (w 0xed249fc3b7004a 0xa921dac95706ce 0xa9637988790646 0xd6446893f0069)))) (q (q (q (w 0x7ca446c2f905b1 0x51c24b42e985d2 0xd424e883292af 0x26b603886f2806b) (w 0x24fc1b649b38d2a 0xc643a049b58766 0xd5c282880a936f 0x7ca4dcc74d006a)) (q (w 0xba24ddc04d03e2 0x7c438842e980a2 0x131426380270376 0xa340d7856f09ba) (w 0x12742a1854b09fa 0xea4284850d1372 0x1d34389803506ae 0x1c4606b8138806b))) (q (q (w 0x25024dcc74d1281 0xd43a6880b0a0a 0x26fe31c866a937b 0x27061a485570c22) (w 0x18fc4e1c8ad0815 0x271e1d4883c938b 0x157c1ab850d035d 0x7cc27e49c987f2)) (q (w 0xf941d4850d0012 0x6ec26349cb86ae 0x98c2a249cd89ba 0x14244a049cf8abe) (w 0x51c048869493a3 0x1a1431e8495078a 0x274e22c85850d06 0x1d1c1f188c7089d))))) (q (q (q (q (w 0x6f40ec81d513a6 0xeb41d784c709fa 0xd5c3ab84dd0752 0x15341fc855b1392) (w 0xd427f874d0e26 0xf920dec9bd093a 0x2dc3a68357138e 0x26f424e81bd0a8a)) (q (w 0x26fc30b41d9806a 0xa1400e835b0aaa 0x1614204840b0782 0x1a3434286810c4a) (w 0x10f42d7862d0c5e 0x1d1410684fd0706 0xd441f483d50a26 0x1d0c21d845903b2))) (q (q (w 0x13fc297874d0e96 0x12742588035078e 0x16042b88751137a 0x13f4174844e83b3) (w 0xd5c1d483ad0a1a 0x1d1c174c49d07ae 0x12740de81d90a8a 0x27443ab8751137a)) (q (w 0x6f6389874d006a 0xedc06b806311ad 0x125c3798359028e 0xeb419184c50e7a) (w 0x272c26e89cd0752 0x1c4c1fc89c906ae 0x1d1421d89bd093a 0x7663a68035083a)))) (q (q (q (w 0x151405b83f507c9 0x26f424e843b03b2 0xd40de8749083a 0x14417381f2837b) (w 0xeb428684fd089e 0x1d1c1eb83570752 0xd43a68713037a 0xeda0dec9bd093a)) (q (w 0xda426541d9935a 0x185e4dd83b685cf 0x18be262883f0995 0x1d5c2a2854d1355) (w 0xebc05a80b70156 0xd5c1f28509075a 0x127401a84ff0e9a 0xd241fc43b137a))) (q (q (w 0x189420448c78822 0x20fc341c6830d0a 0x1d141ac8035078e 0x1d3424e862f118e) (w 0xd41fa81bd137a 0x3c2748828907f 0x113c2b78051034a 0x14241d6854509fa)) (q (w 0xf8c1ab82e90752 0x18bc41f874707ae 0xd43a68713037a 0x13f20dec9bd093a) (w 0x127400783950c2e 0xda442484ca85d3 0x1c4c24e82e90c2f 0xf6c1fc85450a0e)))))) (q (q (q (q (q (w 0x1d340de850506ae 0xd64de849d006a 0x13e20dec55b0b25 0x5bc2e142e99026) (w 0xe2c4da482982b2 0x21264148694907f 0x252a463c83f06ad 0x33435a494b871a)) (q (w 0x26f608284409357 0x15ba308c6110691 0x26fe2a1854b051a 0x6bc4dd855f0a8d) (w 0x149c29584e1040e 0xe2c27c83b7127e 0x5540b685c29377 0xd438989ba938f))) (q (q (w 0x1c4e405874d06ae 0x26ce0ad816f1365 0x202c3a680351181 0x1cfa389c7131377) (w 0x26be08280f5135e 0xd224e4c2070a55 0xc7c39e461f8c3e 0x4142ea89cb8e7e)) (q (w 0x273619b87408bab 0x264c2ea8879054a 0x190c34686050c5a 0x116424a86410c76) (w 0x1d0412a8694854b 0x1ad22eac15b02b2 0x21e43a0816d0856 0x8cc1c182a50baa)))) (q (q (q (w 0x202c12c852b136a 0xa9601a874f0e8a 0x6f2316c6430c65 0xa943ab463387f6) (w 0x256c3a480350c66 0x151c1a8874d082e 0x1142152c7130aba 0xfec22446338236)) (q (w 0x11ce239873e8c83 0xa943a383910c81 0x272427c42a58e26 0x1a3606b829c8c83) (w 0x26ea389c8c11015 0x3ec23942a5854a 0x20d416c447381ea 0x56c41ac105092a))) (q (q (w 0xba61ca82e89377 0x15e44e4c81f0669 0x158423e859293a3 0x27562c9875693a7) (w 0x1cf24ebc45308b2 0x175429549d981ae 0x27761fd849693b7 0xd5a4efc8990b25)) (q (w 0x1d3441989e18716 0xd4152849d09e6 0x20ce2668572854b 0x149a4f1c9110b11) (w 0x5244b849e589aa 0x26e64dc82a493cf 0x70a139c19704e5 0x12bc2b641c38326))))) (q (q (q (q (w 0x7ce0ca81f28adb 0x9d20c9c193038d 0x12bc2b541c7832e 0x9c60cb827084eb) (w 0xa3a137c19704dd 0x12bc2b7428f895e 0x139625584e48ad7 0x144a274c4ab09d1)) (q (w 0x12ac2734513895a 0xa1e0cb828689cf 0x24da1bec32d06f9 0x12bc4a9407580ea) (w 0x164620085908adf 0x155a0f3c18d03cd 0xd041c24557894e 0xe1e1a08386870b))) (q (q (w 0x15522acc4a70ab1 0x63c1304555894e 0x97e0c7825e84c3 0xf42280c4a50a01) (w 0xd0c1e943d18686 0x6de0c581b687a7 0x126a1adc33f06b5 0xd044cb449b8322)) (q (w 0x23561a588d4926f 0x22d1c5a30001 0x17340ce40018b4a 0x17362e7819c8b4b) (w 0xd220cec5d30339 0x183c1a445cf8c1a 0x174e32d85168693 0x16fa28bc6590a2d)))) (q (q (q (w 0x19dc2dc45bf8d0a 0x16ee32185ba8b73 0x16f22e0c6430b81 0x19f432345bd8c12) (w 0x183633e86128c13 0x19222ebc67d0bad 0x19fc2e7460f8cfe 0x184e337864a8b9f)) (q (w 0x186a2e6c66f0b99 0x19741a4461b8cba 0x168e31c85a28693 0x177a308c6390c21) (w 0x17f42f345df8bfa 0x62fe80008bcf 0x3a0d0c1a1001d 0x65400741998332))) (q (q (w 0x65e0cb800e832b 0x3a0cfc19f001d 0x1bc400745fd8e42 0x190e396800e8c73) (w 0x3a323c735001d 0x1ce400746498e62 0x1e00381ae801f 0x6ba005c00b035d)) (q (w 0xd1424d400d801a 0x12bc2c841af8942 0x16461a988d48937 0x26e41a8874d118d) (w 0xedc02688e48c97 0xf841c584f9127e 0x192c01a89b9054a 0xa941c589408c97)))))))) (q (q (q (q (q (q (q (w 0xd424e84f30e9a 0x17d416c464b8c96 0x196e07d888c8cb3 0x19760058007032d) (w 0xcd2337c483092d 0xb044bf467785e2 0xf9405b85448cfb 0x1a161d6852a8cff)) (q (w 0x2302378c2c10671 0x134c41b47218a1e 0x181c19b44d189a2 0x1cb619386f289a7) (w 0x33c37983270e79 0x1cd620580cd0e63 0x179239cc9730275 0xbcc16c45e58b46))) (q (q (w 0x15dc45a840a906f 0x22d607982d8911b 0x19642e248d585e2 0x250607a87108cb3) (w 0x152a4a9c3f712c1 0x110a1fcc54507f2 0x4ec3794961919a 0x26e61c183b6932f)) (q (w 0x3ec2c581150881 0x18ba4f4c2f908c2 0xb0419a49eb86b2 0x9a419b49ed85e6) (w 0x27c60bf849693df 0x221c09d49f38906 0xc7c06448878b16 0x214e1e388528193)))) (q (q (q (w 0x27d619c881f0af1 0x14ac2938233099a 0x3400388e493ef 0xf1c2a349f98016) (w 0x25c24fec25913f7 0x60435a86d301ea 0x27ba4ffc147030e 0x149c29684ff0466)) (q (w 0x270c2e349ef89aa 0x21e418c89d89387 0x280618c873c93b3 0xcd2501c4ff0b09) (w 0x11cc21f4a058c0e 0x281e3a6894e88e7 0x10fa446c0cf1119 0x3d44b88a0992e6))) (q (q (w 0x5d40c386f30d6a 0x14c421f4a0b828e 0xcd2506c5890cb6 0x172419c4a0f901e) (w 0x1bcc16080cd0816 0x5c440387410d6a 0x51c0bf818102f6 0x1b4c202812e9423)) (q (w 0x3c44d780f50b2e 0x284e12d899e935f 0x1184180888b0b11 0xc142cb488b8a9e) (w 0x285e1068512942b 0x286e2798a1989fa 0x614303867d0d69 0x222c2c488070d16))))) (q (q (q (q (w 0x153c3a084610602 0x3344e1467d828e 0x5d437983cb13fe 0x102a0bac1870d6a) (w 0x281c24b4187819e 0x222e15c888c900f 0x118418085a90aed 0x22cc39a45a98a9e)) (q (w 0x165c17583350bfe 0x19f43a087570582 0x2844369814702ea 0x1ad440387510796) (w 0x105421483fd0e8a 0x1d54503874d06ae 0x268a33ec64b0ea6 0x2236066873582a2))) (q (q (w 0x222c4c080c90e79 0x14ca064c2c10a9e 0x27fe20489c38972 0xb044fb80c91341) (w 0x1ad41e581750e82 0x51c20a84290e8a 0x1d341ab867d100e 0x32632587530eaa)) (q (w 0x111c029893f11c9 0xa74298857682eb 0x20742ff898a882b 0x20e2223c5c7101a) (w 0x3243a3867d87ea 0x326503874d06ae 0xd5a403c39f126d 0x326064874d084e)))) (q (q (q (w 0x113a4d0c0f10899 0xe4450d4a0781e2 0x286e07887109423 0x283623080fb1419) (w 0x287607a8461087d 0x27562a6854f13a9 0x15b250fc2910b31 0xb443184a218522)) (q (w 0x164c51085989447 0x28961d384f29443 0x22fa4fcc74d13f1 0x27e4184874102ce) (w 0x1b4c26c8233041e 0x122417585270a56 0xc2628785930b2a 0x16621e9c61f07a5))) (q (q (w 0xd5a30fc4531362 0x16644d8c4870912 0x56c3698741061a 0x149a513c74d029e) (w 0xf1c21e4a29897e 0x28b61c1843c9457 0xa9424e83c709e6 0x23f61fd88fc945f)) (q (w 0x2882518c9c70929 0x5b419a4a3391fa 0x16241018500946b 0x194c2804a378b0a) (w 0x28ee26b84c49473 0x15cc2c284cd120d 0x3d439c8440920f 0x28f61e3843e8e73)))))) (q (q (q (q (q (w 0x149a51fc3630989 0x9542964a4186f6 0x291624e89be9487 0x155a523c49d09e5) (w 0x150a2abc5790502 0x15ca524c56107aa 0x158c2a245578aae 0x291442988249497)) (q (w 0xa92429c34d09ae 0x29363a6835707ae 0x2392500ca010e81 0xe342794a4f821e) (w 0x140c5204a518a0a 0x1754396890c94a7 0x15dc266852d1486 0x44c24745d58ae6))) (q (q (w 0x21dc24a472d9286 0x295e442849494ab 0xd341524a59866a 0x28da52dc74d148a) (w 0x1cb252ec6110caa 0xa941cb834b069a 0x17640db472d87ba 0x8341a5851294bf)) (q (w 0x127452384fd006a 0x132c1bd84c694c3 0x27164e2849494c7 0xf9a532c37f10d5) (w 0x252c533c44f016a 0x29a61a8846d071a 0x1032535c181092d 0xe0c5154a6d819a)))) (q (q (q (w 0x2802515ca6114b6 0x149a500c2b90582 0xf1c29b4a6f9406 0x22f440e890694e3) (w 0x29ce0d78532920f 0x2882239c8cb08e5 0x26ac2054a758a1e 0x140c4fb49ab885e)) (q (w 0x29e60f282d694ef 0x11d623c847506ad 0x13cc27e83ad142d 0x17342ed81e6942f) (w 0x29ee28189e48bb7 0x70a53ec8770b15 0x29fe26384c5004e 0x149a540c0df11c9))) (q (q (w 0x14142934a8389d6 0x2a1e28284f2950b 0x2a26210841706ad 0x28fa545c4db0989) (w 0x10ac1ab4a3f89b6 0x3cc16d4a8d8866 0x299e5338448951f 0x2a4628588eb0b31)) (q (w 0x1132549c2f30669 0xbcc19b4a95821e 0x26661c68998952f 0x142c54cc3110b31) (w 0xd341a880c89537 0xc3c18889f8953b 0x2a8617988be953f 0x114c22d8a9b0da5))))) (q (q (q (q (w 0x2a9617785a49547 0x6f24edc9db0929 0x2a9e3a680351176 0x1b4a554c2f313dd) (w 0x114c22d8597153e 0x2ab606581389557 0x281a557c4530b15 0x1a045374ab188a6)) (q (w 0x14442ca4a6f88b2 0x19fe33f85429567 0xeca51fc49d147d 0x2ade1b28ab58716) (w 0x7ca55cc3831075 0x2a1c4054abb809a 0x2af61c5883d093e 0x2a22506c2f91419))) (q (q (w 0xeca55fc74d157a 0x2ae421e4ac18706 0x2ae6459888f0812 0x1434026831703e5) (w 0x26cc27984fd0e82 0x26d41d983b7097e 0x1ad421583570716 0x2ae431d8495138e)) (q (w 0x1d141e5837f0e9a 0x299a561c753157e 0x12fc5088a1706a2 0xe444da83b309aa) (w 0xdfc5618747157e 0x11e623c89a89587 0xd5a561cac30e91 0x10cc21585270a0a)))) (q (q (q (w 0x5ac1e286b50ea2 0x15342bf4ac58e9a 0x14743a085850596 0x2a141db87511366) (w 0x10cc21583570716 0x1a0424a89c70d6a 0xf2c3a68ab90c76 0x2b1e3a98abf0e8a)) (q (w 0x11440788143132d 0x172c4598409078e 0x18c24a86450c76 0xd5c23c8a668287) (w 0x1ad43a0842b10f2 0xde40a189c71366 0x1d341d983b706b2 0xe4455f84798e8a))) (q (q (w 0x1312563cac70e8e 0x2b1c3ab4ac986ca 0x26d2561c7491586 0x2aea563c3b306f2) (w 0x13e41db88eb05c2 0xd5c284838b0b2a 0x12544e386b50856 0x15ec3a68ab90c76)) (q (w 0x289c0ec42e186fe 0x10ac1ab85090716 0x1a544e386b50866 0x18ec24a874d158a) (w 0x1d141e582e11572 0x2b0c3a98749157e 0xb861c4883c83b3 0xee40318075132d))))))) (q (q (q (q (q (q (w 0x104424a86450b96 0x112407889c707be 0x11dc1c4889b0d6a 0x1d63a68a89084a) (w 0x1d1c03a839108f1 0x1d6561874903b2 0x766219842b13c1 0x24dc30c834706b5)) (q (w 0x7402180990002 0x102c204843d087e 0x26610681f28087 0x23921a3ca810de5) (w 0x156223cc06f00d6 0x6bc299853904fe 0xd2430886690c9a 0x19a61b289648c33))) (q (q (w 0x299c22483d908f1 0x11d422748eb876e 0x8409e8346932f 0x10f41e38413018a) (w 0x18ec2e5888f0043 0x1ad44e384950c8a 0xe2c1ca8063104e 0xd9441e83b90706)) (q (w 0x26bc09f43478e9a 0x18ac1fd89d90b96 0x102421a87410de6 0xde403189b300e2) (w 0x1d241d983b706b2 0xd6a4d7c1470e8a 0x27862058409003a 0xe0c21e8631115a)))) (q (q (q (w 0x1d5c2e78615135e 0x1a542b9854f0aa2 0xf141e083bd0a42 0x2ae431d8671092a) (w 0x1d2c1a387450796 0x1d43aa87490e86 0x4fa1dec4b10ea6 0xc5c2e5873f020a)) (q (w 0x1d04379862b13b2 0x18c4d980710812 0x15461d983b706b2 0x153c2b9851b0b09) (w 0xd5c2848a208a37 0x10e1e58042935f 0x202c3a883bd0e8d 0x27661a38746877b))) (q (q (w 0x18fa419c83314dd 0x241e24a863d120e 0x2af441386b5138e 0x289e3a9854f0e9a) (w 0x1d5c2818a651181 0x29be3aa874d144e 0xe54409c81309f9 0x27664ec8a6e9503)) (q (w 0x140c53288fd0869 0x20ce338883294df 0x20cc45988f113fd 0x29ca4ffc3cb0a9e) (w 0x20cc28b88f10c1e 0xf2c28c854f13fe 0x21e4193890c94e7 0x13344ed85790de6))))) (q (q (q (q (w 0x2ae4435863b0ce2 0xf2c53987570a06 0x1d1c1de89d90e8a 0x1d4c03a87550e92) (w 0xe4441e880a877b 0x19f61fd867c921b 0x26a24ecc35f0765 0x1d04475887908ea)) (q (w 0x50c41489b30d2a 0xecc1db835906be 0x202c0a1c7450e9a 0xef41c88749121a) (w 0x140c513875691d7 0x1d24334849f09e6 0xef41c880750eaa 0xe440a1490d91d6))) (q (q (w 0x20a42ea86948287 0x1a1c441881d092a 0x1d5c2a785850d12 0x127c27984ff0a06) (w 0xe44475890d0286 0x1d43aa8749077a 0xe2c54340758ea6 0x113c05a81748287)) (q (w 0x21220bac3911072 0x26dc0e143bd8aa2 0xee40ed80231366 0x16222a8c4cb098a) (w 0x20ac24a45d58a9e 0x173e2e786148d13 0x185611b823b0b4d 0x2ae2414c0d70279)))) (q (q (q (w 0xd4517482b8796 0x24361ed835691d7 0xd7c47289a9854a 0x11e24dbc74d06d2) (w 0x20941dc84db1352 0x2984540838b136e 0x1a54405874d093a 0x1d43a48751078a)) (q (w 0xe2c52344798eaa 0x28fc524803506ae 0x6f24d4c49d0e9a 0x2a9c01a867f12a6) (w 0x10241ac882509b6 0x25e41e389a90e8a 0x22cc405855b093a 0xe2c1de49db8c76))) (q (q (w 0xa941ab8747078e 0x10cc2158745154e 0x12544e386b5084a 0xee21dec74d13b6) (w 0xe9c4a749db80c6 0x1d541de8478944f 0x1d221dec0750e92 0xf7452d4347868e)) (q (w 0x15c403a83470e8e 0x153433f4347877a 0x14741a684798b0a 0xe5434089b70c5e) (w 0x1274530888f0716 0x10ec3a8874d1456 0xe445304a2f8eae 0x15c41a38a2f0e8e)))))) (q (q (q (q (q (w 0x123a1a3c075077a 0xd2c1a6872d149e 0xa9441c83b508a2 0x202a1dac3dd0722) (w 0xdfc3174347868e 0x1d3424e8825091f 0xef42b8872d86ca 0x27ac2044a2f80ea)) (q (w 0x150c33f83c7069a 0x20941af88ea93d7 0x27ac2a68573099a 0x18fc459888f103a) (w 0x15c43a2874d0c76 0x13ca475c49d0876 0xd7c4db80350716 0x23ac24a8a810aa2))) (q (q (w 0x27645264551893a 0x1d1c24e83911332 0xef43a48a2f0aa2 0xd1e4058075068e) (w 0x150a1dec395076d 0xea429345518aba 0xeca475c4d5107a 0x27ae1c582a50822)) (q (w 0x28be3a68a890842 0xd5c51fc3f50549 0x1274412814306be 0xd1c26a80750e9a) (w 0x13ac27f84789493 0x137c56385270722 0xd6455a4479869a 0xf1c1fa840906ae)))) (q (q (q (w 0x22cc45e8479054a 0x1d143a6863b0c7a 0x1ad40ec8ac688f3 0x28bc3a684791462) (w 0xd1c03a87491492 0xd2c41f41d98eae 0x7660ec875488f3 0xbac19d88bf0e81)) (q (w 0x271c29585950466 0x109454486b50a1e 0xc2423c433b8e9a 0x299447e83568613) (w 0x1d34184883f8a06 0x1d540ec855b0676 0x7661a380750e92 0xc2647280230995))) (q (q (w 0xcee03a834b13d5 0x1d341ab83d50549 0x13c1c18020917f 0xde41dc83b300c6) (w 0x271c1da8747117e 0x1d243a688270d6a 0x191431d85cb111e 0x209c35a89c7092a)) (q (w 0x1d43a4874d0676 0xd2c1a884348043 0x15c41fa8a5a809f 0xcec42984348677) (w 0x1d141a380750e9a 0x22cc0ec85710042 0xcee3a484950c76 0xd341bf8a83137d))))) (q (q (q (q (w 0x1d1c55c83c7054a 0xcec563874d0722 0x1d43a484950c76 0x15c40108745068e) (w 0x28fc21a433b83b2 0x1d045218848876b 0xde41bf83b91366 0x1d43a4833b076a)) (q (w 0x840ec8571068e 0xf6c18483b88043 0x50c5408357136e 0x2304152874d093a) (w 0xc262b8874d0a06 0xc241a5874d107d 0xcee281852a8613 0xd1c0ec83090041))) (q (q (w 0x223c021402180ea 0x1d624a863b1166 0x202a0ecc39b126d 0x5d2184c88f1456) (w 0x11643a3834788a6 0xed63ab87490042 0x8221ac3690775 0xe442274347868e)) (q (w 0x214e1f18a949093 0x22fe42c88631395 0x20742908a010af1 0x1d5435a88bf0b8e) (w 0x18c3798a89104e 0x20f41dc80710716 0x1d443a683c50d2a 0x1d243a3874506ca)))) (q (q (q (w 0x14a40ea84c8917f 0x140c2cc8a9f09b2 0x1b4c1da8453117e 0x1d24010874708b6) (w 0x7ca45fc74506ca 0x239627984f5072a 0x187e2818aa30c3e 0x22fc4d9c49f1016)) (q (w 0x841da87490e8e 0x13742bd8aaa917f 0x257c5028666936f 0x15340dd87410a66) (w 0x275c1758a9f061a 0x132424c84eb0b32 0x1d3454689b7098a 0x257e22d86d308a6))) (q (q (w 0x15ca247c48f0989 0x2aac459854d0ce2 0x183426681db13c2 0x13ac2f184cb098a) (w 0x1d344d78a2106de 0x115c22987430e96 0x12c43a983cb08aa 0x148c2b9436f8eaa)) (q (w 0x19843038673066e 0xc3429987410cce 0x13ac2cc89d505d6 0xdbc1a6862f0932) (w 0x116c36984530e9a 0x22fc1e587490042 0x1d441da87470ea6 0xecc1c5895f0eaa))))))))) (q (q (q (q (q (q (q (q (w 0x1d4c3a388bf0796 0xdbe3a48021076a 0x257e2f1860d13c1 0x26de175830d1399) (w 0x18642b9854d0b2e 0x19c41e085210a4a 0x189445986070cc2 0xdbc1ac84090c56)) (q (w 0x160422987430e96 0x116c369845508ae 0x22fc1e587490042 0x12c41da87470ea6) (w 0x18a4332436f8ea2 0x181c11989b68c33 0x14cc26c86670a52 0x12642cc854d153e))) (q (q (w 0xdbc30f8503123a 0x8422d86d308a6 0x1d4c45f83cb0e92 0xed44d983b50e8e) (w 0xdbe3a387490042 0xdba45fc35114e9 0xd7c545436f868e 0x26de0ea81c29367)) (q (w 0x27e2396c9a90e59 0x298c14684c503b6 0xa942a5854306be 0x26cc01a49a9893a) (w 0x155a01ac49d037a 0x22cc33586710a42 0x1d541e0895f0c22 0x1d144d483c7006a)))) (q (q (q (w 0x127430f87510e5a 0x114c3a1874b0962 0x115422b852f0b02 0x1d243a380211546) (w 0x21aa01ac3b506de 0x14ec54f82a509c6 0x187c281891d0b32 0xa9622d86d308a6)) (q (w 0x1d1c15280351015 0x1d2401083b506de 0xd841dc4035868e 0x842498034854b) (w 0xf2c20540218e92 0xd1e1e58408806b 0x1d3c39e84b50bd1 0xf2c3a98a45063e))) (q (q (w 0x232c40e843d078e 0x235c39f85c50b8e 0x2a743a68985027a 0x1bcc06687550042) (w 0x1a0428d43618e8a 0xdbe3a8882b0ce2 0x1d4c1dac8251015 0x54c3a08a4306de)) (q (w 0x1c41c186f306c2 0x1d1c1dc83b300c6 0xde43aa86b50e8a 0x2554229847106fe) (w 0x125c064895b130e 0x5fc3ab874d13e6 0x153c4c0436f8042 0xde41c580c88783))))) (q (q (q (q (w 0x124e01083b70772 0x12d606683cb1345 0x12d43a28abd12a9 0x146e3a680210a5e) (w 0x209409e84471015 0xde43aa8745019a 0x192c216841b06fe 0x124c031851b0ea6)) (q (w 0x111e35a80210e8e 0x5ec3a086f302ea 0x125c0a3818102e2 0xf2c44544938042) (w 0xc2447c451b8a9e 0x21e2184c7550ea2 0xf1c55c4557826e 0xce42b585ff0a92))) (q (q (w 0x25ac3a081a504b2 0x13ac119855704ae 0xc24293852d0a0e 0x146c3a988250e9e) (w 0xc9c39e80cf0572 0x1d1c229836f06c2 0x1ad43aa837f0eae 0x256c4aa8745130e)) (q (w 0xe0c1dc806308e2 0x120c06483790766 0x1d340108a9d0926 0x5a40a885c28613) (w 0x1d344c386b50612 0x124c241836f0d2a 0x233420743098042 0xd94389436f887a)))) (q (q (q (w 0x124e3a68021083a 0xf2c1a384730c49 0xeb41ac84930e8a 0x125c246834b0b22) (w 0x1d1c2308021153a 0x11ce18486d30eae 0x124a28dcab71015 0x255428d8ab50a0a)) (q (w 0x124e3a680210836 0xdf442284471359 0x1d54295895b0862 0x162c2a7823309fe) (w 0x1a044708589066e 0x282c55c87410bfe 0x8424987450796 0x1d5c3a384610e9a))) (q (q (w 0x11cc0a383090da6 0x111e44982da86fb 0x20f428d849f14a1 0x1d3401089550712) (w 0xde44b243898a5e 0x82064c0c908e7 0x84064852f14d2 0x2592064c37d0712)) (q (w 0x5041b0437d86be 0xee41d980630706 0x10bc1bc81470d6a 0x118424b842d0836) (w 0x1d5c54e8747091a 0x192c1a583090da6 0xc2601080c90ea6 0x3243a984730c95)))))) (q (q (q (q (q (w 0x50437940c98612 0x21140318309896a 0x125c0a387450d6a 0x843a680c91132) (w 0x10b44ad841d0862 0x26ba1b0c0210e9a 0x51c18443899132 0x1d1421786b5092e)) (q (w 0xde41dc80630836 0x26ac39843098042 0x10f431888ad0816 0xf2c1c1830908a6) (w 0xde43a286b50766 0x2a741c4841b085e 0xd8401080c90e9a 0x231a184c7470ea6))) (q (q (w 0xed21b0c52709aa 0xc24325837906fe 0xed41a5883e876b 0x3243a683090c96) (w 0xc2423781748613 0x12d2010c0210192 0x32c4be40c982a2 0xc262b1859682eb)) (q (w 0x10fa1d5c3ab00bd 0x127431743b581f6 0x12361e28696885b 0x1dba249c4591541) (w 0x127427e451b8582 0x155e17c858a8a93 0xeda134c269152d 0xb0452c459180ee)))) (q (q (q (w 0x3f408080008b87 0xaf417d83348bd3 0xcd414085888c23 0x11fc1ab428185f6) (w 0xaec19a447f8906 0x121c49d42bb85da 0x18be1c588188c3f 0x1d9c006800b0e2d)) (q (w 0x19ae43f83b88c97 0x278422f845d0b9d 0xf2c44788b30086 0x1cf4039848c8087) (w 0x8c11289b6891b 0x14b4246876a844b 0xee43b484c9044a 0x14b2112c37906fe))) (q (q (w 0xde41bf83b9044e 0x89439e85150ed6 0x55c16088e2844b 0x1bd434b875b019a) (w 0x1cf443f80730492 0x1236031852d0466 0x1cc3b680c90d2d 0x1da439e86f5104a)) (q (w 0x12343b5851510fe 0x18c1d983910ec2 0x1dbc35b875f0772 0x1d8c4ad842f0836) (w 0xd2c1bf8379044a 0x89c29540c98ece 0x153c22c8906844b 0x173e22d8890891b))))) (q (q (q (q (w 0x2472325c0070c95 0x13542bd849f144a 0x1a564358503107e 0x127c27a821f0e79) (w 0x1b4e293852b09aa 0x5ac37a80710d2d 0x20ac31d849502aa 0x1adc3af84590772)) (q (w 0x256c5468a890ec6 0x1a543b886d30a0a 0x10a369c76d0ece 0x10e2a7883313fe) (w 0x5b434b8a430eb5 0x1d7c41386b702d6 0x15cc26683730086 0x12342c28687103a))) (q (q (w 0x1c543ae876708b2 0x1a02021c54f0eca 0x12d2246c5851056 0x1b540b886f513b6) (w 0x1d7c0a3848d08c2 0x261c4aa84970d6e 0xfec2a780430ec6 0x141428183570ee2)) (q (w 0x1db4064876709fe 0x1b544ac86f4891b 0x116423081030ec6 0x168c21e844308a6) (w 0x26c279864d0706 0x14dc00e8499035e 0xf2c1a3840b0a66 0x1d6a00ec7150eba)))) (q (q (q (w 0x6040a386b70de2 0x1d8c36a8497083e 0x26e229845908c2 0xb0c01580bd01d5) (w 0x97c2e680c5141a 0xf2413d841314ba 0x14cc29a83c7079e 0x18242f085b3035e)) (q (w 0x1adc51b86510ca6 0x1d9c4aa841f0732 0x80c3b287150eba 0xae2a785890b0a) (w 0xbcc34b82550eb5 0x9ec52e825f0786 0x14cc29a83cf0792 0x194430485e1035e))) (q (q (w 0xac3b183a3146e 0x1d7c04d85850b12 0x223c47888bd003a 0x181c2de85ad1166) (w 0x15cc33d86710ce6 0x14643b2875d0a9e 0x8cc29384cd0eda 0x123446084b10a56)) (q (w 0x3243b386d30ede 0x22fc1d383b2803b 0x1b4c00e8771107e 0x55c54b401d8ece) (w 0xca419086f50eb2 0x744b287608057 0xff41fa8542803b 0x89c275852a8137))))))) (q (q (q (q (q (q (w 0xd5c1fe83f50a86 0x1d9c1d983b90716 0x7639e801d0192 0x23f42ff802b0ee1) (w 0x55c42c84eb101a 0x1d6c3ac84cb047a 0x1da418d8321045e 0x18c33e87610a2a)) (q (w 0x1bd439e80730d2e 0xd5c1d983b90cd6 0x32400e876b156a 0x127404d401d8ece) (w 0x3ae03b83ba8057 0x4141a383cb12c1 0x26c37a87590eda 0x741ac83290642))) (q (q (w 0x1cf41ca85908587 0x20fc34a88be8747 0x1d422984590ee2 0x1c543ae87670eda) (w 0x1adc4f6875a8793 0x10a40c081470ede 0x12361fd8497084e 0x164627c821f0a55)) (q (w 0x14543b5873d0a0a 0x28a22d9c38b0ed2 0xeda326c1430a0a 0x194e27c8651845a) (w 0x55c11e85c9152d 0x1d843ad8759068e 0x299c34b831b0642 0x1d7c1c583510c5e)))) (q (q (q (w 0xd941ac849d0eda 0x1dc41d6864d0ed6 0xf2c46745c98a12 0x194427e464d868e) (w 0x254437a86530b92 0x742d9873d0716 0x10f41c186528b67 0xc6c3ad45c988b2)) (q (w 0x1adc2a785770582 0x1d8c4ad89870ede 0x189446583cb0b92 0x1d841a388b30ce2) (w 0x1dc400e83590cfa 0x3242d9835711fa 0x17263b6873d0ece 0x1cf41db83830585))) (q (q (w 0x7424f836d004a 0x16cc1ab867d0ec2 0xb0e3af87670192 0x1d8c35b81550791) (w 0x97a1e4c4270856 0x9e4327848d0bce 0x14cc2bb8763035e 0x1dbc2a780430a6e)) (q (w 0xda438b80930792 0x181c1d182c30962 0x22cc33886610c56 0x287436a85c909fe) (w 0xd1c31288cb0796 0x741ac876d0ebe 0x16cc1ab867d0ec2 0x24da021c7670192))))) (q (q (q (q (w 0x24c22f80d5007e 0x193422181390276 0xda407881470e2e 0x85c3b48133026a) (w 0x1dac28985150432 0x160450e86d50086 0xffc1fd83a30e2a 0x232c31585cb0796)) (q (w 0x19f43b083470c4a 0x1d9c06485b306ae 0x172400e83590eda 0x56c23440438ebe) (w 0x186c06a8637102e 0xe740228387126e 0x414326844305b6 0xc1418687590eb6))) (q (q (w 0x172c1e587150242 0x1894465862b0b5a 0x3561758771068e 0x1d8c4c389e70d6d) (w 0x1b5407a864d08b6 0xda438b809301aa 0x165c3b585150ed2 0x172c0218771107e)) (q (w 0xd643af83470c56 0xfec1f483a3003a 0xd5c33e876107fa 0x1db43b380c90b66) (w 0x116417985c28087 0xc843b8875b0eb2 0x1dac39e883f0636 0x1adc3b7851502aa)))) (q (q (q (w 0x209c54487690ec6 0x74021836512aa 0x16cc1ab867d0ec2 0x1cf2021c7670192) (w 0x10e02186f50652 0x261c3af8a6d0d6d 0x741ac876712aa 0x1d8c22c89ba803b)) (q (w 0xb642fc8629003a 0x1d6412c82f3020a 0xc842a386f50eb6 0xfd41fe83290636) (w 0x1dc43b380c906ae 0x14543b5873d107e 0x1d84021802b0ed2 0x1d9c2d983570cfa))) (q (q (w 0x2d4224401d8192 0xc3c2cb4043889e 0x356542895a8193 0xf0210bc1b9098d) (w 0x1414295425f85e6 0xb0e03e83b884f3 0xc1622188cd0811 0x261a1d1c7670c95)) (q (w 0x29c09a43c193e6 0x84c2cc40a78262 0x76c0c943c9841e 0x291c24e8a188327) (w 0xfd61bf835687d3 0xffe132855f0a89 0xd5a213c0f50275 0x1b42215c89b06be)))))) (q (q (q (q (q (w 0x96c29a416582ca 0x1a4c48f870088d3 0x16ce121852a891b 0x9ba2e1c0af032d) (w 0x17262a58543051a 0x131426581db0385 0xbc40b183368bcf 0x13f404c84f28c37)) (q (w 0x18de1c884fc8133 0x14da325c3c70a71 0x96c29b464d8cc6 0xe0c27f84f88ca7) (w 0x1a5612d829a8cd7 0x12a42558ac90fc1 0x1bc620883b88da7 0x1c4e1a284a111fd))) (q (q (w 0x132a38bc5270fc9 0x113a011c023004a 0x9631983e707ee 0x38e001800901c5) (w 0xa961ab82a510f9 0x261a1f3c4d5098d 0xdec1b643f78cde 0x19be26f85268c67)) (q (w 0x12b42228a890cfd 0xb7c27a84fd0b2e 0x156c2a1854505ca 0x6b41fa857e85bf) (w 0xb7c1fac26f050e 0x156c2a28543016e 0x13ec171826e85bf 0x164c2ca83a70512)))) (q (q (q (w 0x26c16f42e38a12 0x15142a180b705c6 0x14b428942df8ab6 0x15fc16681a303ba) (w 0x12b4546835706fe 0xb941ff831709ea 0x150c05b82df07ea 0x13f20eec09b0a8a)) (q (w 0x652166c4f50752 0xea454080b7127e 0x132c27242e3859a 0x104410f82290a56) (w 0xe341c7867f03e6 0x6a42bf82e309e6 0xb941378287034a 0x2dc0ee834b059a))) (q (q (w 0x77604d85450a86 0x242143c0d70815 0x56434d42e380ba 0x251a172c7910df2) (w 0x3cc373438f871a 0x12521fac7830e12 0x141c27a441188ce 0x13ee06b897c89cb)) (q (w 0x113c28983510cfd 0x1540288a1709e6 0x2c003871a80a3 0x18e2396c00d0efe) (w 0x3438280070016 0x3438f47318e0a 0x1cfe1e287908e7b 0x1e54003800b0e79))))) (q (q (q (q (w 0x15141fc828e8e7b 0x1a263448576851f 0x132a39fc73f0d35 0x12742634747893a) (w 0x15b649a856c8e93 0x13d22d9c5110b65 0x9d23a5c1e90a16 0xf143bd42758ada)) (q (w 0x1b5a2b6c7830d32 0x14a23a6c77b08b6 0x189c01a474f8a06 0x1d46017808e8c4f) (w 0x1cc23aac54d13f5 0x13923abc2470486 0x1bc31c482b83d2 0x94c398483380d6))) (q (q (w 0x287c48e487f849e 0x135429448d78a06 0x238e123852c91c3 0x165247cc3170df1) (w 0x116437f48fd8a06 0xdfc1bc8824920f 0x1bcc11583b6923f 0xac1ab82cd0716)) (q (w 0x26249ac49d0e0a 0x6ec0dc826f0012 0x152c2af81f10e62 0x18e20ddc49d0a86) (w 0x151405b853f00a2 0x24d426340518a86 0x291c28480510af6 0xac1ab81430716)))) (q (q (q (w 0xda41b2849d0e0a 0xe2c486405186be 0x8340f58a470c72 0xd7c1b4870500a2) (w 0xd5c1ed863880a3 0x14427e82cd072a 0xd7c1b4849d0e0a 0x7c626e84c680a3)) (q (w 0x291c28681bb0e62 0x157c1ab82cd0716 0x1c1402885430aba 0x1461af8369093a) (w 0x1b4423086830b09 0xf8c05a86ff0266 0x18e20ddc3c70dfa 0xa440dd46839502))) (q (q (w 0x2ac33f854d0ad6 0x1c3c4df868307c6 0x13fc1d683af0a12 0x1c141a8838b148e) (w 0xac1ab41bb893a 0xda41af80510376 0x1461ac870506ca 0x6ee1f183970c71)) (q (w 0x7762a2826303b9 0x1a0e28284d706ad 0x1a0c274834b07d1 0xfe42af890d8ac6) (w 0x179c39882630a8a 0x1540f781eb148e 0x132c0ed87050006 0xe0288825093a)))))))) (q (q (q (q (q (q (q (w 0x7cc05b81c10c71 0x157c1ff85430a8a 0x18e40e081f283d7 0x150c2a280b704ca) (w 0x9942b2890c84cb 0x834277873103d6 0x127426581db0e0a 0xffe0018051104a)) (q (w 0x6fe0df831f03e5 0x6a40df86170bcd 0x127402884cb0006 0x1b4443d812e921b) (w 0x10f407d845308b2 0x20742b9487b8886 0x21ec49dc631126b 0x1bfc37e888b0d66))) (q (q (w 0x18e40dd83e1016a 0x1bd448681c110aa 0x26fc38783c7037e 0x159414882930ac6) (w 0x7ac132870d0a9a 0x127426587050352 0xc0288825099a 0xe1ff8a470706)) (q (w 0xc39881e90de5 0x209424e84cb03b6 0xe5431c400380a2 0x14426586f30382) (w 0x6ee24e800309fa 0x1a0c398826707f1 0x132c0ed870509ca 0xc27a8051104a)))) (q (q (q (w 0x10b20f5c1bb093a 0xd5a132c34d0aba 0x142c13289bf09b6 0x2dc13385430e62) (w 0x209426581db0e0a 0xc16684f500a2 0x6ee0f581bb093a 0x996398850b0ad5)) (q (w 0x9940d485630a25 0x15141fc835709b6 0x13d416681eb0376 0x209426581db0006) (w 0xe382849d00a2 0xa3429f80b704e5 0x17e1d7805e80a3 0x4bc09a8599008e))) (q (q (w 0x7ae001870a8377 0xf2c01a86190a71 0x9ce0a48aac84cb 0x1c02148c5df0c39) (w 0xa4e42e869302de 0x125a1ffc5090b31 0x120c4c3442d88e2 0x139622984948997)) (q (w 0x139a0b9c173092d 0x1241d544e786fe 0xa4e14982e48093 0x1972172c0711065) (w 0x64438943ab801a 0x14fe25686828323 0x13421e9c34307a5 0x6fc15444d18946))))) (q (q (q (q (w 0x19763bf872c837f 0x1a0e1fc856b0a89 0x2102379c3911031 0x13040c947138a9e) (w 0x12b42944027804e 0x58436c41938956 0x131c53184e88983 0x1ec03b86388e5b)) (q (w 0x210617c85d49067 0x215627a82cd0a25 0x1c005800d001d 0xd43d9400f8fda) (w 0x153c3e047ed8f86 0xe4449f485d8f7a 0x2436288852a90f7 0x251e50e81150b11))) (q (q (w 0x14ca276c4ed0a51 0x9d455949598796 0x120c4aa42758a22 0x2c006819892bf) (w 0x1fea4b0c4a9000e 0x1f3a4b5c7ff0a9e 0x1dba4bec6eb08c2 0x8841db49a98a9e)) (q (w 0x10d603d84348443 0x26ae2098379129d 0x17524d6c6610a69 0x1d542c448819102) (w 0x13642964755887e 0x26de28a8706935f 0xa724ddc3911369 0x193416e49bf84b6)))) (q (q (q (w 0x113c22480f1078e 0x3400381948c9b 0x272e07986de938f 0x149a4e6c4d514fd) (w 0x15fa4eac4ab095a 0x4144e549d78ab6 0x35c06586be9397 0x34003872a93b7)) (q (w 0x414368472b8016 0x3343bb49e181f6 0x1d7a4f3c6b90dee 0x27ae4ed86b7019a) (w 0x190a395c7d50e55 0x1f84005800d000e 0x27e6079827293db 0x27ee15981530669))) (q (q (w 0xb5c16c804103cd 0x4ac02e848a93ff 0xf2c329448b825e 0x28064ae83b28ca7) (w 0x251a502c00904dd 0x11024a3c30108c2 0x16e431f4447888e 0x1d7c4f58a129417)) (q (w 0x28063db8a009433 0xb9a32ac6550a01 0x66c0db41c18382 0x96c34a801b13fe) (w 0xb9e2f9889f137e 0x169a50fc01b036d 0x244a157c2b7055e 0x21742344a2580c6)))))) (q (q (q (q (q (w 0x1bc47644698f7a 0x16942eb81b680df 0x7a446441b78036 0x1ec442986dc8baf) (w 0x23b6229845908ce 0x21f2514c3910085 0x6a4341487d927e 0x113c089887c9457)) (q (w 0x17e444184948227 0xbcc22c810505b6 0x4042ce487d82b6 0x8cc273852c945f) (w 0x139e2f985ff0666 0x1ec423880f11091 0xbcc27382db020a 0x14543dd4a3183ca))) (q (q (w 0x149413c87ba946f 0xcdc45c8233151a 0x1afc3db815b10ce 0xb5c2f985ff13f6) (w 0x9e63af878d05e6 0x1efc45c885d0aed 0x1ecc51fc4310b02 0x1afc2fb881d04f2)) (q (w 0xb5c2f985ff13f6 0x1e3417987bd04b6 0x13c43284a438ebe 0x22e44c044f18a8a) (w 0x6e40f846518f7e 0x244a4c0c49d03e3 0x21f43d88a49845a 0x28e243ec78d03ca)))) (q (q (q (w 0x2a3c36e4a398b9a 0x14543dd8a3109ce 0x139e0f282f30f72 0x131c396853f0a55) (w 0x139c24e8229043e 0x6942af85651172 0x1a0a273c6fd0f1a 0x15aa518c49d1302)) (q (w 0x293e2c08a4d87fa 0x28de0f0852d146d 0x1edc1dc81e3118d 0x8b4527855d146e) (w 0x7a42e88229043e 0x139c2e88a310f72 0x1ecc27881e90b02 0x28fa0f1c6fd10fa))) (q (q (w 0x27ec35f85f7103a 0x96c16b85f30bfe 0x1d7c3c682f30f7a 0x1bf443e87b303c6) (w 0x5ec24b41e383ca 0x78e0f1877689cf 0xe443d881051325 0x23b408944f18706)) (q (w 0x44e22c87b108a6 0x8944608a410771 0x119c08986dc844b 0x13c427c84ff0b16) (w 0x17fc300888f117a 0x44e179815b066a 0x21f64da834d1401 0x41422181150b0d))))) (q (q (q (q (w 0x152c3d8854d078e 0xe0c27583910a8a 0x11e411284ff10fa 0xcca08ac2f30f6e) (w 0x1a2c303852d0466 0xfe42a6853f0b0e 0x232424e84ff0a8a 0x45637e811505e6)) (q (w 0x1ee2112ca2b10a9 0x231e24e887d8a2a 0x22e408a87bb044a 0x256a08ac78d0b02) (w 0x1edc08987b308f2 0x8961c584f88227 0x1afc54688ed8a0a 0x14543dd81130566))) (q (q (w 0x44e37e87b90f6e 0xb341fc89b306ad 0x1edc08a8113093a 0x1afa089c78d0ebe) (w 0x1edc2ff89fb130e 0x18b427887b305e6 0x41416c85f90be6 0xb3427e83910f62)) (q (w 0x1ef412d82f3093e 0x6bc2f4864e822b 0x26fc16c84690036 0x227c2f988f110c2) (w 0xbcc2c087230f42 0x15da234c7bd04b6 0x22e442e84690ce2 0x1d7c3c685810f7e)))) (q (q (q (w 0x18841e8853888d3 0x34426385e90932 0x26fc16c81b10036 0x227c2f988f10536) (w 0xcd423184590bfe 0x96c179815b13de 0x3543d943d189aa 0x1edc3d084d507a2)) (q (w 0xb9a1e8c7bd0e46 0x1042d185d90bba 0xb9e16c801b01a2 0x227c2f9829b137e) (w 0x56c43383350bfe 0xb5a231c25b05e6 0x17cc14d89bf05ce 0x125a173c25b113e))) (q (q (w 0xccc0a3851f155e 0xb9c2ff8681066a 0xf443dd84630f66 0x1ef417987230f42) (w 0x13e2173c1150962 0x2a343d88505071a 0xf463db89ef08b2 0x1ec424c864b08a1)) (q (w 0x13c4078810509fa 0x17cc44788f105b2 0x13c6292833688c7 0xf443dd84630bfe) (w 0x1eca1e8c2f302b6 0x1afc1e884638862 0x12c423482e70566 0x1ef412d878d022a))))))) (q (q (q (q (q (w 0x44c37e81158ebe 0x1a7c1e086dc8227 0x1ddc0f1811285cf 0x53417387b28227) (w 0x1afc3db815b02ae 0xfe41f241e382a6 0xca408942e78a96 0x22f446587548227)) (q (w 0x34c01f81d887a3 0x205c42c899301a2 0xb642fc85ab0c5a 0xc6c08941d9820a) (w 0x13fc1c884f88227 0x1221f2c2f30b16 0xa2c09781330116 0x113c13781a90512))) (q (q (w 0x87c1f2845310a6 0x1ec40788601117a 0xb6407986dd020a 0x78c19b85ff0be6) (w 0x9643c682f30466 0x452024c7770226 0x17cc16b804903ca 0x8cc0f183370bfe)) (q (w 0x1e34179811304b2 0x20e2024c6fd0eee 0x13f42a089390252 0x1ec413c81e50722) (w 0x9643c682f303b2 0x24e2045c7230ebe 0x22c3bb4129821e 0xa2626b852c8117)))) (q (q (q (w 0x22e0bd808b0f65 0xcd445c841108c5 0x17e42f988830bfe 0x22c36e80f305b2) (w 0x1ddc3c682f304b2 0xacc49589fa8117 0xa2e3af86bf13d6 0x11d21f2c1e30f19)) (q (w 0x13f42a0883911d2 0x9643db827903ca 0x1ec408987770722 0xf943c682f303b2) (w 0x1ddc3af811304b2 0x292427e42798e46 0x1ee41c8849d08c7 0x1ec413c87bb0a2a))) (q (q (w 0xf943c682f303b2 0x1ddc3af811304b2 0x12637e80490e46 0xb642fc88830821) (w 0x12436e81d981e6 0x1bf41f2878d05e6 0x1263bb811304b2 0xac4156823511fd)) (q (w 0x4e419a833701a2 0x19c03285ab0bfe 0xb644bb85f90be6 0x10b43d8423585e6) (w 0xf0434f8235020a 0x1c8c3db87b50f42 0xcd421888b8846b 0x3cc16c85f30bfe))))) (q (q (q (q (w 0x1243d982350dba 0xa2c3af83e50116 0x9643c682f30dfa 0x290a024c7770226) (w 0x1ddc024811503ca 0x34c2ce40498dfa 0x44e0f282308117 0xa6416b80630362)) (q (w 0x203444f85f3027a 0x8cc19b41158bfe 0x1261948048846b 0x1220ecc2f903b1) (w 0x1d243dc40498636 0x77c0ea87bb0a2a 0xc442e84279848e 0x13843dd428b861e))) (q (q (w 0xf9626c874e8533 0x14543dc850b0bad 0x23ea208c90d0f76 0x11a63e0828b048e) (w 0x1efc45c854d1201 0x135e0de85930a52 0x151a26cc4e30a59 0x4142ff888f147a)) (q (w 0x11ec15587b10672 0x3042cb829508a6 0x8cc12185d10ac6 0x4aa271c2790516) (w 0x127453145418422 0x1a7a2ebc7b90372 0x1f04145824508d2 0x17ec3df44698f66)))) (q (q (q (w 0x11a42cb854d0ab6 0x207440b87b108f6 0xce42ff8603101a 0x11a611982b30f82) (w 0x1ee424e88c50e59 0x9e427187bb0a2a 0x1243e087770446 0x1512111c6fd0f1a)) (q (w 0x1ee2271c59309d6 0x1eec26684cf042e 0x14ec3df84d70aea 0x138c2a6855b0b1e) (w 0x4143d8844f089a 0x1d3c3dd421781e2 0x6e40ed87b90a2a 0xb6c031811289af))) (q (q (w 0x44e2f9880d0276 0x41410b847b0f61 0x17fc301881d0226 0xa2c26b878d066a) (w 0x1eec26e887c842f 0xaac45c833b13ae 0x1ec210bc28b042e 0x138e07881051092)) (w 0x174426b853b8226 0x220c27285970ac6 0x104419a85ff0c0a 0x9cb))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(1,133606166216734),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1116991675178483832),(14,1490998),(16,174),(17,127008760782983),(18,599229175598864247485581377675),(19,128106460790951),(21,16309346517),(25,92368641532038),(26,1540294300586926102),(33,120960977551507),(36,7896044233145682206806),(39,136354475983053),(40,134704335896755),(41,1269899),(47,1067447679351627914),(55,15503335559),(58,2332729673507802052769732639342624),(60,864778549428609088),(69,963137299869344482792256454666),(76,1017924578943811722),(77,16309305557),(83,8117414157133615882380),(100,1139544860908757149),(106,1121528813937524961),(113,963870386017198219),(114,7896026205551691227270),(117,111063963394187),(136,707150362641645626),(137,8377070974098597536367892620369946),(138,436951805691962506513655571898978661556246),(148,120410617389203),(161,16175087821),(178,5829873742162616893457),(185,123709823377553),(186,16926990841650492131713038),(195,1540278906819895321),(200,29922832695026112912244742),(201,16175112368),(202,94018043199622),(203,98416089710726),(204,124804368777350),(206,14905419600110310195234),(207,95117554827398),(208,99515601338502),(215,23757373539),(219,252569993078367505851036745751),(221,626464157735231702525732356240),(222,1139547611231781084),(223,571983915489858026226276548746),(224,127008761045127),(225,819750800968704134),(226,1035923583082487942),(227,1089973376620322962),(236,37782510797047329315872797),(238,1121530463943147701),(241,963817603619627039),(243,163830185680906),(245,127004197142558),(248,1121523315976298665),(249,837765199746654346),(267,1551067341093715214399716831762434643967624404897565507615),(272,111062554108075),(273,22198942558067096884916654972664636321921321582624),(274,15839371434),(282,1441249191900184608),(303,37783396492972694656450592),(304,11289920815357093109778),(306,4243192539750297124886),(308,309517654212968340240143351840),(311,837769598330101906),(312,1089973376620331187),(313,10551785325185745502233),(314,76473708765689468830515373),(316,8966081487461623865430),(320,114859759342597481028821024),(323,1540278906819895327),(324,132506654941360),(325,9335016375532414804054),(327,9298276039463032791218),(328,2711851),(329,1008911880251637793),(332,9187528005079620517974),(338,564565343267821089865560309846),(343,123617129618052973334986786),(349,11806208973589042167833),(353,13288988831),(358,15168282794),(359,1116998273120780440),(360,3449203),(367,1139547611231699126),(368,127008291610829),(369,7563957791726800871560),(370,80274080784414),(371,8966135553199758000274),(372,1933451),(386,3357699279667662995482),(388,1139544311153000629),(409,11806479192865622130736),(413,16980517040),(419,1540294300586926150),(420,14794739153262386675778),(429,1468229558448218118),(432,75264524664629064877375688),(439,27808651550416138681237526),(446,15503941833),(450,181425459003467),(451,181424519471114),(452,76473708765682324488224968),(455,123709756645530),(465,819754099772031030),(469,1026919683100868776),(474,12765561280206010277917),(478,1163403),(480,1026944420635943057),(484,139102986313901),(488,1032515441575152628765896966170),(489,282280555275775397087943393298),(498,1139543212379472041),(499,1121528813870399654),(500,9298253519815964197066),(506,8855274911783164182555),(507,1026944420837302425),(508,133605831123122),(511,139102986543292),(520,76473524172112207168249942),(522,931024605758256125913531342870),(531,10551947455322220896270),(533,76473081513328474905436314),(534,123709756276893),(538,127007150432391),(547,27808651491857247890653210),(561,124259512434863),(564,1489753301970984430392838205024445225345500140778473857046),(565,1026944424931451080),(569,1794249),(570,1026942225773822109),(572,15436792013),(575,1026944424931295389),(581,41875225666782005104206695762565955729),(582,1080987066475610142),(583,9150666051479402201286),(585,37782510941170765541015584),(589,136355885326525),(591,16242229475),(602,34759975013172765759053838),(608,7084252339176946802713),(613,1026944424930943129),(616,2454431560583041301546289728946210),(617,1950094376806252576),(619,76472454089818596015661142),(620,132504641470633),(625,8117531210035419668507),(626,189339275035848461329769527958129799701087225261588511),(627,123709823361177),(628,1117024664621220008),(630,1085495068780265643),(632,1441214007528095776),(635,124258572689581),(637,26296202859679909463449614),(640,1639371844329504812),(649,1135039063399170220),(651,26307592294),(653,9150404751430072582169),(669,562183028264145889799914945267970288648223),(671,1085497817962438868),(672,56826044448500371395133588),(676,133606166577322),(680,1121529913046376658),(682,13724918087124272185396),(683,14020088505352482938909),(684,13724936103172250435636),(693,1135043461982617780),(694,1080987068354658362),(695,16443342985),(712,132506990493871),(718,14351864145614343323654),(719,14698004619),(720,2312442300355490579888528234397714),(721,14942159955973048975366),(722,14315123789751604543522),(723,15089887040847405711394),(724,37783396492986988710264861),(725,3514655),(726,3547451),(727,37782916774058281973399612),(729,139104395583661),(732,3449113),(733,3514649),(734,3547417),(735,3416349),(736,3514653),(737,98416425255046),(740,8966135548799832473746),(741,3547423),(742,14647165183078376472610),(743,3579078222947868188698),(744,963869287847886934),(745,26576027750),(746,14020088512500852293692),(747,73450139653372013762625622),(749,30225064149931420949954570),(751,3350827),(752,3186995),(753,14315123807345938333762),(754,11326598117525976858630),(755,8523413684433464967302),(756,123615100291544634567647238),(758,3449143),(760,3547447),(761,3383611),(762,3416379),(765,1693419988129865753),(766,80273610948675),(771,3547457),(772,3187043),(773,2028448957264014187361744988487686),(774,3187015),(775,3219811),(776,11806479223652350337056),(777,3252579),(778,123616834470152191827386402),(779,15503999111),(780,3039575),(781,11806208973588706598929),(783,1139547609218121885),(785,16309330098),(787,34760196396652087761698838),(788,3514711),(790,3514715),(791,13758750865),(793,1049465171377447046),(795,15168397482),(796,711649014735487006),(800,132506990493869),(801,1035908187906162790),(803,1089951383434608754),(804,1080944184179867760),(806,544759813427198308464242081834),(808,5030567478077582886706445944324128),(809,111829918476942290041921591),(810,1819515829424324652),(812,1292566082363998234),(813,11585118278274758623261),(814,837768498281513018),(815,1860050425496748082),(816,3416435),(817,3039547),(820,15503941847),(821,11409399883),(823,136905372827849),(826,1445688469694595098),(827,11806208973589243494429),(830,1794261),(831,9003105606939157643476),(833,9298276039463032750258),(834,132505983885488),(836,4464634536726974890016),(838,11437373169657520209951),(842,11437499272096421175334),(873,15369691238),(888,14430134414),(889,14698274961),(904,10551929453568162258970),(905,1544803399785930808),(907,129757943210096),(909,837749804301860922),(911,864771402066083904),(912,76473708761179824573751496),(914,16980418748),(916,981864992377716826),(917,1008905284121591904),(918,9150666051479267508390),(920,810742502202261534),(922,26297161982271606736691214),(924,27808651491841852848709646),(926,864790096045736000),(927,1008911879311859776),(931,133606166544550),(932,133606233923750),(933,139103388950701),(934,8264979100320718872634),(936,6494015110253986848910),(939,8892141388779454971934),(1014,103371422700298190545747990),(1027,4021727996733640753158),(1028,126453434687504),(1029,16108011694),(1030,3383583),(1031,2629919),(1032,1445673074652561430),(1033,15168258187),(1034,9150593972441799458873),(1035,10551947470165694996502),(1036,13557424273),(1037,1292568830941724704),(1038,3449209),(1039,3088705),(1040,36574286156377732283760672),(1041,8264979067335235330075),(1042,133606233923782),(1043,125358755643545),(1044,10551929453568162258958),(1045,132506319184045),(1046,8486484160886587252763),(1047,2892063),(1048,1654799),(1049,788216806007496734),(1050,240188176272792579633177690143),(1051,11585118263981107462170),(1052,14765744338),(1053,1654855),(1054,15503909066),(1055,139104396017868),(1056,114852565094406981989916701),(1057,190771777732640),(1058,1679502),(1059,1117015862554853489),(1061,8855419025868775497821),(1062,86441553801713007995387935),(1063,8855139778499468304443),(1064,1163335),(1065,1094495670428213395),(1066,1135039062660710570),(1067,13288857745),(1068,10551947470165694996494),(1069,86441775180659589822799886),(1071,1094477525801844870),(1072,11437526296992653131814),(1073,10551974489564368805902),(1074,2629947),(1075,309514328670813196232205615135),(1076,8154325639884241059904),(1077,16980517096),(1078,123709823656089),(1079,1044962122311065775),(1080,1139547611231568050),(1081,139104396001482),(1082,19647258394216945615552526),(1083,3121505),(1084,1581086),(1085,1794183),(1087,8892141388778314014750),(1088,13688047119174080364604),(1089,3514721),(1090,2892097),(1091,309517654212945806846964482062),(1092,3121473),(1093,4464634531228745654297),(1094,3210102781039014453262),(1095,3383643),(1096,3579082731498653351962),(1097,2842939),(1098,2580767),(1099,1139536065151107225),(1100,1139536065151606984),(1101,139102919434394),(1102,9335065931070697578586),(1103,3383607),(1104,176479737380920),(1105,2629943),(1106,1414228693312036890),(1107,2810167),(1108,1292563883072208918),(1109,16980418780),(1110,3449175),(1111,2810143),(1112,3210048738393644548118),(1113,3383639),(1114,11584825526706189361181),(1115,1292563883072307222),(1116,9150548936445525671993),(1117,1139536064883155144),(1118,3416445),(1119,9335169527061703000269),(1120,9150670557827942875336),(1121,18136064257745605194104854),(1123,1094499518383005782),(1124,133606502359210),(1125,3416411),(1126,2842967),(1127,1544785255830536218),(1128,15503909006),(1129,14430052494),(1130,11584848044704326213661),(1131,139104395952309),(1132,8486484121853924925523),(1133,1134992872366907451),(1134,8486340029205837258813),(1135,8929061886975671803965),(1136,1121528814205984944),(1137,132506721837225),(1138,1062973769357050028),(1139,16309330130),(1140,16174882992),(1141,1121528813870309581),(1142,16174915754),(1143,16174096433),(1144,3383667),(1145,1715907196183052320),(1146,37783211921949166198521888),(1147,3039543),(1148,102814940921886),(1150,139104597450940),(1151,2028404384168011861222355525255174),(1153,1693419988063002680),(1154,9298275992726473170974),(1155,8043492053604476100638),(1156,13651153631026661179442),(1157,1116976274834137143),(1158,139104395591853),(1159,6863008486290155315225),(1160,3121467),(1161,1794190),(1162,15167774859),(1163,139104396001450),(1164,1666466560019808306),(1165,139102985822269),(1166,139104597450972),(1167,16309346505),(1168,7084261359569871495198),(1169,1080981567977562198),(1170,13651108582383788974135),(1171,9335079442422691348680),(1172,14430060745),(1173,1445686270402904086),(1174,139104060407989),(1175,11585073225236054728730),(1176,15503794318),(1177,132506990731465),(1178,231455318769768),(1179,2804242887868810346502),(1180,14698561690),(1181,190773388542056),(1182,9150449786876590481433),(1183,1654919),(1184,86441553801710807428620317),(1185,1094495120404332698),(1186,127008023068814),(1187,37783211917454912755327005),(1188,120960977641674),(1189,123709756686541),(1190,7084252354570109820987),(1191,125359158296776),(1192,13557424287),(1193,133605831188693),(1194,125359426822348),(1195,15101296673),(1196,13651113095330339184727),(1197,136904500322508),(1198,125358554316999),(1199,1026944424931418269),(1200,124806650757288),(1201,1094498968963555482),(1202,1794246),(1203,1139544861244612796),(1204,118211594494102),(1205,9298249016208954138736),(1206,157786428899360),(1207,3579082699059637731350),(1208,10551929440923711389721),(1209,2842911),(1210,1418651476888338446),(1212,134156727935186),(1213,1292566082363932698),(1214,9150566931049000927325),(1215,11806479192865420607517),(1216,1121529913381609641),(1217,136905372786864),(1218,27808651491856696322809878),(1219,125359426732185),(1220,113650834045416351547719712),(1221,113650834045416351547523097),(1222,10551803340134145040406),(1223,5756068777307792465944),(1224,127008023134358),(1225,12765709902292852490266),(1226,1562812850090295378),(1227,8412701696994047139994),(1228,139103389311181),(1229,16980394189),(1230,1544765462205054998),(1231,16926990841650492131721238),(1232,120960977616923),(1233,3210102781589172961294),(1234,3210048751038095417370),(1235,1085494518957400233),(1236,9150404784419448447030),(1237,8412710711340798935190),(1238,1878064824006230066),(1239,132506654736553),(1240,1139536064882999453),(1241,136904701657289),(1243,126454441320478),(1244,1163339),(1245,126458535788744),(1246,12765561280205473407007),(1247,11437499272096421175318),(1248,2515308503280075497729613917339700),(1249,13651113095330674655303),(1250,3579082729299630096406),(1251,8412526040113959207050),(1252,1697892797673570336),(1253,981870484633411611),(1254,75264524642109965081100456),(1255,1121529913046130869),(1256,4464580475937112916000),(1257,1139544312227045589),(1258,1974501),(1259,1139547611231748280),(1260,15503802569),(1261,963853886832238615),(1262,15101239456),(1263,9335151509363786260680),(1264,711654509138894875),(1265,1418702609883824188),(1266,136905372827879),(1267,7896044219949998620695),(1268,4612172457219889520669),(1269,963870386016215063),(1270,1035926881885814886),(1272,123709823361169),(1273,123708816728209),(1274,4464580475936844415008),(1275,8892393559564879331360),(1276,10551803352778528759833),(1277,11806208974138932191257),(1278,134156726722611),(1279,11585897383967863488556),(1281,1711498158918238300),(1282,837769598330101899),(1283,120960977551387),(1284,1292583676697788442),(1285,2892057),(1286,940939013525403965817992208413),(1287,1292568831210225696),(1288,1135039062661095628),(1289,284744042757759830836367278102),(1290,1139544860908806301),(1291,1135039062661112010),(1292,35560540662162895937369245264870891546),(1293,10552235715936553009183),(1294,12765709898993713274909),(1295,1324114368224616471),(1296,9335169527061367455956),(1297,3039579),(1298,1794063),(1299,125359158288584),(1300,14765744275),(1302,1558357077675171922),(1303,963137300016918435382201303046),(1305,1139547061408858332),(1306,11806353092076122865689),(1308,277331515718200797126260490274),(1309,1085494518957547718),(1312,132506990485703),(1314,76171477315283916290687186),(1315,133606502359242),(1317,1139544311555596466),(1318,138555110105268),(1321,139104395796679),(1322,209463475404832),(1323,176478126571552),(1327,1819510327235371014),(1329,127008761258150),(1330,16980517065),(1331,8929215044004330766538),(1332,1089994819580379341),(1333,123709823656093),(1335,1139547061341651158),(1336,1666447868389384242),(1339,9335137935332045422624),(1340,1414224295265525810),(1341,139104932995303),(1342,1589839395187032124),(1343,8560329705972183711912),(1344,1851531),(1348,136904500240588),(1350,136904500150425),(1352,139102986518701),(1353,11806479192865622130720),(1355,11806479192865622065184),(1356,1139540462862180509),(1357,139102986281117),(1362,960671696029296940649682370594),(1364,616566985867709920896671506464),(1368,120410079993883),(1370,1679558),(1371,15503909069),(1376,1622091),(1379,15436792010),(1380,127558852821207)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x156c2cb84331361 0x1edc10b84e51172 0x13641ab42178f1a 0xd5a272c7b70a1e) (w 0x1eec28a85d707fe 0x15842b185d109ca 0x18863db85970b32 0x1a7c0bb8031011d)) (q (w 0x1eec28a85d68c97 0x158c2c685d10a56 0x151c1e388908baf 0x26c43d881050bae) (w 0x1044310845308f6 0x85e3db821705d6 0x85c3d9848509cd 0x139e0bd8896842f))) (q (q (w 0x1bf43bb8223042d 0x174210bc0490f82 0xa92111c28b0612 0x113444d839307ae) (w 0x88a152c7b7089e 0x1214111c3c904f2 0x1d7c37e87c108d2 0xc26208862084f3)) (q (w 0x1ec403188530549 0x44c40b813d01e2 0x27ec26b85ff101a 0x1ddc18482eb0516) (w 0x1afc02487c10ebe 0x8bc1dc42a593d6 0x27ac13c82a4845f 0x1ddc02486bf0dfa)))) (q (q (q (w 0x1ecc4b68816854b 0x114c23d84850f62 0x85c4f582a50793 0x1f0437e878d0eee) (w 0x61444b42178092 0x15342ad8650854b 0x104622d83b487af 0x1514463891d0f75)) (q (w 0x1b743c682f107ae 0x85c3bb80490f82 0x168c2ee81e687af 0x344069803d03f2) (w 0x263409d82db024e 0x180440685f30b7e 0x1c8c3d083370bfe 0x1d7c11980f305e2))) (q (q (w 0x11a622986fd0f1a 0x1514463833b0f75 0x174402b821a8baf 0x16fc11484d7024e) (w 0xcd42ff86010226 0x158c24d858d1172 0x1e3417885d70ab6 0xf5c234845301e6)) (q (w 0x1b7437e80490f82 0x156202bc777042e 0x165c3e0411387da 0x7340db421785d6) (w 0x15d443089bf096e 0x1c8c3da87bf1172 0xbbc3af87bd04b6 0x17420dbc78d05da))))) (q (q (q (q (w 0x1ee426381df1536 0x73624c81b10976 0x40416e803d0275 0xac406880d30322) (w 0x15a40e686950542 0x85c2a68535036e 0x227c2f988f1103a 0x1f042ff8603101a)) (q (w 0xbbc3af87bd04b6 0x248a0c8c78d05da 0x17443d98247048a 0x22e42cb85691536) (w 0x8cc3e081910672 0x139c0c8c78d05d6 0x73637e87c10f6e 0x17fc2f984e305b1))) (q (q (w 0x1e340e68233066e 0x1d7c3de825b0dfa 0x163c2708528839b 0x149414c42178516) (w 0xcdc15588b90afe 0x135c29d85ff066a 0xa2e3c685970516 0x4141e3844d0f61)) (q (w 0x23c416c853701e2 0x13942e842998be6 0x1eec10b8599121a 0x22e42b485670a4a) (w 0xa642ff8335066e 0x1243e0828b0a9a 0x1d7c3de825b0f1a 0x6bc32f42178eee)))) (q (q (q (w 0x18542ba864f0ce2 0x1efc45c83390a46 0x14543c687230f6a 0x1eec28a81ae8517) (w 0x7242d284e50c12 0x6dc2b485670ba2 0x227c478881d0a6a 0x1c8c3da85ff0c06)) (q (w 0xbbc3af87bd04b6 0x6de2a6878d05da 0x96c14585030f75 0x1e34176875f0f7a) (w 0xbac2cb854d0b32 0xa661ff8a8c8517 0x166454d81b70516 0x1edc10b82eb0b2e))) (q (q (w 0x6de02487c10eee 0x6da145c50f1519 0x1bf40248777039a 0x14943dd41b780ae) (w 0x1edc2c98a8d0a1e 0xc4c10484f487af 0xa2a1f6c4990b32 0x193c0d7428b8f6e)) (q (w 0x1eec28a861508d3 0x15a429a83ed0516 0x22e415683d70a9a 0x1c8c3da8335066e) (w 0x17dc16880490f82 0x96c16c85f30bfe 0xbc4079875f0f7a 0xfb63bb878d0dba)))))) (q (q (q (q (q (w 0x6de02b86fd036e 0x3cc36e82230399 0xcdc2ff85f305b2 0x1bf43c687c10466) (w 0x214c187826e839b 0xb6408287b10612 0x22e419a85ff0be6 0x1e3402487c10eee)) (q (w 0x231c2a1422384b2 0x9bc14580b70f76 0x156c0de8597061e 0x1243e082170446) (w 0x22e42ad83d6837b 0x17cc2ff8335066e 0x1b741f680f305b2 0x1f043bb81cd037a))) (q (q (w 0x96437e878d0092 0x5dc02f41bd836e 0xa3409781330b36 0x2405980a90352) (w 0x17a0e3c1c704e2 0x4bc09981770432 0x172400480b30152 0x165c2cc853d00a2)) (q (w 0xbac17886dd038e 0x1f043bb81b7037a 0x1ef2028c78d0092 0x1ddc12c825b00ae) (w 0x24ac19840578ebe 0xacc37e89eb0466 0x27ea02fc75f0d7e 0x1d7c4f582b3022a)))) (q (q (q (w 0x17e37e805f0d7e 0x456079865913f1 0x259c226854d14e1 0x3c408286610f62) (w 0x6444df8a190bd6 0x27ac3e082790f7a 0x1d7c35f82b30dfa 0x17c17886dd05d6)) (q (w 0xc243e041918f1a 0x6443c6805f05d6 0x1ddc024805700a2 0xf1c4d08a188323) (w 0x1ec42cb854d0a6e 0x17ac2d58661102e 0x6443de89bf0bde 0x27ac159805f05d6))) (q (q (w 0x1d7c3bb80510d7e 0x1bf43c680490f82 0x20d43d9405180ae 0x1bf423d84850f62) (w 0x3cc33a405f88a6 0x34c01b859c8323 0x3cc4c6813b01a2 0x16ac09381ff0b4a)) (q (w 0xab416c85f90b82 0x1e8419b83350562 0x1e343af87230f6a 0x14b201bc0f308a6) (w 0x64401b41b789be 0xde37e805f0dba 0xfc16e88931379 0x344069859d007a))))) (q (q (q (q (w 0x17e08281390276 0x192a0c8c4331171 0x17c03185a50472 0x1c8c3da87a10276) (w 0xce44b68233020a 0x1ec43d98a570322 0x1b7423d89b1090a 0xdc17782f105da)) (q (w 0x1bf43c6875f0f6e 0xbc408a403788a6 0x1afc4f583c90dba 0x1ddc02b8051006e) (w 0x1e3402487c10ebe 0x1e3437e81e30dfa 0x1262ad8596806f 0x24ba01bc329006d))) (q (q (w 0xda028c5ff0be6 0x204c04c40378636 0xdc3a240578722 0x17e1d68356806f) (w 0x28ba08ac52b11d2 0x34404540fd81fa 0x346241895a8117 0x44c29c4191892e)) (q (w 0x182433681af0a6a 0xb7a089c5a50b4e 0x2dc13741bd893a 0x71e2b08596816f) (w 0x4520e6c9eb0df9 0x121424b411587f6 0x116408283d083ff 0x8661928036842f)))) (q (q (q (w 0x85a111ca550ba9 0x14aa10bc105114a 0xdfc4d842718496 0x21aa13cc9d70092) (w 0x98c525428b83be 0xcea184c49d05bf 0x247c1ab43318466 0x35626a80d48793)) (q (w 0x125a10cc2190e89 0x179413043d1830a 0x201422c87ce87af 0xcd42c1857687db) (w 0xd0c20744338ce2 0x27c1eb449b867e 0x8e419c409f831e 0xc4db43d78562))) (q (q (w 0x22dc38844d58e12 0x11642c444d781ae 0x138628684f889bf 0x25ba271c24b1305) (w 0x137426444e581ea 0x242c28d86b68993 0x242c49e86ba89cf 0x27ac06786b28a1b)) (q (w 0x2c4e3451b880e 0x89628482248a53 0x14de4a0845b12d9 0x139229dc359068d) (w 0x239c3f444e588b6 0x1ab415a86968a7b 0xe5e1cb84f88ab3 0x1ffa2c1c9070e1d))))))) (q (q (q (q (q (q (w 0x1f2a2c4c6e70602 0x15ca2c6c6e701ea 0x1d82251c4a70946 0x4c22c7c7b101ae) (w 0xa341d545c180b6 0x172624e880a851b 0x17022ebc05d0259 0xc3c09745c18622)) (q (w 0x94c4d740c18182 0x182615a85788bcb 0x3e1d182b5001d 0x2c003800d0c91) (w 0x96c1e585388c43 0x86e02d821a8c97 0x4b618a82150259 0x168a107c20f1219))) (q (q (w 0x143c4f241098212 0x41e0838108842b 0x14a2084c14f0db1 0x77e0ef8207840e) (w 0xc561d5800d05cd 0x143e0a781590d21 0x1c3a328c3ab05cd 0x1a4a32cc78910b2)) (q (w 0x26320b2c50f02ca 0x12b4472450f829e 0x19d60a586e08cbf 0x1aea29bc14f0a6d) (w 0x1aca34fc15b02aa 0x194235bc15b02da 0x1ca2328c00d12c2 0x1e006800b000e)))) (q (q (q (w 0x2e0aa814f0d61 0x2c35981610da1 0x5863f286208017 0xcf2003c7c7000d) (w 0x2620bec17d049a 0x140c47246218722 0xd445788168d7f 0x196632c87d08dbb)) (q (w 0x1f420bec30b02f9 0x123a391c789020a 0x1d3e25883650da6 0x1de23aac4ab0989) (w 0x65427e475f8e9a 0x1ec603e88328eef 0x9d228dc2970a35 0x129451c42758352))) (q (q (w 0x7660a781d88f67 0x139208ac1930229 0x8342944193829e 0x173e07d85ce89cb) (w 0x1a4221bc9dd086d 0x263c35947b982a2 0x1c240a486e68f7f 0xf4423689868f83)) (q (w 0x1efc0a487b888db 0x204e24d87a08f73 0x59435186750e01 0x19d63e086c882cb) (w 0x13e23e0c1490dc1 0x27f41da42218442 0x20ce2f9888f05b2 0x112241ac06310b1))))) (q (q (q (q (w 0xbe445a484987ba 0x2106230884090a7 0x1a4a12ac2550229 0x1ee43df86d102ba) (w 0x1e0c28a87808f73 0x1f6428a87d68f7f 0xf1c229883890bb 0x27844e586fe90fb)) (q (w 0x1ff428a87f69137 0x22960ca88548fef 0x22d634f86b70df1 0x1ae20b5c16b0d35) (w 0x190a45bc77302da 0x202a321c6490a2a 0x295426f48b9864a 0x285c02148c588b2))) (q (q (w 0x1ac1de48c78722 0xf1c22989c480d7 0x3ba1dec451089e 0x320bbc0bf02ee) (w 0x26c42e0812f061e 0x114605f802f0062 0x151a084c1090df1 0x214418243d587aa)) (q (w 0x27d2182c3b70706 0x1b42290c5250a42 0x4240b3c16702b6 0x1e5c0ad87068213) (w 0xce01980ee8b83 0x239e38f815b0c71 0xd5a474c9b91309 0xc9401047218e42)))) (q (q (q (w 0x245c104827491f7 0x245c34146bf8d7e 0x6640ca81a1032e 0x68628288c0832f) (w 0xeca480c4ff1481 0xca401049079482 0x2cc05a854a9217 0x5bc0b6868e923f)) (q (w 0x248e0ad873c82df 0xdb2495c10f11cd 0x56c3ca436d8062 0x1cc1dc493d8e0a) (w 0xd2c28489de92cf 0x12a40d5865e92ef 0xf562b083d48cbf 0x158613583e10a95))) (q (q (w 0x96004811b0049 0x46e1a883a914cd 0x161a1d4c755091d 0x198c497448f91e6) (w 0x961c980248cc7 0x25523aac38b12a9 0x20f446088f38a0a 0x73220dc41b0eaa)) (q (w 0x58c34741cd8a36 0x57c0b486908a37 0x146e28d86b0931f 0x23d2452c19f1149) (w 0x22924d0c3010a9e 0x84403048a58332 0xd5a030c08d011e 0x263c28d42118fca)))))) (q (q (q (q (q (w 0x1f96286875a8a37 0x1a460ab814d0d21 0x25cc4c7c105087d 0x56c3c749b5902e) (w 0x53436f49b98dfe 0x52437c49c58dfe 0x1ac24e3c6d90d76 0xbe422346b182a6)) (q (w 0x32c408444781f6 0x5a4351481193f6 0x1f0a0b7c16f0d86 0x93c00346a39372) (w 0xc6c010424f84a6 0xadc0d9829e84a7 0x1cfe39f87989373 0x85a353c23d0d4d))) (q (q (w 0x275e2e282178bea 0x1d6a358c14d0d61 0x14543ff49dd864a 0x210c4de49df8ff2) (w 0x12ac53f484382b6 0x1c024f7c4a9034e 0x4243c886e1029a 0x22a6454813893eb)) (q (w 0x23024fcc24b0511 0x1a447349fd8a06 0xbc4507898c80d3 0x28664f082d89403) (w 0x20ca427c84f0f31 0x57c368483381f6 0x271e4e386b10d66 0x1a4a0dcc1b90991)))) (q (q (q (w 0x1c32264c6d102c6 0x27f2515c7dd02b6 0x1a4426449fd8e4a 0x2104488865a8993) (w 0xb6448885d48d23 0x18c0d882308bab 0xce409e829f0466 0x210630385cb0be2)) (q (w 0x7364f581cd0de9 0x111a488c99d0815 0x157c18a444788c2 0x141c32043158cfe) (w 0x1906457840e8a0f 0xda457c8930769 0x203c549499d8632 0x45424b49eb90b2))) (q (q (w 0x28be079813a822b 0x2861f580a10c15 0xfc61f880950c15 0x84e4f282131305) (w 0x31c07480950271 0x1c2c1948752812b 0x1e6a305c15b018f 0x182c4c1c7530636)) (q (w 0x182c24b87da8c17 0xc6c3a949e5828e 0x58c26586e89463 0x1e6c30587db0fd2) (w 0x31a0b1c6ab1462 0x1fa41e086e9029a 0x28c43cd860b0fb6 0x215a063c9e502c6))))) (q (q (q (q (w 0x1fa423f816386f2 0x54c385860b0fb6 0x57c37481690d56 0x28c43cd80c70d96) (w 0x1f6c0a9870b02e6 0x1b2c0b486ab0c16 0x31e518879b018e 0x191a0b9c3790765)) (q (w 0xd43c744cb80f6 0x1e6e428840c8c17 0xd23edc1510d75 0x190409f47138e26) (w 0x279612d84d690a3 0x103a518c3cb0885 0x198c32946198c32 0x25ce4b984428cc7))) (q (q (w 0x135a1b0c66f06c1 0xee2337c25b020a 0x33c3ad4a378112 0x139c3f24a398d76) (w 0x1f96229843c89cf 0x189245fc481117d 0x96c48849ad935a 0x28f6192876a9223)) (q (w 0x8251fc25b0541 0x144454c4a438642 0x4144b988588a23 0x20460a988109493) (w 0xa461c3829103cd 0x110c0fb8045073a 0x18b416e82d9131e 0x14e433386650b5a)))) (q (q (q (w 0xb404741f7820a 0xc8c37e402d80da 0x26720f1c1e30432 0x78e0f1878d062e) (w 0x12521cec4830bad 0x267644185d788b2 0x1d12525c27b0b41 0xde01b87458642)) (q (w 0x20821fbc17b07ed 0x14ac2938233099a 0x18c445682869043 0x19c44c54a4f8796) (w 0x235c3b8498b8bfe 0x7f414188fe94a3 0x25407481d10022 0x25609e80ed0672))) (q (q (w 0xedc1dc8379144d 0x1f2c2c6844083a3 0x1714465845308de 0x2ec1f5812483fb) (w 0x49404280e6824b 0x53433b40858176 0x25604a83348177 0x742073c9c50f1d)) (q (w 0xa0e24b812580e6 0xd1c206858f0dfd 0x1e1c15a877287d7 0xa0e141802091ff) (w 0x1db438580c71051 0x1f2c0828782938b 0x1a7e34f879094ab 0x26fa429c89510a5)))))))) (q (q (q (q (q (q (q (w 0x33c52cc40d114e 0x26fc4518a9294b7 0x2986277823094bb 0x26121b0c50506c1) (w 0x108c3654a6d9582 0x29b406b80cb0f7a 0x1fd41af83250eda 0x11ec3e685150ea6)) (q (w 0x237c17988031362 0x242c38580c70fd2 0x1ef2536c4530f0a 0x21340318a7191a2) (w 0x242c38580c710b2 0x1ef441889c494e7 0x29cc3e68391107a 0x1fd440683250eda))) (q (q (w 0xcdc28a85ff0ea6 0x1e1448580c714da 0xd6432081389063 0x11241dd80f1078e) (w 0x1db406b8391089e 0x242c38580c7064a 0x191a224c8310042 0x1d4c03b807b1452)) (q (w 0x132a224c8310892 0xd94021894501d6 0x14543a987f50722 0x3ae41884490f7a) (w 0xbac36582991001 0xcdc40182b3056a 0x20342ff8a970672 0x1fd4192876d14e6)))) (q (q (q (w 0x31c3f485150ea6 0x20c407587cd0f0a 0x41448987cc81d7 0x3aa14cc90b0e16) (w 0x9c53040eb8a4a 0x14b429583b70772 0x9e192824b00e6 0x3ac3fd84498042)) (q (w 0x1b2c54688008997 0x1fa415987f5856a 0x271606b8a709063 0x20c440182151001) (w 0x31c54b8339056a 0x13fc179858a842b 0x11ec1d98a411006 0x1ba4227899708a6))) (q (q (w 0x1f3407880f30722 0x31c3f488590276 0x17fc406890b0e16 0x209a374c601117a) (w 0x1ef4365849f0286 0x35c3e6c0cb138a 0x1d4c09c83250eda 0x203437480630532)) (q (w 0x1c2c06387e90bfe 0x7bc27e46e99216 0x1c443e64395872a 0x1c2c06387e90272) (w 0x1f36192876d1216 0x1b2c40882bb1549 0x191c04984190b3a 0x1ccc3f387ab06ce))))) (q (q (q (q (w 0xaee485870b018e 0x1ef4323c0d70819 0xd5c1ca82bb0e67 0x242c38587e90286) (w 0x171c45683250eda 0xaee1ac82990f9a 0x85411984ed0461 0x1db424f84c3097e)) (q (w 0xd743994215864a 0x1c2c1ac82150576 0x22b4192876d1216 0xee414c87cd0b8e) (w 0x1d4c192876d07ae 0x1c2c063806700ca 0x191a15dc6e91216 0xc943b685c7115a))) (q (q (w 0xa6409d83b906b2 0x130e063890b0e16 0x237c401861f13f9 0xacc4088a9305d6) (w 0xd741ab84190d96 0x50c26187bd06ca 0xc943b683b9042a 0x1aac15d86e90fd2)) (q (w 0xa6407587fb0996 0x31c485870b0f0a 0x27ec3fa42158042 0xcec40182f31526) (w 0x89c116876d11da 0x1ba410a8021064a 0x242c38580c70fd2 0x31e07587fb0f0a)))) (q (q (q (w 0x260a075c21f0675 0xa2c19d40c7818e 0x3bc1c0894e842b 0x10a4217838881df) (w 0x15fc2b3895c843f 0xa660c180908517 0xaee06b86411051 0x1a7a1c4c2430755)) (q (w 0x22d4361870102a6 0xcdc44484de8757 0x130e4f9895a8853 0xcda265c60b0f19) (w 0x1c02276c7990b12 0x24f43ea45678b06 0x7b60f684f48b07 0x1032305c3250edd))) (q (q (w 0x214c4c6461f819e 0x125c53288988c8f 0x14c426f469f93aa 0x22f416c84df931e) (w 0x4142e285f51196 0x104a355c45910b2 0x1b2e1b283e101c2 0xcf2272c4ad09c9)) (q (w 0x1a6a374c2510592 0x132436c86f90296 0x60e0c186e88e67 0x25da1cec17f0739) (w 0xeb408d46e986a6 0x6160c282828237 0x176a141c9d51181 0xae452d45db831a)))))) (q (q (q (q (q (w 0x87e218821e8edb 0xfaa050c3430141 0x57404243eb880e 0x1e161ac840e810b) (w 0x23423c6c9210de9 0xf2c48440238046 0x113c08886d68f57 0x44621d845308ce)) (q (w 0x1b0a233c8b70ef5 0x216a005c00b0f82 0x149a3dec2f313ae 0xb34282852b03be) (w 0x1b04065876083bf 0x4b6096812e8f83 0x1f3635c82c10f0d 0x152a3f4ca0503e5))) (q (q (w 0x1e72136c3e104da 0x1e3438647f59456 0x200647f87588ff7 0x1dac3cc82b50ff9) (w 0x214e15a8a929063 0x1e4442dc2f31021 0x1b5c18087889113 0x158c06448b791b6)) (q (w 0x1b3c4c587fe9183 0xe26123838891b7 0x9a246fc55b0e41 0x280c27c426985e6) (w 0x116431e81f3117a 0x15343cf85d70346 0x21c419283ab038a 0xc9c07082a90a8e)))) (q (q (q (w 0x1418f86cb04d6 0x7163c7879107c2 0xaa627984e509f9 0x96c221889305b9) (w 0x229c20744e58796 0x24743cf440f8542 0x1e5a365c45308b2 0x1fe2453c7990a2a)) (q (w 0x96c40148ff8a2a 0x200e16d82dd05e6 0x176a0eec55f03b9 0xb6416b804103ea) (w 0x1b441788a188083 0x9041228730923b 0x253e4f989549243 0x27841da8893125d))) (q (q (w 0x290c1e586f705f2 0x2576368841d0dfa 0x1bda348c25b0d21 0x257438686911486) (w 0x1b4423586ff08a6 0xc38586f508fe 0x1c1444c870f11f6 0x1bdc18088f88007)) (q (w 0x23e618b87fa8603 0x23e418b85a90df1 0x1bfc37a86910dee 0x11fc368870f08d6) (w 0x1c2c38288990e1a 0x289c56345a991f6 0x1a460018705083a 0x145438445a98b52))))) (q (q (q (q (w 0xc02385c7070deb 0xa0a180c58b05f2 0x114c180405f80be 0x13fc23f86d10e1e) (w 0x226400186910506 0xbe441943018e0a 0xc043408a430dee 0x1c3c23586ff08a6)) (q (w 0x1c1444c847f0da2 0x100402f43018b52 0xc38286910602 0x1a9a001c5a909aa) (w 0x14543f0405f8a2a 0x120423e88990422 0xd3c092880a8603 0xde418041258602))) (q (q (w 0x2754529889888fb 0x89c010447d88fa 0x1b9439c87068b53 0x16a419d46918f92) (w 0x109a353c47d0772 0x1b9c3e5870903fa 0x121422986910a2a 0xe0c40582c308de)) (q (w 0x11f41dc80630766 0x225c3dc41fd8d4e 0xd3c16181fd028e 0x1a9c4058301024a) (w 0x862092c48508fa 0x278436b41fd8e8a 0x1e5444c40f581ea 0x121437188988587)))) (q (q (q (w 0x272c07a87788603 0x11f6504813881eb 0x17d4497891b0ca5 0xacc3c746918cc2) (w 0x55c35046a78d82 0x91c1f247398f1e 0x1c240a686e687cb 0xd6c30685b08e8b)) (q (w 0xfbc13e8029017a 0x28c2dc80e901da 0xa609e888d0b8e 0x171c00a85b901d9) (w 0x32c0ba813d0052 0x23341da40158572 0xd82014c3cb006a 0x6dc1ab427d86a2))) (q (q (w 0xd6e24e891e836f 0x1b343ce850d1469 0x71e24381c686c3 0x1b821d3c3a71079) (w 0x11cc1ab43b582be 0xdd41f843ef8cfa 0xd9455a88268a1b 0x108c21281a08c1b)) (q (w 0x6863ca860d104e 0x37606d80dd0e3d 0x18363ca88f309f1 0x19f61db822d0041) (w 0x278c16d460d8c1a 0xcec10a82568dc3 0xf8c08b893884af 0x1ec010407980f2))))))) (q (q (q (q (q (q (w 0x12c087871e8f73 0x82419c7b91272 0xf8c38f888d80ee 0x24e2419c7b91066) (w 0x1ee4446871f07c6 0x271c4a58986911b 0x155a479c79513ea 0x21a44b2846b1202)) (q (w 0x18ec45384950f22 0x28bc2e2880d117a 0x1dcc41c845311e6 0x12c38f83e30232) (w 0x18c41986d9111a 0x1be421d87b90f2a 0x24e203cc4b100f2 0x245438f83e306b6))) (q (q (w 0x1ee403c8797093a 0x8b4476895480f3 0x6dc342812c845b 0x156c2ae855f044e) (w 0x8b40c485fb0f3a 0x1cc2a686bb0f2a 0xf0c04283d28313 0x232c2df8411077e)) (q (w 0x4fc2e385b90b8a 0x8b43c84085820a 0x1a6c0c486d9010a 0x1e4c3ca852f00e6) (w 0x207435d8093080e 0x1dcc082813f0b8e 0x1be403180790f1e 0x1d6c52188a70042)))) (q (q (q (w 0x170c05280e10a8e 0xf8406280df01ba 0x237a042c7b90e3e 0x175c365879f07fa) (w 0x1e543068791092a 0xd740a888a7014b 0x1cc01040dd8826 0x18ec06e869b01bf)) (q (w 0xec4031813f101a 0x1ee438f83e10826 0x1dcc03c878f020a 0x15f40e240dd8d76) (w 0xf8413585470872 0x62628a879881c3 0x151c20280e10c1a 0x32c3ad826b0172))) (q (q (w 0xd743cb86bb01ba 0xf8404284130762 0x21603c87b90e3e 0x21604281a1114d) (w 0x21437c807d0041 0x2943cc40859486 0x4ec40683c50c76 0x1a6c37c87910526)) (q (w 0x1e541168188814b 0x1cc1bc83b1014a 0x2b4078841300fa 0x1dc38f8085016a) (w 0x1e43c787b900c6 0x273203ec0210f2e 0x2161f388e103aa 0x1e6435481570e11))))) (q (q (q (q (w 0x1a6c1fb87da814b 0x1a941fb40b98f2a 0x2e40a981570d1e 0x263a05cc7330526) (w 0x194a06ec3cb149e 0xac1e440e18a9e 0x68608284428313 0x1f143f389590f69)) (q (w 0x1aba0e2c4a70942 0x89e35086ad0f56 0x262116c7390dfd 0x203c40b426b8716) (w 0x1c8c4b843799526 0x1b8a1d8c6cf0e1e 0xefe3ca8705029a 0x271c4fa81850e65))) (q (q (w 0x61426443bf877e 0xcb44fa86b10dc6 0x18c15d43c38da2 0x181c21943c986b2) (w 0x24421e9c62b1166 0x221454943e78796 0x14ac11081f287fb 0x23b41c585050a0e)) (q (w 0x10460658816880b 0x32219c0631089 0x104a006c3070616 0x150c2a384bf015e) (w 0x18b421e43078af6 0x31e19080c68873 0x9d2250c3590c3d 0x1d4a107c257041e)))) (q (q (q (w 0xae414f40c7818e 0x14042ef865684af 0xe402c81e783ce 0x9d6093858b03f2) (w 0x7e401c80590521 0x232c09382db0882 0xeea01cc5bf0bea 0x1661c8836700f6)) (q (w 0x7e62e388ad0f35 0x7ec022839f03cd 0x17fc44782690882 0xf2c0fb41e7952e) (w 0xc64192874083f7 0x106c28a86c88523 0x10741c5883d0d8e 0x8d21b3c6c512aa))) (q (q (w 0x13fc31a852b0c0e 0x11844f480fb0882 0xca435a40fb85e6 0x13263a380c6846b) (w 0x14061ab835d10ad 0x8d636182350d6d 0xa5210bc217018d 0x20407642c7858e)) (q (w 0x141e06583668103 0x31a146c4af0519 0x114c4da45438a96 0xc5c472454b8d22) (w 0x157643880c68aaf 0x452283c50713b5 0xc1e8457d8496 0x28e2001c42f0e66)))))) (q (q (q (q (q (w 0x1aea2e1c0cf046a 0x248c4904235846a 0x1bda122c241048a 0xcce37c870f0666) (w 0x1a3a2efc2010f65 0x1aca306c69302a6 0x5a6306816902ae 0x25e2306c105106d)) (q (w 0x10232bca450aca 0x1060e7825b055a 0x772342c8c9018d 0xf7406341dd893a) (w 0x98e13180c687bb 0x31a133c267018d 0x1594063455f8abe 0x158e2b180c68acb))) (q (q (w 0x31a2a2c545018d 0x127406345478a8e 0x1a3e42f80c6893b 0x31a2adc55b018d) (w 0xf8c06343db87b6 0xf861f080c687c7 0x127a348c943018d 0x258c063449f8a5e)) (q (w 0x1ac64e980c68d4b 0x288235aca45018d 0x209406346b78a5e 0x1c7e4a980c68d97) (w 0x31a1fcc3f9018d 0x14bc5334739948e 0x19fe33f80c68e83 0x28ca3a3c52f14d1)))) (q (q (q (w 0x26c06347538a5e 0xae01580c68137 0x31a1f4c3e9018d 0x1a0c063428f851e) (w 0x1e6e297896a8d07 0x31a024c049018d 0xc24063427984f2 0xb7e16f80c68613)) (q (w 0x31a3d5c9cf018d 0x6f406342e785ce 0x15262a480c6837b 0x31a3dac981018d) (w 0x172406344d589aa 0x1ee64bc80c68b93 0x31a2b0c561018d 0x14bc35f43d587aa))) (q (q (w 0x46e297811a8d7f 0x920cbc197018d 0x212406340258a5e 0x1f9e29788be8fb7) (w 0x31a328c651018d 0x1d240634315862a 0x87e297821e8e93 0x31a311c623018d)) (q (w 0x230406345518aa2 0x200e2978802904b 0x31a136c26d018d 0x71c06347bd8f7a) (w 0xd6e1ad80c6838f 0x31a0c4c189018d 0x14bc107407980f2 0x71629781c4841f))))) (q (q (q (q (w 0x31a183c307018d 0x195c063407d80fa 0x31e0ee80c68a5f 0x1e0a0eec5590d35) (w 0x5b40b54559909e 0x195e15a89a082d7 0x26fa32dc8af0cb5 0x4c2419c5ff113e)) (q (w 0x1d0208fc0a7023e 0x11dc3a041319292 0xa6241bc351071a 0x100c0774299805e) (w 0x2cc2a340ef86a2 0x21264af8a6a8807 0x1da63b485150ed5 0x215e11984ff04d1))) (q (q (w 0x2a5c28fc51f0b0d 0x2004344485f85e6 0x21c63c3877b10d3 0x90e48682430041) (w 0x28ea180c3010b35 0x27242ba459b9482 0x287c14d4885856a 0x9540b2429b853a)) (q (w 0x29941ab416593ea 0x9560b28489090e 0x1f5449e830d0e49 0x1b5a0b2c16504aa) (w 0x1b0212ac6df01ba 0x9540a486b90052 0x2c18c801d0a0e 0x4dc4e3831703c6)))) (q (q (q (w 0x4dc005846f08a6 0x1b140a486e28053 0x5244aa80288293 0x2e09b800b0902) (w 0x2c24282530755 0xc7411a400b826e 0x2c43c40298d66 0x1e5c26d84c68293)) (q (w 0x9941ab84990976 0x1a9c27381b10f2a 0xa5c4df82a10566 0x5b43f6425584b6) (w 0x9542f786290996 0x9560f182970b86 0x954132c3270039 0x11ec244802908ce))) (q (q (w 0x5241d5800b090e 0xc8c1d5400b890a 0x2e242800b0292 0x1e543c8850102d5) (w 0x121c24283ab046a 0x1402014c00b0912 0xa40b7816d0faa 0x2c0a483ab046a)) (q (w 0x2e24284870912 0x1e42014c16d0769 0xa611a80290982 0xb0c0ae81630d35) (w 0xa44e386d90d76 0x11c0a2415d8016 0x1c4030808d01c6 0x57c3714047852e))))))))) (q (q (q (q (q (q (q (q (w 0xe0402340618d8a 0x99428d89c7028e 0x18444c8955138e 0x2c014848102ba) (w 0x233c01a400b8292 0x153c44540478796 0x23644080e080c3 0xcd2071c3ed0fb9)) (q (w 0x25343cf4145856a 0x11bc4554149916e 0x57e52b814482bb 0x1fc20b1c5150e2d) (w 0xbac17982f10602 0x5ae25684af069e 0x58e25684ab02c5 0x6ac0d681a713da))) (q (q (w 0x5bc437802082df 0x19fa12ac4ab0952 0x5ac08288c304b6 0x12bc25481ed0efe) (w 0x35c3e384ad06aa 0x69c0d681ab0ba2 0x6b40d3873d1592 0x6c412a87670356)) (q (w 0x27bc25484ab098e 0x5ae12a81630fc2 0x29fa0f6c1630da5 0x12ac0b187e10652) (w 0x1c140d382550952 0xca4382416382d6 0x99644f869482d7 0xb0e1a984a91421)))) (q (q (q (w 0x5760b1815d13aa 0x14f20b1c47b0625 0x9540d68623016e 0x95615a8520816f) (w 0x6b439281631155 0xca42c141638356 0x7b60f687b68603 0xca431380d70e61)) (q (w 0x6b40d388ab08a6 0xc040ae87d50356 0x2dc0ae83250ece 0x840f681630f8e) (w 0x103c06b816a82bb 0x1f1c36985d10796 0x21bc3b3825b0586 0x13140d883590cbe))) (q (q (w 0x275425584a9098e 0x6ac0d3815d0efe 0x2dc0b784b1035a 0x155a05bc0210642) (w 0x12b40d584a90636 0x4144b940b7816e 0x22dc3b9415d902e 0x14543e441498292)) (q (w 0x5743c441638f96 0x2dc4a7416b8fa2 0x69e05b81de82df 0x6ae1a8838d0e81) (w 0x225a0d6c0b706ad 0x2dc41341df816e 0xb0e05b88ba83db 0x256a180c0b712a9))))) (q (q (q (q (w 0x2dc4c3431d816e 0xd4605b86b4869f 0x20fa1a9c0b71511 0x2dc23a4355816e) (w 0xe0605b8a8c86af 0x249a1dac0b71361 0x2dc21543ed816e 0x10ae05b8a26881f)) (q (w 0x9e2233c0b71355 0x2dc1e04279816e 0x34605b80d08783 0x14a20c8c0b70321) (w 0x2dc4cb4475816e 0x12a605b8720890f 0x1d5220dc0b70835 0x2dc23544ab816e))) (q (q (w 0x12b605b895e88d7 0x194223fc0b708fd 0x2dc18a44af816e 0xfde05b83f6862b) (w 0x6120e8c0b703a1 0x2dc1524185816e 0x81e05b8206854b 0xa2a260c0b70985)) (q (w 0x2dc10f428b816e 0x6de05b81b6843f 0xe2206ac0b701a9 0x2dc13e4389816e) (w 0x62605b818884fb 0xfba006c0b70019 0x2dc23643ef816e 0x130e05b852e88db)))) (q (q (q (w 0x3ba228c0b708a1 0x2dc42440ef816e 0x95e0678256816f 0x14060a680d71401) (w 0x3b228dc3c70ab9 0xe861d080e90a1a 0x84124c2490229 0x1214387871309aa)) (q (w 0x147a286c18114d6 0x160437c833305e6 0xcce37b86870c06 0xc6443681cd0a19) (w 0x153c2038a430666 0xc84199450d8e12 0x1b4428686fd016e 0x160421d84610ace))) (q (q (w 0x1c2401084530a9e 0x9418d8332816f 0xeec4a283690c72 0x1bfc1c880430f62) (w 0x1c1c229854f016e 0x9638480210a2a 0xe205bc37d06ad 0xcce230889b05f2)) (q (w 0x10ee3d080d71025 0xd4a286c3230df5 0xca437d451f91d6 0x18a424d80d70a53) (w 0xd1412d85390cca 0xb54346449b8686 0x14be19d87ae85ab 0x1dd229ec3210ee9)))))) (q (q (q (q (q (w 0x1e2a2abc3211526 0xcc419c45838636 0xd144924331856a 0x50c0c445c38686) (w 0x19a43d145d1893a 0x96c24d81f70f42 0x14f41a183450ba2 0xd0c1a081a0868b)) (q (w 0xd161a287428343 0x111c36d449b8a1a 0x1c7c35281330f46 0x6b413780a90166) (w 0x82c0d386830f5e 0x7940d482430412 0x1a142cd808511ca 0x1dd424e82970682))) (q (q (w 0xd1437d83290936 0x2142828188810b 0xd0c19f8408810b 0x2142e186650c52) (w 0xd5447587528153 0x107420d41338a06 0x4cc3d784590f4a 0x19a43d1843d08a6)) (q (w 0xd0c1a080a90f42 0x2142e186650c5a 0x2141918774810b 0xd5a042c3450df6) (w 0xf741c888391252 0x1dd442687a28153 0xaec03183211226 0x1e8a104c343067e)))) (q (q (q (w 0xc843ba81a11226 0x9243d2420b8df6 0x1a740ab81590f16 0x8240a3820b00e6) (w 0x18ac31285cb1196 0xca437d80d71026 0x8cc29742098f42 0x1a740ab83390aae)) (q (w 0x68431a8607004e 0x9e3ba878b0df6 0x101408e80ad08cd 0x2a449c883900a6) (w 0x9c3d1805387ba 0x824194831b0642 0x8261c88462804f 0x1e8c0d0c1a10a51))) (q (q (w 0x170c332862d0412 0x14f40428027093e 0xad42c140278e86 0x21601383810f5a) (w 0x21435e82b30b05 0xe2c2c84027804e 0x9e3a180270a0a 0xf741c8847307d9)) (q (w 0x1d0c21d8528810b 0x1ea428a87a68413 0xf8c49c420b804e 0x233421d424986b6) (w 0x2bc3d189910342 0x232c0d0426f9272 0xf8c21d87a30c4a 0x150a0d0c74307c2))))) (q (q (q (q (w 0xca437d81a104de 0xe540e085fd06b6 0x82c3a185c3093a 0x6863a1853d0cca) (w 0x6860d086290411 0xc02104c20b11a2 0x1a741e287a5156a 0x9c3d4820900e6)) (q (w 0x82c0d083650e86 0x245c103833a804f 0x68624e89a70612 0x6a4131828f037d) (w 0x6fe255883c8353 0x9c3ae83250e85 0x81e24e8616804f 0x179c104c22f0991))) (q (q (w 0x622103c207093a 0x8be24e820b859a 0x14fc274834b07d1 0x98c3d582df07f2) (w 0x8bc02a87390552 0x132436581db093a 0x12741d44055840e 0xa8c2bd854483b7)) (q (w 0x6a43414263893a 0x76c15382a30342 0x1b2c264849d04c6 0x12741058055040e) (w 0xd7c04d81ac80ab 0x6a602a8509093a 0x76e1af838b0359 0x1540d486b10e72)))) (q (q (q (w 0x1ce40ed80548353 0x7ca103c49d0136 0x29fc173831f0012 0x19fc0ea821d051a) (w 0xdec1b183e90a5a 0x15424e834b14c6 0x81c10684ef0352 0x720eac02b045e)) (q (w 0x5040a381eb0576 0x8ac135831f092e 0x6b454083ad06b2 0x18c24e836503fa) (w 0x13bc02a81d5076e 0x506015822f040e 0x7ce0d284dd0ad5 0x131c0f983150e59))) (q (q (w 0x1a3c2a141f38cfe 0x8ac0a0826b078e 0xd941db8a8103e6 0x7540d6814306d2) (w 0x81c277820d0056 0x127402a822f0352 0x15650781388057 0x4720a0c81b0275)) (q (w 0x25a20d4c44f0086 0xc5c3cc41d587c2 0x7f61c8869083e7 0x1be2103c97b0271) (w 0x5a435d869b02a2 0x83608282068417 0x124c19c890f0d71 0x8762eb86450c0e))))))) (q (q (q (q (q (q (w 0x11642eb88770b09 0x115c22a89c08457 0x252c180422f804e 0x1274011426387ba) (w 0x14241c587388047 0x26c1a8426f8312 0x65204dc49d07c2 0xb34011809b1502)) (q (w 0x234204dc49d0312 0x1fa2146c49d122a 0x99c11481c30346 0x158418385430e92) (w 0xa340ca83e104da 0x62416680230136 0x1c22011c26f093a 0x2ad40f6409b8646))) (q (q (w 0x26a114c3650387 0x1ffa04dc6c902a6 0x158c3dc426d84f2 0xc4410d426f8986) (w 0x1d142c488868437 0x1eca13cc7ff0e12 0x9e40938281074a 0x22f42df85890e5e)) (q (w 0x1ffc4bf81cf0b8a 0x20342ff84ed0dce 0x80419687090276 0x20342ff84ed04f2) (w 0x73e384832d0276 0xfc10285a30ca9 0x162c04e8017073e 0x4e450e8441024e)))) (q (q (q (w 0x203444785bf117a 0x9c23085ff0c02 0x1f6415286a8802f 0x1c2433a814f0296) (w 0x1564408409d8dce 0x1c2418d81278f32 0x1eec21288308403 0x16ac2ff87110176)) (q (w 0x1d1446a85f90be6 0x804364831b0f32 0x1b9c08b870901e2 0x4643c1825b021e) (w 0x18c4ba40bb8ed6 0x13f40f283b705ba 0x3c44638391013a 0x96c08b8709021e))) (q (q (w 0x22e43b581190f06 0x11b4354409d893e 0x19d40a7814b0fb2 0x9d2100c6e70e12) (w 0x81c2e285bf117a 0xbe43dd80d70e22 0x11ac3ff86a903aa 0x2b4078846f0de6)) (q (w 0x1b9c08c87830e12 0x114c40588b90ed6 0x27410080b51072 0x1f6204ec117021e) (w 0x289451741d592da 0x20e4229809d03aa 0x45c38480b50402 0x43c37381190f06))))) (q (q (q (q (w 0xc9405d409d86b6 0x24e404ec09d0042 0x29342a340bb87c6 0x1c240ad81f2822f) (w 0xbe42d68a788233 0x46c3ff866709f2 0x6b416185390dce 0x18841be8499090e)) (q (w 0xf1c05d87830012 0x20f404e844507b2 0x27451483911272 0x75605d878304b6) (w 0x5ce222817306ad 0x1f620f9c0d71345 0x7cc052815910da 0x1c241ef87bb078e))) (q (q (w 0x1b220f9c6a90652 0x1aa40f987bb0e6a 0xca438480d7078e 0xaea0f9c3df0f76) (w 0x11140b982011076 0xf7c3dd83c703e6 0x289437983290e12 0x1fc4894173947a)) (q (w 0xc8c0b98009000a 0x244c1e4896483e7 0xe741a74205878e 0x464100809b0fb2) (w 0x1e641918709040a 0x1eec055809d062e 0x7cc18f876b07be 0x2ae0ea880a8137)))) (q (q (q (w 0x26c0b983270ed6 0x24002891300fe 0x5cc055407f82e6 0xfd40e740ab8136) (w 0xc6424387990402 0x114c3b5840f06be 0x25940318071093e 0x244c3108a290156)) (q (w 0x5cc04d807f0722 0x2ec04e800907b2 0x32c0a98a5c80e3 0x1c449c407f8566) (w 0xf640d64071813a 0x26e1ab844d0356 0x276287889511a9 0x2ae16482c502c1))) (q (q (w 0x202a05dc8330ced 0x10bc23f41198056 0xca44054173892e 0x73e20f87ba8357) (w 0x7560a2880f1051 0x520e8c1d1092d 0x1eec30f8257097a 0x48406884ad0ffa)) (q (w 0x17b4456849702a2 0x141c0a8813d0b8e 0x1cc35481730d92 0x1c408c81d100c6) (w 0x15200ac90b0e12 0x1eec17982c1019a 0x34425687ff0ffa 0x1e640a98497090a)))))) (q (q (q (q (q (w 0xc7c52a87830632 0x242c38480150ed6 0x560b986c900e2 0x165c52a82eb1021) (w 0x1b24242855b142a 0x4860c0879902f6 0x4f63c18a5510b5 0x8409087ff0642)) (q (w 0x1c2403888fb0ed6 0x1e640bd86c91216 0xb3a090c0150302 0x6040bd812111f6) (w 0xbcc1364121802a 0x15342bb417385d6 0x20743fe81d18b2e 0x171c1758173090a))) (q (q (w 0x4f420888110ffe 0xacc521878314aa 0x1e6409088fb0ed6 0x51c0bd81810d92) (w 0x1c2403887cb002a 0x19449b40159216 0x295409f8a3100ce 0x19e06b87cb0e5e)) (q (w 0x1e6c18188310aed 0x19c08681ff025e 0x22cc2e588cb0ce2 0xf2c143862b0c4a) (w 0x1eec3fe83990906 0x24c20f8431069e 0x242c38480710f96 0x2fc00a88fb0ed6)))) (q (q (q (w 0x19e1e086a902f6 0x125a086c0d10ff9 0x1840864121895a 0x23ec3b584850ffe) (w 0x1eec1e580670d92 0x1c43e580150242 0x29545094061892e 0xacc521810d8f06)) (q (w 0x51c36481810f32 0x1dac033850700c2 0x242c384801511f6 0x16f404a401580e2) (w 0x18ac03286070b96 0x1860138035096a 0x171c45680350f95 0x1c400a858d0272))) (q (q (w 0x20c2033c90b0e12 0x15c4190810d0636 0x242c3848071052e 0x48420e87fc8243) (w 0x202a090c0670f76 0x19c3dd8121037e 0x107c02387ba80cf 0x1aa415287ff08c2)) (q (w 0x1f2c03386750296 0x1c2400a858d0dce 0x141a023c0711216 0x11c06b87bb083e) (w 0x1daa023c90b0e12 0xd2023c04711f6 0xf5c2d04067915a 0x203413d82fd0bfe))))) (q (q (q (q (w 0x2504280899f00aa 0x1cbc3b5883101ae 0x23ec3cc814b0fc6 0x1eec1e886a910da) (w 0x1f2c049841f0862 0x1c2400a858d0dce 0x48602380711216 0x10bc215802b158d)) (q (w 0x11c09081cf080e 0xc6c08c412180e2 0x1dac1908126825f 0x1b242c68119064a) (w 0x1c43848121025e 0x564858015008e 0x242e4826b0311 0x11e192831f1172))) (q (q (w 0xb6414382590a35 0x12450a82eb0f06 0x212c22c87ff0ab6 0x17142fa87cb08a6) (w 0x18ec24a85c7115a 0x1eec3ec8711101a 0x99c2af82c68233 0xa62090c00d02c2)) (q (w 0xe0402e812104a2 0x1b9c165817d017e 0x53c3cc86c90d52 0x4640ad815502b2) (w 0x1dac00a87d900e2 0x4864858709008e 0x5dc05880af022d 0x6940c1802f061a)))) (q (q (q (w 0x1ffc18681ba815f 0x18ec24a85d708a6 0x1aa40ac8711101a 0x15ba058c5370dce) (w 0x122c0568177009e 0x99c14a85630aca 0x2c4057800d02c2 0x14dc3738179017e)) (q (w 0x1f2c00a87d90242 0x1eec023876b00e2 0x1502027c90b0e12 0xc2c019833d015a) (w 0x1402781a302fa 0x14dc3738179017e 0x1c43e580150fb2 0x1c243dd80470ed6))) (q (q (w 0x9fc11740339216 0x18ec2bb84950bae 0x171c4068371103a 0x13e38889a509ae) (w 0xc420083b50ad5 0x2cc05a80910a8e 0x93402d81350256 0x3402781590d52)) (q (w 0xaac16482c50156 0x1ff43f181790066 0x48429b86e7017e 0x1c43e580150fb2) (w 0x1c243dd80470ed6 0x56c02740319216 0x1dac3f187991062 0xae402740338ffa)))))))) (q (q (q (q (q (q (q (w 0xcc01886c902aa 0x1f8c3dd81210ffa 0x242c38480710f96 0x11c3b580150fb2) (w 0x9fc1b9822e8063 0x15dc2bc84950bae 0x171c406881d0c76 0x1e0a02dc139133e)) (q (w 0x964347828505b2 0x15341b98547045e 0x17d440e85770af2 0x2400285c50b8e) (w 0x1ff401883e10fc6 0x1f2c00a87d908b2 0x10cc09d400580e2 0x32c36481ed000a))) (q (q (w 0x543ec87fd00b6 0x1c243f180710f96 0xc4023876b1216 0x18741cc8386800b) (w 0xfc364800103da 0x4ec22080cb01a6 0x18ec2e5888f0272 0x1cbc04984950c8a)) (q (w 0x1f6448587090f96 0x60138071002a 0x5e408f83af03d9 0xc342cc86c9062e) (w 0x143ff88310572 0x4229884b08b2 0x242c03887cb0012 0xc43b580150fb2)))) (q (q (q (w 0x202a000c0470ffa 0x29c21589911032 0x564354805d12d2 0xc41f080db03da) (w 0x53c37381550d92 0x543ec890b0e12 0x2ba002c001028e 0x14185800d0156)) (q (w 0x1e6436486a90dce 0x56c0aa8159029e 0x1f6448587090002 0x20443cc4001802a) (w 0x1ffc02482eb061a 0x18ec24a85d708a6 0x4e40c9880d0dce 0x1b22002c1550196))) (q (q (w 0xc40008005084a 0x1c43e580470ed6 0x543ec890b0e12 0x1601385a28003) (w 0x178a004c0270691 0x9c2ce400d804e 0xfe01380748063 0x1342023c0270bd1)) (q (w 0x9c045405d804e 0x22e01380fc80eb 0x41a048c027013d 0x9c1f84093804e) (w 0x2560138094813f 0x4ea013c0270741 0x48c24a40a7901a 0x20342dc863b01d2))))) (q (q (q (q (w 0x32c40882730b8e 0x1922055c15b0566 0xb4c10c407780ee 0x2be09b80f4815b) (w 0x167a030c15100c1 0x1904388404b8096 0x51c21640b181ae 0x13e41d683ee8167)) (q (w 0xe4c2cf844f009a 0x28a43bb404b8096 0x10c02581990096 0x974018800c8087) (w 0x1012006c29d1206 0x1052026c50505d2 0xfdc36740b5856a 0x1f641e086c881b7))) (q (q (w 0x1d14052815b02a6 0xcda052c7990e12 0x32c086405180a2 0x234410c40f58566) (w 0x1e0c12d84d701fb 0xf42ed410794aa 0x7941128380822f 0x1c442128218823f)) (q (w 0xb74090c5f90b56 0x96c17987ff023e 0x3d43648a550f06 0x47e19682971062) (w 0x1e0c08f8121125d 0x20c407a86c914aa 0xcd408fc32d052e 0x1e0c49785f30bfe)))) (q (q (q (w 0x19403a412194aa 0x4422b809e80cb 0x3b4074849506ea 0xec2f785bb1106) (w 0x5540ba829d133e 0x40c013403b8196 0x4e443184950022 0x16ec2d5888301da)) (q (w 0x2242008c0cb02aa 0x98408184570a62 0x16d42f080310012 0x25c1f980bd0b62) (w 0x3b407483770026 0x242004c27f02aa 0x6422b8373001a 0x4e443184950206))) (q (q (w 0x16dc2de880d0c8a 0x15e414f827f0012 0x4433c85ef0bf6 0x260aa80cb0076) (w 0x21ec006c3910085 0x4e48582928023 0x1862013c49104a6 0x126424e864b0796)) (q (w 0x1ac03788e68063 0x1a2013c0271216 0x56c37b403b80da 0x56c3cf40698ee6) (w 0xc8409640978e1e 0xfec1aa80d901ca 0xa4a04fc0c302ee 0x51c45a84910ea2)))))) (q (q (q (q (q (w 0x27c01d40bd848e 0x6940f080bd00da 0x42445a802f05c6 0x51c2488293048e) (w 0xee45a841911c6 0xb8c01d84d90359 0xa4c45a8109005e 0xbe2488147048e)) (q (w 0xe5a01dc4590c4d 0x16642b3406d83de 0x32c4cf409f88a6 0x30e12d82b9017b) (w 0x39649788650289 0x3a63c781050ee5 0x426120823f0525 0x1b0a091c3df0251))) (q (q (w 0xd740d6412786ce 0x4ae1f084028253 0x4be21f8a231211 0x1dea09ac5c10fad) (w 0x43c225406980d2 0x25c3ef413f87be 0x271c2368732812f 0x53e42281ac8297)) (q (w 0x8c401041518832 0x82c20f829282ab 0x18bc010415984a6 0x108c20c81ad02c3) (w 0x271a0b9c90b02b2 0x5640b983ab02de 0xa0a0acc90b04a6 0x914010416f869a)))) (q (q (q (w 0x5d6125802082e7 0x1fea0bbc42b1079 0x104a0bcc1dd02ae 0xd6452c417b8de2) (w 0x64150417d8772 0x35c406889f1052 0x3b650580ec8303 0x7da0c1c1b90041)) (q (w 0x1f3a0c9c0b10972 0xff42eb41a3806a 0x16c40e84a28373 0x6ee40b81050b8e) (w 0x1de2019c03309a9 0xd1a0e7c3b10e26 0xf2c2a7803f1386 0x18ec47888b308b2))) (q (q (w 0x2d420541e18bae 0x2d640e85ed115a 0xee3bc803b0f11 0x7be1e584591369) (w 0xacc4b881030129 0x1df430385cb0b7a 0x18ac3ac87730e32 0xd606680350dba)) (q (w 0x16ec2d585ff0129 0x267c2f7889f0202 0x1de4159825b137e 0x1c9c3e2878f0ec2) (w 0x1dea01ac0cd006a 0xf2c3bc403b8076 0x25629a853304b6 0x102066c8230f85))))) (q (q (q (q (w 0x7ce4df8041865e 0x1442ff8181008d 0xbcc12d8615152e 0x7842298a50808f) (w 0x7863b08715007e 0x68e45680b50345 0x1dba100c8ad0996 0xcc43e841e183c2)) (q (w 0x1f3c3c7860310a6 0x2b406b86dd0402 0x16b40f98a96815b 0x1cc20f9c6070be2) (w 0x35c51f420191ae 0x1fec2908708845f 0x1712118c6f90e1a 0x35c36e423f8a96))) (q (q (w 0x1dc442687888483 0x153c33142458fa2 0x2bc3a6847c849b 0x1f3c15a850084a3) (w 0x213212ec7610dbe 0xad4027426192da 0xdc400f80a084d7 0x227c2068287053e)) (q (w 0x17fc1e984650202 0xbcc429815f00aa 0xc3c47e401f856a 0xf140ee40a18ac6) (w 0x9ce53e849484db 0x1dbc40282f3125d 0xfdc36042758f3a 0x1e3c09b80e702a6)))) (q (q (q (w 0x9ee17980e484f3 0x1fbc36780cb00b5 0x35c011821880b7 0x4dc13c86a284ff) (w 0xa063f3835484f3 0x4ce0998a6502ed 0x29ba0bbc4d30ccd 0x14ec1d942858266)) (q (w 0x29242e38383115a 0x28da146c3cb10b2 0x21ac19d820f097e 0xa1434f83250d7e) (w 0x35c0d18602850b 0x1dcc3c387590662 0x2a6c36a41a38432 0xfc2e783a308a6))) (q (q (w 0x63c12d876303c2 0x174c30981af03ee 0xf2c28c84b107ca 0x8640d182810042) (w 0xc120c7c2850266 0xf2c082828d00c6 0x7b41cc87b28347 0x1a2417d87cd057e)) (q (w 0x8ac22c88c50406 0x1c6428c81bf0ef6 0x116401f41e18f0e 0x86438c877b0407) (w 0x1f344f387128457 0x251c36b822b07ee 0x4dc0f082190796 0x1e243c3854f0962))))))) (q (q (q (q (q (w 0x8620f0c18f0ee6 0x18c07e41a38346 0x16ac42c884d01fb 0x4143b782750bf2) (w 0xa160e186ce8457 0xa1413d81c30d75 0x68c1b2801d0186 0x23ec0f081050456)) (q (w 0x1dea0c7c5d1031e 0x262c35c41c38bae 0x18240e985a083c3 0x207417f83390d1a) (w 0x3fc2a986070be2 0x1a24322863f02be 0x1dec0e18459009e 0x1e1c38c877d0432))) (q (q (w 0x2bc0a48054809f 0x12bc1c489ae83a7 0x6b41ed83f904de 0x50c415820906be) (w 0x12740e08395032e 0x1f7c13587708413 0xde2135c8050fde 0x36c0e9426f81ae)) (q (w 0x203415a80d71316 0x36e40282450ee2 0x6b404480d901dd 0x2ad41dc88d70d82) (w 0x1bc39482ab0582 0x24cc4fb84bf049e 0x21ac19d820f00d6 0x1afc28187cf0f1e)))) (q (q (q (w 0x2260d0818f064a 0x133454b881f0ae5 0x153c29585270466 0x2a5c477857281b3) (w 0x1a2c3438607103a 0xbcc06c84ff0b0e 0x1de43e780d98a9e 0x1e3c04485d10fa2)) (q (w 0x4cc0564089831e 0x63c04487610ef2 0x2b412f87d0815b 0x2243b082b50ef2) (w 0x17440c7878f0f9e 0x2094288872a8113 0x51c34f85e502ca 0x2094288873c815b))) (q (q (w 0x51c34f85e502ca 0x59446b872a81df 0x51c121869f0bca 0x2240ad81370172) (w 0x334179824c8267 0x4dc03487f5012e 0x63e0ad815903c6 0x125c35c845301b9)) (q (w 0x54c099818f030a 0x9e40ac81e3028e 0x23ec00e81370172 0xd6442840dd8112) (w 0xe0c1db83b300c6 0x3740748a4f1462 0x7406b82790796 0x2240ac81e311f6))))) (q (q (q (w 0xfe4133812c81bb 0xd6c05f81db0e3e 0x1ac0cb85e70132 0x1ae037849d0412) (w 0x2b40ac81470756 0xac47d815b077e 0x22409b80b901ba 0x1bc077806a80df)) (q (w 0x3741df802b0756 0x51c0ac80b911f6 0x1732035c1370112 0x1aa40a085d30472) (w 0xbbc176807300c6 0x20c40728021020e 0x1cbc3f18a550ffa 0x1ac258876b0f06))) (q (q (w 0x2004290406f91f6 0x19440b40898f0e 0x44c33385cb10b2 0x502032c25b0b4a) (w 0x19415884d701fa 0x8f402882ef05da 0x19612d81050962 0x23443b782410431)) (q (w 0x160403286ad00e6 0x1fac39b876f0456 0x23ec03780890042 0x14841368814815b) (w 0x8641e58304817f 0x2fc039810511a2 0x1bc0108089015a 0xad91f6))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1080944732324888602),(1,68009161614701708844474398),(2,1823976541990764550),(3,981883686357368922),(4,164713282907300581937537245383196120678425),(5,1139532211961094177),(6,14765744262),(7,74960116241692341310070841),(8,1802459),(9,123158188392481),(10,131956496031856),(11,436943330585774325228765961568513371095055),(14,1490998),(15,1393961288191071237026515345867653634431639574),(16,174),(17,15503908978),(18,8519206292509740666384859980562462),(19,1040437076837539873),(20,1008911880117485601),(21,127008694288498),(22,6494042131851751071879),(23,72844864969728566370246689),(24,571996908047808090278646439958),(25,337599988720117805064051561485206869958682),(26,4422040718792915483330936995831833),(27,14362787926),(28,8457992613195251348008216243159057),(29,5111721883151140672952361902407702),(31,284757040223120367769742491680),(32,777461104978174314382530895921),(33,120960977551494),(35,37361029557394780168056576227783341733437218488351),(36,1139547609687883890),(37,1794187),(38,16174915770),(39,22655773353403843832757769217119204794948512907295),(40,284745856294081232413839851546),(41,8892317050056381546610),(42,19647258430245742634549270),(43,124259512303790),(44,120410953080967),(45,2810100807299434834927172881997329784052637722),(46,299613227610234533879222730786),(47,1035907086716248113),(48,156546505979493699787812038967310193704977),(50,1416165072811983492244894637406364748771394679881190334481),(51,1896078671149195286),(52,8265006138415519318049),(53,74962293187201910412099615),(54,129757070352523),(55,41210753645750728026360023694256111647),(56,131956093378672),(58,14351814606019314769930),(59,8855225365589321105520),(60,986393881107906624),(62,8486470653388992168000),(63,37783174906860529969782809),(64,84626873552489231146950671),(66,139102919516274),(68,614076294787898631229255663648),(69,14351832620417824284678),(70,2535600816705977789725482202652727),(72,34456525915544701768908806),(73,14942272559708702466054),(74,916141522391061676920597569591),(75,9298167925029865488417),(76,1017924578943811722),(77,66196584731170742476103795),(78,29318849468124207614500886),(79,71334888480496226650529822),(80,1139543209023873138),(82,1080969474289303585),(83,1860004240370647054),(84,120410952933490),(85,29318849450099363610312729),(86,337598493987748796311902357026829595050015),(87,981886983817388059),(88,26297162157928485549760538),(89,123709756252193),(90,127243907144467348615258134),(91,127008425861277),(92,864777999537676319),(93,284745856257174233466464870422),(94,16926990841650492131721241),(96,76472675473257231524511897),(97,299616248301339463385859964953),(99,136904701288562),(100,1139544860908757149),(102,8265123232001669980187),(104,136904298963101),(106,136905372786913),(108,72842392862798616356937760),(109,23021416408435929430184434874881330957538476425247),(111,1187983),(112,916113412467674390415538610231),(113,9298276029017134923869),(114,299616248522722925113529073690),(115,8043645194137707954209),(116,8043645209524696244251),(117,139104395583659),(118,13023653535211940134920),(122,39881261899389527615105451885873848345),(125,596724881225056973188738842653),(132,8264938578374802260001),(134,39881261899389527615064919489227513878),(136,542278794823679445675146977338),(137,503638508511097501600358499547805483597858),(138,132506252083360),(139,3689583026114675408911),(140,338961118836927814842548535442753462722586),(141,1067473522573025395),(143,39881261899389527615105452986928988191),(144,39881261899389527615105454636196429855),(145,120410952933523),(146,139103657795805),(147,118207701319704),(148,118211728736455),(149,1098996516981465202),(151,309521584070553929409513275418),(152,990912328907702387),(154,8486511185786645037089),(158,4868318102953192130084776423186457),(159,8117553798961654112403),(160,19647110820264355939172366),(161,16175087821),(162,11806461178467179749408),(164,1135012671697158205),(165,8302021227051413110817),(167,14228717710),(168,118210923012238),(170,96768433111182),(172,1761313),(174,27506087995559712257204246),(175,36573585126059736060846112),(176,1679505),(177,131956832157786),(178,9335137991967364071457),(179,711654509541597217),(180,711652313672458273),(181,5111707018196975146580953457221654),(183,1117025214578606293),(185,58035080966592741019230241),(186,16174686353),(187,1670871199909281824),(188,614076294640216609290952581153),(189,118210788769934),(190,42921109739301895831740438),(192,124824800856404757194203143),(193,136904701427881),(194,15100747921),(195,1540278906819895321),(196,15503818866),(200,136904298463389),(201,156547004439992124269309886307612053725210),(202,94018043199622),(204,124804368777350),(206,14905419600110310195234),(207,95117554827398),(209,64684394056142069686337567),(211,132506319429812),(212,66499000662538279307149450),(213,16108011679),(214,14228750536),(215,23757373539),(219,1121528812595151024),(220,37782510941170765541081120),(221,20106885871129541728826450433118822422),(222,1139547610426032242),(223,15503990999),(224,127008761045127),(225,106393737105170645528297504),(226,1666451723256750181),(227,1139527816330846322),(230,963870386419859479),(231,26127151957942036232364127042569452776330891624470),(232,13873091075094204063800),(233,41875103907943641952497364479131246614),(234,299607786041985620508739362830),(236,4612122900030191558685),(238,9150449851753615007760),(239,139103321718937),(240,1020135437014658537012783956000),(241,14362001441),(243,20771459291823392190458139155609419802),(245,127004197142558),(246,14430077081),(247,2535585955985303265378411156332566),(248,1121523315976298665),(249,8782592878151301594139630334378006),(251,34760233285631685872205855),(252,157789448757270),(253,34760233285634434651275295),(254,120410952908914),(255,139103321718941),(256,76473450412155310601125918),(257,309519770202231679547775139872),(258,8080624211638605840415),(259,18136064199188913963876374),(261,864778000075456545),(262,27505276271257128777539606),(264,1080980472493310064),(265,136905372786861),(266,16980517033),(267,1032479775902164654429017956383),(268,14362820694),(269,76473265746556739791331473),(270,3772978842397303845547784043626528),(271,139103321661555),(272,129755929518255),(273,37783396492990289057120288),(274,16980222122),(275,7505115550092362133623752429551632),(276,15503909017),(277,2810231493508197148291308287473562170763247647),(278,8043645194136902647841),(279,93695994163116321102151711),(280,74962256118053584033284126),(282,1008911879848075288),(287,3200501320853966764643850474150350518963355670),(288,34759975013187610776698911),(289,16980517037),(292,127008291053682),(296,37222805907832086584262199461485469718),(297,193),(298,544997681681326112),(299,11437526309087280939033),(302,5030577378574623272927198748041247),(303,37783396492972694656450592),(304,240188176272914176823452237855),(305,123709756727410),(306,15237528551280588808230),(308,37782916774043986778521632),(309,2810231492344919674358352701620617376860200986),(311,2535526531840143661294372874616863),(312,132506990272657),(313,4612172460519632371744),(314,6369300612286909530330409959120922),(317,309521584070432314625576140826),(318,136905372647629),(319,8523233494260357783575),(320,1139547061341659251),(321,1117025214578606280),(323,1540278906819895327),(324,132506654941360),(325,9335174025161289031864),(328,1499200),(329,1008911880251637793),(333,93702598165047054264844328),(338,139103321661585),(340,124258371403944),(343,123617129618052973334986786),(349,26297162157928485549760526),(353,139103053766856),(358,15168282794),(360,3449203),(362,767549120744280908782603853851),(368,127008291610829),(370,80274080784414),(384,15101255884),(386,639561180704817178),(394,616562451916671906465533198450),(398,16711950540),(408,96723400707105666021908512),(409,69290431236818541072504379355049467921),(413,16980517040),(423,15101165721),(425,16711868620),(426,16980517068),(427,121510733349021),(432,792356585627693820369307140151),(438,69521130730605173451858054),(439,27808651550416138681237526),(444,309512515282083774287235506198),(448,16711778457),(450,181425459003467),(455,123709756645530),(467,127008425828557),(469,1008911880251703329),(474,139103053611165),(478,66196141802114400741752854),(479,105563720744993),(480,123705595469969),(481,711654507393851420),(489,103670001262959565684015136),(490,1139528917520367730),(493,117112149532786),(497,120410684416114),(498,1139543212379463849),(499,34759975013187610843996182),(501,103371201177208933120139334),(502,1139531116342493384),(503,1794252),(507,15100780697),(511,139102986543292),(525,136355616923863),(531,10551947455322220896270),(532,309520072249192106574746091552),(537,1679375),(538,127007150432391),(539,9150598488137263218840),(540,1932094823784398922),(548,1974417),(552,626446022704158281875865084041),(564,27381252195),(565,123709890977992),(570,98967590625448),(572,15436792013),(574,27808651527870649867649046),(579,986399382491603098),(582,1080987066475610142),(583,37783211994006760236449824),(585,37782510941170765541015584),(590,15504007282),(591,15436898419),(592,1540340479806595097),(596,9335169526511208923336),(608,136904298438801),(618,131951999467550),(619,26296202859679909463449626),(623,517286689366230118061172669833153459150879),(624,112713499254954),(625,1121528813869981841),(626,284753715308100463677694885914),(627,1116998272919207993),(632,1441214007528095776),(635,124258572689581),(637,26296202859679909463449614),(640,26296534919090934823247901),(643,1013393482733314071),(649,1135039063399170220),(651,26307592294),(655,136905372786903),(656,544997681681334304),(669,1540340481685938263),(676,127007150391410),(680,1121520566325100658),(682,13724918087124272185396),(685,139104933027954),(686,1139547609016713330),(691,9298167939323516395550),(694,1080987068354658362),(702,1085491216999776401),(711,8043744286519219970071),(722,14315123789751604543522),(723,15089887040847405711394),(724,1450127),(725,3514655),(726,3547451),(727,37782916774058281973399612),(729,139104395583661),(732,3449113),(741,3547423),(746,309521584070553912365539541018),(747,1585335794821455904),(749,3689583026114675408906),(751,33853944681719847845167138),(758,3449143),(760,3547447),(761,3383611),(762,3416379),(771,3547457),(773,136351186878518),(774,94905288935630121780789279),(775,3219811),(776,11806479223652350337056),(779,15503999111),(781,11806208973588706598929),(788,3514711),(790,3514715),(791,13758750865),(793,1049465171377447046),(795,15168397482),(801,1080990364205138054),(803,37781108803955435071840278),(805,111829881506892948957519927),(806,544759813427198308464242081834),(809,111829918476942290041921591),(811,309521584070553915114050027549),(812,708177872841491411418101317646),(813,37782326473739374294351901),(814,837768498281513018),(816,3416435),(817,287236849089221411937397956634),(820,15503941847),(821,11409399883),(823,284753715308032908034016804895),(827,11806208973589243494429),(830,1654955),(838,11437373169657520209951),(842,11437499272096421175334),(849,8265123235304366096417),(851,8043645190834743615543),(853,2535585955985303143781221217329166),(856,1139540463198052466),(859,9335169523761758765171),(863,76473708761177622731669619),(880,37783211921946417352228890),(884,139104597319885),(889,14698274961),(890,131951999377438),(901,131956831666206),(904,10551929453568162258970),(909,837749804301860922),(913,9298140900131283918875),(917,1008905284121591904),(920,810742502202261534),(926,864790096045736000),(927,1080987068757311552),(931,1013430327044579443),(933,139103388950701),(935,1117024664487215319),(937,1139547061006073971),(939,8892141388779454971934),(943,8265123232005697019962),(948,131956831862838),(950,36574249186331140179812377),(962,1540340479806816278),(966,7084369466306188484638),(985,33853944681719847509622818),(986,1121523312553697394),(990,309519467786282299260091490318),(991,131956831895610),(992,8043600154838469697559),(998,9150422813657874776121),(1005,990912328974811250),(1010,1558366973212639306),(1019,136355549855864),(1021,9150449851754554531870),(1024,9150449853955188408377),(1025,777502511240898437642916806682),(1027,4021727996733640753158),(1028,126453434687504),(1029,16108011694),(1030,3383583),(1032,2398346975798534291481),(1034,9150593972441799458873),(1035,10551947470165694996502),(1036,13557424273),(1038,3449209),(1040,72846488039983529633185824),(1044,10551929453568162258958),(1046,8486484160886587252763),(1047,2892063),(1048,9150666030035837517881),(1050,10552181674940316254239),(1051,1139531116610953331),(1053,1654855),(1054,15503909066),(1056,8782716688776668839248514517295126),(1057,29319845736432572427624479),(1058,1679502),(1059,1117015862554853489),(1062,86441553801713007995387935),(1063,8855301932278463569979),(1065,96718677800160054364004384),(1066,1135039062660710570),(1067,71635385522569407101362208),(1068,10551947470165694996494),(1070,131956832206944),(1071,940931148534666677368243314720),(1072,11437526296992653131814),(1075,309514328670813196232205615135),(1076,41209962552544998384327881357835845664),(1077,16980517096),(1080,5030592236878516465518603496013856),(1081,139104396001482),(1082,19647258394216945615552526),(1085,1794183),(1086,14697603155),(1087,8892141388778314014750),(1089,3514721),(1090,36574286156377732552253472),(1092,4543735157975533664551676160458777),(1095,3383643),(1097,2842939),(1098,2580767),(1101,981871590654828571),(1102,9335065931070697578586),(1103,3383607),(1104,176479737380920),(1105,2629943),(1106,1135039057291722886),(1107,131956831944768),(1108,16926990787607296603275286),(1112,3210048738393644548118),(1113,3383639),(1116,16108011703),(1118,3416445),(1121,18136064257745605194104854),(1122,4612208489316584226848),(1123,1135039062661095571),(1125,3416411),(1128,15503909006),(1129,14430052494),(1132,8486484121853924925523),(1133,1020138760306157779444352688160),(1134,8486340029205837258813),(1140,42920261207088902091038742),(1142,16174915754),(1144,3383667),(1146,37783211921949166198521888),(1147,3039543),(1149,183),(1151,138553901154417),(1154,9298275992726473170974),(1155,132506990493897),(1157,159),(1161,1794190),(1163,139104396001450),(1164,1666466560019808306),(1166,777474102996887604790609461278),(1172,14430060745),(1173,4442323119933164259420824033566753),(1174,139104060407989),(1176,15503794318),(1178,231455318769768),(1180,14698561690),(1181,190773388542056),(1183,1654919),(1192,13557424287),(1195,15101296673),(1200,124806650757288),(1203,13288988817),(1206,157786428899360),(1207,3579082699059637731350),(1214,9150566931049000927325),(1218,27808651491856696322809878),(1220,113650834045416351547719712),(1223,12765561280206010277919),(1225,12765709902292852490266),(1226,1562812850090295378),(1228,139103389311181),(1229,16980394189),(1230,1932112966128984096),(1231,16926990841650492131721238),(1234,3210048751038095417370),(1236,9150404784419448447030),(1238,1544798451580813362),(1241,136904701657289),(1242,27808651527885493341773846),(1243,126454441320478),(1244,11437526317883373985814),(1245,126458535788744),(1246,12765561280205473407007),(1247,11437499272096421175318),(1256,4464580475937112916000),(1260,15503802569),(1262,105564860842038),(1263,138554573111420),(1266,284752505349182113926925770778),(1267,7896044219949998620695),(1269,309512515282083774287235506190),(1272,123709823361169),(1274,1008911880251736097),(1275,8892393559564879331360),(1276,1085494517279613073),(1277,11806208974138932191257),(1279,11585897383967863488556),(1283,120960977551387),(1286,940939013525403965817992208413),(1291,1135039062661112010),(1293,10552235715936553009183),(1298,1794063),(1300,14765744275),(1302,1558357077675171922),(1303,10551803340134145040398),(1304,12765664862997775466522),(1313,187),(1317,2312442301262406305528384630046738),(1319,12802558351145194414111),(1322,8855419042361449373723),(1326,309519768837001462063827255318),(1327,1819510327235371014),(1330,16980517065),(1339,9335137935332045422624),(1341,139104932995303),(1344,1851531),(1352,139102986518701),(1353,11806479192865622130720),(1355,11806479192865622065184),(1357,139102986281117),(1364,616566985867709920896671506464),(1368,120410079993883),(1370,1679558),(1371,15503909069)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f3c3e582550ec1 0x23ec03580ad017f 0x1cdc3f58064815b 0x267a06ec76f0f0e) (w 0xa9427380ef8a0e 0x96c2c080dd0d5a 0x1e1c3b7822b020a 0x8641e5828681bb)) (q (w 0xce42ff88b3037e 0x114c4f840fd847a 0x35c058836f015e 0xe0c1ac82190796) (w 0x1cc40c83b911a2 0x200401080fd0d32 0x23ec056806f0eb2 0x3f615a801c8163))) (q (q (w 0x96c07740dd81ba 0x72077c01d083e 0x374077821913ca 0x23ec03780b1020a) (w 0x163c4df406f815a 0xce42ff81bf113e 0x2c63b087cb047a 0x5fc3e8889d0d81)) (q (w 0xd6412e8a5d0eda 0x23441dc82190b1e 0x8405886a100e6 0x1de43e78761056a) (w 0x1ac47d80ad00de 0x8b41e086c080df 0x1e141dd40ad81ce 0x841c1862900e6)))) (q (q (q (w 0x293c4df84430bde 0x23ec00e881501ae 0x1a8c14980cd0796 0x56c0f1813700d2) (w 0x1ae2058c06f02b2 0x89a06ec6990782 0x5e40ef89bf11ee 0x5640f181470416)) (q (w 0xc12073c01d04b6 0x41401080e700e6 0x7406b83c301ba 0x78c09b83cb11f6) (w 0x5640a9814d02ae 0x2c405680b100de 0x1be09b806f02a6 0x1aec12082290431))) (q (q (w 0x1e3c148875b0186 0xa42056c77301d2 0x206414940b180de 0x1a34157864e81bb) (w 0xbdc0fb85f1035e 0x153c07086630cce 0x206410581df0f3e 0x28c4010838301ba)) (q (w 0x2c400e825b149e 0x51c0ac81e30796 0x3a43b9879d015a 0x1bc38e87930f1e) (w 0x1e0a037c4b1026e 0x22647d806b0112 0x1dac418827f0375 0x23ec03587fd0fb2))))) (q (q (q (q (w 0x226044806f0056 0x211c056c62f0311 0x1bc04480210056 0xf1403981dc8163) (w 0x3f206ec81703f2 0x2c429080b111f6 0x1ec03b40898112 0x23ec04480be80ef)) (q (w 0x2c6148808980d6 0x86401080dd0375 0x127413f87910e9e 0x1dcc3c7806f0056) (w 0x1d6c03587990f3a 0x82035c0890162 0x4dc0158293015a 0x42015c06b00de))) (q (q (w 0x35c04e86eb06ae 0x1f74334825b0432 0x276447d87870ede 0x286a035c02b0722) (w 0x35c05a83bd0b8e 0xe443ac86690432 0x226161801080df 0x96c15a80f109ad)) (q (w 0xbcc0a48771090e 0x88c0af8770815b 0x114c00840ad815a 0x22410c80ad0163) (w 0x276447d806f0cd2 0x1ae035802b0722 0x8643ef80d714b9 0x1d8c40a86690112)))) (q (q (q (w 0xe444ec806b0ef6 0x652035c8fb0056 0x152402b81c10492 0xe44025806b093a) (w 0x140c35b406b8056 0x2b6035829080df 0xef4078883b1349 0x1d6c334821901ae)) (q (w 0xe440358791015a 0x2764235406b8056 0xac03583910022 0x27641ab813080d7) (w 0x27d40ac802b0722 0x10a056c13700d6 0x15c4ec843506ae 0x27d4056849d0722))) (q (q (w 0x2b6035802b026e 0xac05680b30295 0x244a015c06b026e 0x297c117406b80f2) (w 0x40444f8181000a 0x96c19b80510bfe 0x13ec031817c80f3 0x97c3b8825b01ae)) (q (w 0x1be0b7806e815b 0x1de4057875f0881 0x1afc07589168167 0x1ba05ac02b093e) (w 0x17e431689bd08a6 0x245c0f2810505ba 0x127c43985030706 0x6cc08b406f84b6)))))) (q (q (q (q (q (w 0x227c2f9886105ba 0x2d401587be817f 0x266c0f686c881bb 0x58c08280c3093e) (w 0xad412082190a42 0x58c40583250ed2 0x2d401580dd0fee 0x386512813a81bb)) (q (w 0x148403880771225 0x202c47d8769056a 0xac06e87f701cf 0x1c4410c40b5816a) (w 0x22e04585a481bb 0x223c45e84df0c19 0xbcc2ff86010be6 0x3be4ce85f881d7))) (q (q (w 0x1f3c082832504ea 0x162a07ec787100a 0x17cc45e82db1562 0x372080c5ff0c02) (w 0x10c227805901e2 0x16ac340858b08a6 0x1dbc02085f90be6 0x4045498a97064a)) (q (w 0x13cc27e84ff03ca 0xbcc01080fd0722 0x127c3f58787100a 0xc9443440418056) (w 0x376010854f08b2 0x12c09180590e35 0xf4c43e840a81fb 0x1d6410c80d710e2)))) (q (q (q (w 0x195c36b41079002 0x41c02c80fd0222 0x1de41c888fb0eb2 0x1e242a7802101ba) (w 0x6b206ec0b50082 0x3f60a189290832 0x218440181cb022d 0x172c2f885ad10b2)) (q (w 0x39417782ed04b6 0x26f41c180fc820f 0x17fa07ec1070c6a 0xad40a08339017e) (w 0x115402e8578817f 0x41c07e867b08ae 0xbb417786cf017e 0x96c15a80e50186))) (q (q (w 0x8419281a30ee2 0x1fe439187ef0e76 0x104015849f0fa2 0x176a02ec0dd016a) (w 0xf40fa8611057e 0x1b8407588f50eca 0x1164355842904f6 0x2fe179854f020a)) (q (w 0x22142ff84b704c9 0x1f243b082b510a6 0x23ec05f82f30a9e 0x2d4020802b00ba) (w 0x3c4072405d81ba 0xf7c09189390292 0x2b410c8059032a 0x9ca056c04b056a))))) (q (q (q (q (w 0xb6c078844f08a6 0xbcc2c3868b0b5a 0x79405687711352 0x13cc27e84ff11f6) (w 0x37402e80570722 0x2d4015849f0082 0x15e19287628083 0x1f7c3ee80cd04f6)) (q (w 0x104010877b016a 0x2a4c192881480bb 0x13f427f81e50202 0x8402e839109e6) (w 0x1043bd87df05e6 0x10605a802b093e 0x153c17988c502c5 0x190a02ec02b0fee))) (q (q (w 0x174463887b0096 0xac24f87bf13be 0x15a02ec041016a 0x133c1798021110a) (w 0x1f5c3ec87df0a9e 0x10402e877b0fba 0xa04020c0b50056 0xac3fb880500af)) (q (w 0x1b941fb86c680bb 0x2d628389be815b 0x2d405fc3250ee1 0x236c1fb8789113e) (w 0x14641fb86cf0582 0x3cc07280be816b 0x8405a81490dda 0x10402e80570f12)))) (q (q (q (w 0x1b2407a876a80af 0x1efc42783f7064a 0x127c4cd83ef1016 0x2fe45c8768816b) (w 0x30e3df81050186 0x2d428a821f0d8d 0x2d407280be816b 0xfbc0b181050186)) (q (w 0x277c3df849f1336 0x174020802b00ae 0x36238800c80af 0x84366807f0c15) (w 0x18c48987ce80bb 0x17cc4068a2f141a 0x180445e85ff111e 0x1e1c02e8056816b))) (q (q (w 0x14ac282834e80bb 0x1ab405a861b0466 0x1741fb81850dd6 0x17602080570f0e) (w 0x73a05ac41b0431 0x106c008821913ce 0x172c45e858508a6 0x13342ba867b0ce6)) (q (w 0x228419c82330a5a 0x16043e6882109fe 0xc9440040bf8a9e 0x208427f848e8187) (w 0x2fc1fb81490186 0x1042c081370042 0x36402b805d0a9e 0x862020c05d00ae))))))) (q (q (q (q (q (q (w 0x1cbc3d9405d883e 0xad41928768817f 0x1efc12f880b0fee 0xac02b80410fee) (w 0x1e3c03789dc8083 0x127c43986bf0722 0x1043cf87730056 0x15e0158041114e)) (q (w 0x1d6c1ac82bb0431 0x121c47d83b31252 0xe4436c83c700c6 0x3a407989391226) (w 0x1be020877301e2 0x1614069803d100d 0x4e409d82dd1326 0x172c2d6862d0d02))) (q (q (w 0x1164333866511e2 0x11415b85da807b 0x223c34a82dd1326 0x191431d85f10b5a) (w 0x96c2ea82f705ea 0x14d425d849508b2 0x96c09783cf007a 0x1c7422c83250eb6)) (q (w 0x842a787730f26 0x1a042c2403d8f2e 0x193416e84530be6 0x13fc47d875b04b6) (w 0xe4427e84f303ca 0x127c037803d0f1e 0x1e7402b854f0ee6 0x1b6201ec02b0082)))) (q (q (q (w 0x3a4079887b001a 0xf2c05a40458ee6 0x153c330853300df 0x265422140c38f3a) (w 0x18c1db838300de 0x153c06185c50276 0x1e44022879d00ae 0x10401588a7007a)) (q (w 0x153c49a85c68187 0x1bc49d844281b3 0x4ec03183b70706 0x153c06184b301b2) (w 0x1143cb879d00ae 0xac453803d0f22 0x794370406f8082 0x3427e84530292))) (q (q (w 0x1e3c43d83910022 0xf43c8804500de 0x1e7402b85810a9e 0xac24f80410ee6) (w 0x1060d98860807b 0x1064026812902f5 0x32c03182190d72 0x4e409d8711018a)) (q (w 0x1d6419885ff101a 0x16642848300808b 0x2ac004405785d6 0x1e1c38c877d0d72) (w 0x1be46981ac8013 0x53a055ca650505 0xd52061c17b06ba 0x106403740d9809a))))) (q (q (q (q (w 0x2ae28180aa81bb 0x82075c38d07d9 0x2c424a40f384e2 0x23b418087dc8163) (w 0x81c2e281e5042e 0x3d608282f3102e 0xa7207ec3f703c1 0x1692080c9b91496)) (q (w 0x34c03a80910082 0x10608180ff0202 0x1d625384a50b0d 0x28419d82470cb9) (w 0xe44110833a8123 0xc940228091015e 0x1e1c01e85030b66 0x11601580210f7e))) (q (q (w 0xcd430882ff0081 0x70a020c6050bde 0x24644187bf0836 0x1ae4069c4a10771) (w 0x70c41483f700c6 0x18a444180910432 0x1de405780410b56 0xc943ac87190efa)) (q (w 0x1063c387810042 0x244c1f1807b0e35 0x3c4020804b1272 0x17b408040418042) (w 0x11f42e382ff0146 0x1ee09c8055133e 0xcd42ff8017014d 0x1e2438c81490dae)))) (q (q (q (w 0x203431d85d6802f 0x4ec03180c28123 0x1ec06284190122 0x1c643be800908b2) (w 0x106c3bd40098f0e 0x203407e40098012 0x2410c804f0e22 0x1043ac8515002e)) (q (w 0x1e0401083251002 0x1143c487870f7e 0x4aa004c02b007a 0x47408888f50a9a) (w 0x2a40fe80590292 0x5e1c8804b0f12 0x864388882f0161 0x86200bc137002e))) (q (q (w 0x14c031814903aa 0x1dec43d83b7001a 0x243bc8391002e 0xc943ac88010082) (w 0x1efc01080450f12 0xf401581370f0e 0x5e48380888013 0x10640280d90fed)) (q (w 0x186a022c0ab1171 0x25b430084270106 0x13e178845b0072 0x3e0508215001d) (w 0x28419d8247000d 0x1b5202cc105015e 0x1d840078697009e 0x140c13882b5102a)))))) (q (q (q (q (q (w 0x114281805913ee 0xac2d9803d0012 0xac02281370656 0x21ac1bf84a8801f) (w 0x3c027c5030d62 0x2372007c03d0056 0x4a202cc84f0a2a 0x7940bd83d5044a)) (q (w 0xb6416d806304b2 0x31440685f30276 0x1ee19a80550bfe 0x20e3f985230af1) (w 0xee41c5835d0421 0x403b8089876e 0x17fc19c80830a2a 0x202c2e3880d103a))) (q (q (w 0xed41ff4083856a 0x18c0bd835d035a 0x20c09c813b018a 0x1ec1758059038e) (w 0x1663b482b5020a 0x16410c82550065 0xf4020813710ba 0x24082802b0ed2)) (q (w 0x49402b807a8067 0xbac40e81d080af 0x35c38880550b8e 0xcc09280570432) (w 0x58c3b48105056a 0x240208045001e 0x2622007c02b007a 0x171c406881d0bfe)))) (q (q (q (w 0x18c06e4033856a 0x13401981370cb2 0x1ffc01083250ee2 0x862019c7f90a2a) (w 0x1f7c02d803304d6 0x1dc415a87d10e46 0xce0208021064a 0xc9401980db0169)) (q (w 0x1fe428a87ff0042 0x3e015803d001e 0x5e1c88503002d 0xac02080e7001e) (w 0x25b409d4033801e 0x11ac48987df00c6 0x1f6c49480f108a6 0x1c42022c39103fa))) (q (q (w 0x1dc415a814505aa 0x181c2e585f1064a 0x1dc202bc0b10c8a 0xc94031814903aa) (w 0x1f7c43d83b7001a 0x84022821900ae 0x10400780330722 0x3e004803d0056)) (q (w 0xd84019c35d02a1 0x314300806302f6 0x3d410b87bd0ede 0x2400782f311f6) (w 0x162a020c7cf007a 0x79c0fa839b0f66 0x261445e82b1055a 0x35c2e28379041a))))) (q (q (q (q (w 0x864192876f109a 0x38c08280210082 0x160439b87cf0fba 0x1464004800f05e6) (w 0x85c31e85d68083 0x11617982b50ec2 0xa7c02bc4b713a1 0xbcc54985ff113e)) (q (w 0x1640f687c080b3 0x85c3b087c9009a 0xbcc0228a930c02 0x166019817a808b) (w 0x204403180c5024e 0x1d8c40a89eb06f2 0xc9402287c3019a 0x3c01082f30082))) (q (q (w 0x11601e802b0012 0x16e42982170c01 0x9cc421839f0bbd 0x1d8438a84590926) (w 0xbcc15f82b5057a 0x1d842c7801e80f7 0x1ec0dc87270f8a 0x1d8c40a826e803f)) (q (w 0x104192801f0f86 0x1464004800f0042 0xeda00fc0450432 0xe41c185c5106a) (w 0x1bac4be86ad01f6 0x204436683f7030a 0xbcc3e7876f020a 0x1161a784e68083)))) (q (q (q (w 0x61436a83330d2d 0x18040e680d707ee 0x4dc0228a9306f2 0x1b0445980d2808b) (w 0x7541fb85ff00c6 0x1143b0825d10a6 0x134020841b0432 0x3c01082f3064a)) (q (w 0x1da200fc01f0012 0xbcc42e832500b6 0x58c004800f0042 0xf4015801f0fee) (w 0x35c02e85068083 0x1da415a8379008b 0x58c3fb8041064a 0x240158021003e))) (q (q (w 0x2894414401f801e 0x14b442b85268083 0x44029863308a6 0xac1c8887b0766) (w 0xf400f800f0012 0x220c0584011826e 0x1da442980538c0a 0x3c004885d064a)) (q (w 0xac00887f71016 0x28940ea405b803e 0xc943b482630432 0x4440587f700b6) (w 0x2400782f3003e 0x1e7a004c03d0056 0x23a2007c00901b2 0xcc35d401188b2)))))))) (q (q (q (q (q (q (q (w 0x4406280cb02f6 0x98410c401f80fa 0x84192875b003e 0x7e3c7877308b2) (w 0x269435d84bd04ad 0x21342e385ed069e 0x106c19282190eb6 0x7c3c8804d0042)) (q (w 0x1e5c3ce8773001e 0x24074878f0056 0x2401588a7007a 0x2401e806a801f) (w 0xdb44b34009801e 0x92c039808f005a 0xeac149885d0042 0x5640a3802b026e))) (q (q (w 0x2b2007c00902b6 0x1b2200fc153029a 0xb60a3820b0afa 0xce220866b0b15) (w 0xb201ec14703fd 0x7c28a802107ee 0xac09b83bf001e 0x82007c00902a6)) (q (w 0x112405c401f8de6 0xac004800f114e 0x8ec19c4009826e 0x3ac1a9400f8562) (w 0x126429c83c70842 0x16e1ac83ea805b 0x8ba02eca550231 0x118432d406b8be2)))) (q (q (q (w 0x1f61fb86de80f7 0xb742fc85ab01c1 0x127c12d84fd03ca 0x211403740838722) (w 0x28e0a1835280df 0x262053c2051271 0xb9403983e3093e 0x12c1c889391226)) (q (w 0x10c4ec82c280e7 0x2a64a880208133 0x82055c1e90041 0x206401040ad89ee) (w 0x2c63ab8020815f 0x8205ac7b50041 0x210401040b98442 0x34e0f880208187))) (q (q (w 0x8206cc9f90041 0x138c01040db8e96 0x1b6036802081bb 0x82070c1090041) (w 0xf94010402f805e 0x1de03b802081c7 0x78a010c4350041 0x241432940e782b2)) (q (w 0x1264325849c81d7 0x3ee0d888c281eb 0x3f612980090e15 0x6cc17780930339) (w 0xb5c16e8277036a 0x227c2f980b10d2a 0xa4c19885ff0676 0x1bbc00b80f30dfe))))) (q (q (q (q (w 0x96c28186f90e06 0x1bdc24f84f503ca 0x243fd87070e1a 0x3f4281829704a6) (w 0x28443f852a8127 0x1be438081670526 0x2c419d40ff8a06 0xbc401c40a18142)) (q (w 0x284368889b08b6 0xcc430080f30d26 0x1bdc00b86ff01fe 0x140c12986f90e02) (w 0x2438680fd0126 0x234073401784a6 0xbcc37f856711ea 0x14c54940398e1e))) (q (q (w 0x2437c86f70ff6 0x21ec495405384a6 0x14c0b3829300e6 0x2437c87010096) (w 0x1fec0dc405384a6 0x1ce37c87010dfe 0x14c03984490525 0x2438486f70e1e)) (q (w 0x1c1c00b851504a6 0x5e1298009052e 0x5a029c253114d 0x15c12b40179216) (w 0x13c092875280af 0x13e38386f50a06 0xdc1a780570d65 0x1c2444f804d0836)))) (q (q (q (w 0xbcc42985150bfe 0x1bdc00b804f0e1e 0x243fd86f90e0e 0x5a2027c29704a6) (w 0xefc08a83f702ea 0x51c37c89b70e12 0x94c0048017009e 0x242c38640179216)) (q (w 0x261298009002e 0x1c444148a2501d1 0x266c1a9401784a6 0x20b202bc49f009f) (w 0x1ce26b84fb144a 0xe44041847b140d 0x236411f81388107 0x1b94041882d0f92))) (q (q (w 0x2402b803701ae 0x47c0864093852e 0x24c28a86e70106 0x1efc12d80d7013a) (w 0xa5c0048057006e 0xf14404806e80af 0x403b808880df 0x105c0b1810500de)) (q (w 0x217402b87bf010a 0x24fc02140018012 0x122037c39108f6 0x26d402a845305d6) (w 0xf1c0378163105a 0x1cc37282590aba 0x35c3df80090a02 0xacc1c086c680df)))))) (q (q (q (q (q (w 0x152037c00900de 0x12417583ef14aa 0x12423d805c8093 0x35c3df85010dce) (w 0x2423c8297006e 0xacc1c086c88093 0x11e403785150092 0x1c2c02b8001006e)) (q (w 0x14c004829710ba 0x4d428a80a48003 0x242c12980010093 0x94c00b86f88003) (w 0x1be202ac90b002f 0x242c37b40579216 0x640c5808a80bb 0x66414822f0e22))) (q (q (w 0x4004899b0639 0x1ba418e406f893e 0x4004806f0ab6 0xdc21286c68003) (w 0x1fe4039807f00df 0x96c0008009052e 0x1ce3858253114e 0x219c09081e50c6d)) (q (w 0x1cc28a87ff05e6 0x1efc12d849f0002 0x1c2c12988a710ba 0x20b4292805080e7) (w 0x94c45382f30a2a 0x21ec50b804280a3 0x14447f40838722 0x1c2c0398083023e)))) (q (q (q (w 0x127c0008253114e 0x9a2028c90b0f7e 0x1fe422c85250a3a 0x94c02440738a2a) (w 0x1fe2024c90b00a2 0x47c2fa85150c1a 0x409c899f0b8a 0x1140b1810504b6)) (q (w 0x127c00080830e16 0x242c3df80530092 0xefc068895680a3 0x124044c253010b) (w 0x12648580510012 0x1ba028c1710321 0x1be14b80d70196 0x1f6c078845312dd))) (q (q (w 0x2a5a045c39103fa 0x4e440685ff0a4a 0x22c01b80a701e2 0x1be14b851500de) (w 0x1c403bc0771225 0x12426a800900de 0xda037c00113be 0x4438880c500b2)) (q (w 0x4f403185c50d92 0x1cc08287bd042e 0x277c179806f02c6 0x1efc029885d09aa) (w 0x14e02482970002 0x1661798a2510e9 0x16402f801500ed 0x1efc029801f008a))))) (q (q (q (q (w 0x12426a8253114e 0x2fa00ac00113be 0x19b42aa858710be 0x117c22e81f50b4e) (w 0x17fc0198075152e 0x6340f288cb117a 0x171440682b1055a 0x11440b8379041a)) (q (w 0xbcc00a8163020a 0x1efc45384d513be 0x4004857104a6 0x648580530092) (w 0x1c2a00ac2b30371 0x2174453815b0356 0x21200fc00104a6 0x94c000801f1216))) (q (q (w 0x266c1aa40018012 0xce27583b6803f 0x11600080a30011 0x14141c580b90a55) (w 0x11624f80448093 0xdc06b83ef0075 0xa5c37b8049008a 0x116000849f003e)) (q (w 0xd4a029c2b30179 0x16600480010092 0x1f4439183cb0325 0x17e12d870f0ff2) (w 0x1be3c881ef0f1d 0x1ce42688950c19 0x13d41c184ff0b5d 0x35c037407589fa)))) (q (q (q (w 0xe04360406f8df2 0x1de12d807f00e6 0x3bc16b81e500e9 0x1c042b386ff0796) (w 0x17c03782f300ee 0x12402c803707de 0x127c00f829704a6 0x11412d80090002)) (q (w 0x1ae4067803a803f 0x7a01dc297006e 0xd340db401f9216 0x13448989bb0b52) (w 0x22a425e88b0808b 0xe04367404981ae 0x1fe439180490566 0x24129879f0e1e))) (q (q (w 0x22024c297006e 0x21c07640598702 0x1ae415985d7043a 0x1de434c80d700b2) (w 0x94c3bd87730dee 0x20a202cc297006e 0x180c40685b90102 0x1b0435389fb0bfe)) (q (w 0x1a8417980d70702 0x5a02fc78f0dfe 0x1341a980370122 0x5e14b80090002) (w 0x463de80630021 0x73400880150d65 0xd4c48580170702 0x240008297009a))))))) (q (q (q (q (q (q (w 0x22241c086c28023 0x17c0088701019a 0x1124022804900b2 0xdc1aa82531216) (w 0x400f804d06a6 0x4a008c2970012 0x94c00080110892 0x44026831c8023)) (q (w 0x2972000c0090002 0x1a32004c2b3019e 0x191a008c3351146 0x15401b401581ae) (w 0xa5c0008391107a 0xac4858230802f 0x7e12982970002 0x361c880210019))) (q (q (w 0xe2022c0b71451 0x23a01cc70d120a 0x3c4060845102e6 0xe449883b5060a) (w 0x37c02286ff0796 0xeac4fa8701004e 0x7c07381470526 0x1bdc14b870d0f1a)) (q (w 0x94c000802b0df2 0x23416880248093 0x1c3438780eb05e6 0x39c00686ff007a) (w 0x1be414b870d0f1a 0xac37b8049077e 0x242c00f82530002 0x97c53b870e801b)))) (q (q (q (w 0x7e14b870d0f1a 0x1be2012c25f0e1d 0x594100401f803e 0xa2404d403d8486) (w 0x9c01e8039021e 0xa4c4fa802f02ea 0x1e34380801f02b2 0x7e37c82970e1a)) (q (w 0x90c24280e30401 0x27fa012c70d004a 0x17642ee829b0336 0x17cc430801b000a) (w 0x17fc07c80f7113e 0xbc433b80bb01ca 0x1c3425880250da2 0x10da002c25b0dde))) (q (q (w 0x5640a3816901b2 0x6c1fb80028037 0x1bdc37c801f000a 0xac14b870d0f1a) (w 0x242c00682530002 0xac48581ea8007 0xe001800104a6 0xfbc01b80350d75)) (q (w 0x94c4cd83530702 0x5a002c003052e 0xfba006c6670b96 0xc006802d106e) (w 0x36129877304b6 0x5e1a981610e7d 0x5c00dc1fb006d 0x1424c800d0f1e))))) (q (q (q (q (w 0xc3b986f904b6 0xfba002c29704a6 0x13c001400d9332 0x19743378006802f) (w 0x7e4cd8380800f 0xd435c40258006 0x44a013c03704a6 0x17fc3e28727001e)) (q (w 0x227c17781050cc2 0x26fc00884d70bd6 0x9dc012802704b6 0xdc06b810d000e) (w 0x15c42588297002e 0x400180d30b02 0x7341f3400781b6 0x266c0278381006e))) (q (q (w 0x3400386f70dfe 0x1e14b8003000a 0x943538241004d 0xa5c1298017006e) (w 0x3c00f86b2801f 0xc00382b3001a 0xd4c0014007800a 0x25841b58182801b)) (q (w 0x6a409f8a910332 0x11dc1c6806d125a 0xc000800d0a12 0xe440108098801b) (w 0xe9c496400f8002 0xc00bc3530a12 0x8941a9401f8002 0xb6001802b8156)))) (q (q (q (w 0x4017c3650305 0xb44b040358006 0x165200fc01f006a 0x13ec17580630066) (w 0x1224064402d8022 0x9c1e5838104a2 0xce2b480370ef2 0x90436f83b50191)) (q (w 0xb4155857f09b6 0x15a4019825b013a 0x3c00f803701ae 0xc0008005000e) (w 0x1f9454d4033852e 0xd63bc80b30796 0xd412d89190059 0x126406186350cce))) (q (q (w 0x13e41c1803701ae 0x1c00f80ab0a16 0xb614b8005001e 0x1de401a80670c61) (w 0x1a9c1e5815c806b 0xb401a82250702 0x142c05584f90706 0x3c00f803701ae)) (q (w 0xa5c1298003000e 0xe0421982ba805b 0xc3bc80270796 0x44a013c297006e) (w 0x1c9c17782ed0cc2 0xc400885eb0f8a 0x12c4013825b137e 0xdc06b85810ae2)))))) (q (q (q (q (q (w 0xd640e48297003e 0xc600080030306 0x9c1f5825b1359 0xc4155857f0a9a) (w 0x258426e818306b2 0x7c01b8033005a 0x1414b80030002 0x7e00780070932)) (q (w 0x5c017802b12c1 0xe042848594802f 0x60a013c569061e 0x28b427c402b8a76) (w 0x142c0558311013e 0x1acc013802b12c2 0x18a4316891d030e 0xf2c33386650b5a))) (q (q (w 0x96c00b803701ea 0x3c00f86f70dfe 0xc0008005000e 0x943614005852e) (w 0x94c3c880cd00a6 0xa003c77b04b6 0x33402986c3084a 0x1dec12d82530f22)) (q (w 0x1f0c00384990036 0x1dec380825b001e 0xc53d8297000a 0x75c14540058002) (w 0x1e26e84c7098a 0x1cc2002c90b0009 0x27d4013873d02b6 0x242c06980db0756)))) (q (q (q (w 0x14000800304a6 0x56441b8380801f 0x142c055821a802f 0x1994314802b12c2) (w 0x5cc00b86a301ea 0xa4c1d589f5004e 0xc129890b00d2 0x6e00280e70002)) (q (w 0xe04014800b0191 0x6c007400b8ad2 0x2e4cd800a801f 0x1caa003c99b000d) (w 0xc005800701b6 0x3c12980050002 0x242c00b83aa800f 0x2e12980050006))) (q (q (w 0xf2c48581f70e01 0x1c24c800b0f86 0x39c007877b04b6 0x34c23a4005800a) (w 0x142424082cd125a 0xc72003c0db063a 0xc4a005c92d0a12 0xe3c1ff800d0216)) (q (w 0x1c129831d0e8e 0x4002846f0016 0xe3418e400d8006 0x14237800d1522) (w 0x120418e400d8006 0x12005c9610016 0x12007c003063a 0x60a00bc003083a))))) (q (q (q (q (w 0x254332862900b6 0x14242c9854d006e 0x1264006800f0902 0xa5c0008005000e) (w 0xffc18980510006 0x2c0078481034a 0x94c0008003000e 0x2a42003c017000a)) (q (w 0x1c00784810716 0xbcc16b4005800a 0x1bdc0348040800f 0x524278400b84a6) (w 0x203405385ff021e 0x1dcc00586f700d2 0x1144fa400b84a6 0xe3433e84f8801b))) (q (q (w 0xb8408d400f87de 0x3e1f78001001e 0x80c00bc90b00d1 0x1c643bd87890ef2) (w 0x1400084b104a6 0x7e037879e8037 0x1c3c3e8872309c9 0x1bfc3778202804b)) (q (w 0x295411b8018804f 0x9c38040198e22 0x2a4c54b82b10032 0x17b416885ff038a) (w 0x17e42fb85f30b56 0x7c01282f305ae 0x1400084b104a6 0xa5c01b801b04b6)))) (q (q (q (w 0x79423a82771216 0x14001885501a6 0x1f4200cc00f0002 0x1e2012c70f03f6) (w 0x199c29c83cd0a4a 0x163c00881f30562 0x1f2c3e286ff0e4e 0xbcc12d8297006e)) (q (w 0x1c242928176804f 0x12c4013807301ea 0x126412d8297006e 0xdc00f802505e6) (w 0xa624c825b052e 0x1412980191216 0xdc1c1801b0002 0xb5a015c00f052e))) (q (q (w 0x159c179843d1126 0x96c27281050df2 0x159c21c402d8796 0x126407a81f70cca) (w 0xf2c01681e509ea 0x242c12d86a3012e 0x94c1c1801b0056 0xdc000800f000a)) (q (w 0x6c01b402b852e 0x6e14b800306a6 0x199c37c85ad000d 0x1a8c1e580f503ee) (w 0x96c05480250052 0x13e424c81e50036 0xd4c01b802b09e6 0x4001829704a6))))))))) (q (q (q (q (q (w 0x1e0028513001e 0x1f4406b83cb02d5 0x11c30e401b8e1e 0x1f4437f8727070a) (w 0xaea015c7cb0f8a 0x18c01583590796 0xaa41db8277156a 0xa400f80d30032)) (q (w 0xa5c1298ab7006e 0xe2c1cc80030002 0x1c0b0848d0ada 0x200cc005001e) (w 0x11c234402b907a 0x1f143e88727004e 0x9e14b80370f96 0x1c00c838b0151))) (q (q (w 0x1c12981610026 0x141c0803a800f 0x1c28f827d001e 0x2aa200cc0010006) (w 0x6bc01280770ace 0x94c00f85170c1e 0x146400780050962 0xc28f803704fa)) (q (w 0x96c14b8001000e 0x374009890b0032 0xc003800104a6 0x76408786d8800f) (w 0x1e7c02b825b014e 0x1412987730f22 0x1c1c88021033e 0x2a007c04b0002)))) (q (q (q (w 0x274376400b800a 0x1c3c05380d7021e 0x4c29282688027 0x162c0f9868a8027) (w 0x1f7c38082f301ae 0x2c12d80130fa6 0xdc0388453001e 0xd4c485819f0086)) (q (w 0x13e4270802109fe 0x414b804b0722 0x1c05580050006 0xd4c1c5802a8017) (w 0x242c00f400f8006 0x94c3b9800f006e 0x4e0058005052e 0x5841a9803f006d))) (q (q (w 0x1e243bc856d08b2 0x12c414b87190ef6 0x2c00280030002 0x1f44120870e8033) (w 0x441568026803f 0xa5c01b825b00e6 0xf2c03a401185e6 0xbcc00886ff0ace)) (q (w 0x1c05584b1003e 0x4c0148297006e 0x14005800f0032 0x84c48582530002) (w 0x2e00380010006 0x84485800d033d 0x412983910096 0x1aa006c00b000e))))) (q (q (q (q (w 0x263c0aa86350362 0xa4c07086f901be 0x1e3c48584590796 0x94c3b987910f3e) (w 0x3400580e7000a 0x5a007c0070156 0x5841c0401184a6 0x242c0b682350526)) (q (w 0x33407d81548027 0x38438080df01ae 0x2ac07382530526 0x1f7c179890b0022) (w 0x3c008825b0026 0x1c002800304a6 0xc72003c00d0016 0x1ae2005c41d0e8e))) (q (q (w 0x1dcc00182b30862 0x18435c400d84a6 0x74c26083f70d32 0x1df438c80d7001a) (w 0x1de400282530ee6 0x1c20e80370016 0x3602e82970006 0x94c3c782410df1)) (q (w 0x1c005841d006e 0x1aba007c2970006 0x6c0328383015e 0x1fbc3ff87d10e1e) (w 0xdc00285710e76 0xc003800b083a 0x3400782970002 0x5403e86c0800b)))) (q (q (q (w 0x1ec368401180e6 0x1bfc35983cb07ee 0x3c00280090022 0x1c005841d006e) (w 0x3412d82970006 0x242c04440059216 0x3540018007000a 0x1600380030002)) (q (w 0x6b2003c3db0aa1 0x8c0038315015a 0x2d430b8a81114a 0x6f424e89b30106) (w 0x400282970006 0x31c0d38188800f 0xc002849d000e 0x290c47d801d0002))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1873 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h23 h40 h55 h59 h61 h95 h97 h103 h108 h117
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u44 := (R u108 Z2223 108)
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
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4165,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1089 18),(R u98 Z2160 98),Z3615⟩,⟨(R u40 Z360 40),(R u18 Z1303 18),Z2369,Z3873⟩,⟨Z632,Z1516,(R Z2776 u53 53),Z3972⟩,⟨Z819,(R u108 (R u98 Z1840 98) 108),Z3177,Z4059⟩⟩,⟨⟨(R u65 Z125 65),Z1158,(R u108 Z2257 108),Z3706⟩,⟨(R u1 Z424 1),(R (R Z1367 u31 31) u59 59),(R u34 (R u18 Z2551 18) 34),Z3908⟩,⟨Z671,(R u127 (R u95 Z1594 95) 127),(R u55 (R u40 Z2865 40) 55),Z3991⟩,⟨(R u82 Z903 82),(R u40 (R u34 Z1916 34) 40),Z3324,Z4081⟩⟩,⟨⟨(R u1 Z211 1),Z1211,(R (R Z2300 u47 47) u61 61),Z3762⟩,⟨Z497,Z1413,Z2630,Z3930⟩,⟨(R u95 Z758 95),(R u34 (R u1 Z1666 1) 34),Z2958,(R Z4019 u23 23)⟩,⟨Z962,(R u40 Z2028 40),Z3456,Z4123⟩⟩,⟨⟨(R Z298 u66 66),Z1260,Z2339,Z3835⟩,⟨Z554,(R u95 Z1475 95),Z2691,Z3952⟩,⟨Z790,(R u103 Z1779 103),Z2997,Z4040⟩,⟨(R u82 Z1011 82),Z2106,Z3553,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1107 82),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3620⟩,⟨Z387,(R u82 Z1319 82),Z2375,Z3878⟩,⟨Z638,Z1539,(R u117 Z2787 117),Z3977⟩,⟨Z828,(R u103 Z1880 103),(R (R Z3200 u61 61) u64 64),Z4064⟩⟩,⟨⟨Z159,(R u95 Z1166 95),(R u108 Z2262 108),Z3722⟩,⟨(R u65 Z440 65),(R Z1391 u123 123),(R u98 (R u82 Z2577 82) 98),Z3914⟩,⟨Z701,(R u127 (R u95 Z1599 95) 127),(R (R Z2907 u119 119) u128 128),Z3998⟩,⟨(R u82 Z910 82),(R u98 Z1937 98),Z3333,Z4095⟩⟩,⟨⟨(R u65 Z227 65),Z1217,(R (R Z2323 u111 111) u125 125),Z3767⟩,⟨Z517,Z1437,(R (R Z2645 u119 119) u123 123),Z3936⟩,⟨Z778,(R u34 (R Z1729 u2 2) 34),(R Z2963 u125 125),(R Z4025 u23 23)⟩,⟨Z970,Z2070,Z3465,Z4127⟩⟩,⟨⟨Z329,Z1274,Z2355,Z3847⟩,⟨(R Z588 u44 44),Z1490,Z2699,Z3958⟩,⟨Z794,(R u103 Z1791 103),Z3004,Z4044⟩,⟨(R u117 Z1053 117),Z2117,Z3572,Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1114 82),(R u108 Z2198 108),Z3639⟩,⟨(R Z405 u104 104),(R u82 Z1332 82),Z2435,Z3896⟩,⟨Z652,Z1546,Z2794,(R Z3981 u23 23)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u117 (R u103 Z1892 103) 117),Z3222,Z4070⟩⟩,⟨⟨Z185,(R Z1178 u119 119),(R u108 Z2268 108),Z3737⟩,⟨(R u65 Z447 65),Z1399,Z2594,Z3918⟩,⟨Z721,(R Z1627 u31 31),Z2922,Z4010⟩,⟨Z917,(R u103 Z1997 103),Z3412,Z4114⟩⟩,⟨⟨(R u65 Z237 65),Z1225,(R (R Z2328 u111 111) u125 125),Z3810⟩,⟨Z524,Z1445,Z2655,Z3940⟩,⟨Z782,(R u98 Z1739 98),Z2968,(R Z4030 u23 23)⟩,⟨(R u18 Z982 18),Z2086,Z3493,Z4132⟩⟩,⟨⟨(R u103 Z335 103),Z1283,Z2359,Z3858⟩,⟨Z618,Z1503,(R u117 Z2745 117),Z3962⟩,⟨Z807,(R u40 (R u34 Z1800 34) 40),Z3071,Z4049⟩,⟨(R u117 Z1069 117),(R u34 Z2135 34),Z3579,Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1121 82),(R u108 Z2253 108),Z3651⟩,⟨(R u1 Z417 1),(R Z1362 u31 31),Z2488,Z3902⟩,⟨Z663,(R u127 (R u95 Z1586 95) 127),Z2859,Z3985⟩,⟨(R u82 (R u65 Z866 65) 82),Z1905,(R (R Z3227 u125 125) u128 128),Z4075⟩⟩,⟨⟨(R u1 Z200 1),Z1199,(R u108 Z2275 108),Z3756⟩,⟨Z455,Z1404,(R u55 Z2606 55),Z3924⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1631 u31 31) u64 64),(R (R Z2938 u59 59) u61 61),Z4014⟩,⟨Z950,(R (R (R (R u103 Z2009 103) u104 104) u111 111) u119 119),Z3434,Z4118⟩⟩,⟨⟨Z262,Z1235,Z2332,Z3820⟩,⟨Z541,(R (R Z1470 u31 31) u61 61),Z2680,Z3946⟩,⟨Z786,Z1746,Z2991,Z4034⟩,⟨(R u82 Z999 82),Z2097,Z3505,Z4137⟩⟩,⟨⟨(R u103 Z344 103),(R u18 Z1290 18),Z2364,Z3863⟩,⟨Z626,Z1510,(R (R (R u117 Z2750 117) u119 119) u125 125),Z3966⟩,⟨Z815,(R u108 (R u98 Z1827 98) 108),(R (R (R Z3096 u44 44) u59 59) u64 64),Z4055⟩,⟨(R u18 Z1082 18),(R u98 Z2151 98),Z3595,Z4157⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4166,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1094 18),(R u98 Z2161 98),Z3616⟩,⟨(R u40 Z363 40),(R u18 Z1305 18),Z2370,Z3874⟩,⟨Z633,Z1529,(R u117 Z2781 117),Z3973⟩,⟨Z820,Z1852,Z3196,Z4061⟩⟩,⟨⟨(R u65 Z126 65),(R u95 Z1160 95),(R u108 Z2258 108),Z3716⟩,⟨(R u1 Z426 1),(R u95 Z1378 95),(R u34 (R u18 Z2557 18) 34),Z3909⟩,⟨Z690,(R u127 (R u95 Z1595 95) 127),(R u55 Z2866 55),Z3995⟩,⟨(R u82 Z906 82),(R u40 (R u34 Z1917 34) 40),Z3325,Z4083⟩⟩,⟨⟨(R u1 Z212 1),Z1212,(R (R Z2302 u47 47) u61 61),Z3763⟩,⟨Z498,Z1414,Z2636,Z3931⟩,⟨(R u95 Z764 95),(R u34 (R u1 Z1668 1) 34),(R (R Z2959 u123 123) u125 125),(R Z4020 u23 23)⟩,⟨Z964,(R u40 Z2029 40),Z3460,Z4124⟩⟩,⟨⟨Z300,Z1265,Z2341,Z3837⟩,⟨Z562,Z1478,Z2692,Z3954⟩,⟨Z791,Z1780,Z2998,Z4041⟩,⟨Z1021,Z2109,Z3559,Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1108 82),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3632⟩,⟨Z393,(R u82 Z1322 82),Z2376,Z3879⟩,⟨Z648,Z1540,(R u117 Z2788 117),Z3978⟩,⟨(R u18 (R u1 Z833 1) 18),(R u117 (R u103 Z1881 103) 117),(R (R Z3201 u61 61) u64 64),Z4065⟩⟩,⟨⟨Z161,Z1167,(R u108 Z2265 108),Z3724⟩,⟨(R u65 Z441 65),Z1394,(R u98 (R u82 Z2583 82) 98),Z3915⟩,⟨Z718,(R u95 Z1600 95),(R (R (R Z2909 u104 104) u119 119) u128 128),Z4000⟩,⟨(R u82 Z912 82),(R u98 Z1938 98),Z3337,Z4097⟩⟩,⟨⟨(R u65 Z231 65),Z1218,(R Z2324 u111 111),Z3769⟩,⟨Z518,Z1439,(R (R Z2646 u119 119) u123 123),Z3937⟩,⟨Z779,(R u98 Z1735 98),(R (R Z2964 u123 123) u125 125),(R Z4026 u23 23)⟩,⟨(R u18 Z971 18),Z2076,Z3467,Z4129⟩⟩,⟨⟨(R u103 Z330 103),Z1277,Z2356,Z3848⟩,⟨(R Z589 u44 44),Z1500,(R u117 Z2732 117),Z3959⟩,⟨Z795,Z1792,Z3013,Z4046⟩,⟨(R u117 Z1059 117),(R u34 Z2122 34),Z3574,Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u82 Z1115 82),(R (R Z2222 u111 111) u123 123),Z3642⟩,⟨Z406,(R u82 Z1334 82),(R u40 Z2450 40),Z3897⟩,⟨Z653,Z1547,Z2805,(R Z3982 u23 23)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u103 Z1893 103),(R (R Z3224 u125 125) u128 128),Z4071⟩⟩,⟨⟨(R Z190 u66 66),Z1182,(R u108 Z2269 108),Z3739⟩,⟨(R u65 Z449 65),Z1400,(R u55 Z2595 55),Z3919⟩,⟨Z722,(R (R Z1628 u31 31) u64 64),(R (R Z2933 u59 59) u61 61),Z4011⟩,⟨Z926,(R (R (R (R u103 Z2005 103) u104 104) u111 111) u119 119),Z3415,Z4115⟩⟩,⟨⟨(R u65 Z238 65),Z1227,Z2329,Z3813⟩,⟨Z529,Z1447,Z2656,(R Z3943 u23 23)⟩,⟨Z783,(R u98 Z1740 98),Z2978,(R Z4031 u23 23)⟩,⟨(R u18 Z983 18),Z2088,Z3495,Z4133⟩⟩,⟨⟨(R u103 Z336 103),Z1286,Z2361,Z3859⟩,⟨Z621,Z1504,(R (R (R u117 Z2747 117) u119 119) u125 125),(R Z3963 u23 23)⟩,⟨Z812,(R u40 (R u34 Z1811 34) 40),(R (R (R Z3092 u44 44) u59 59) u64 64),Z4050⟩,⟨Z1070,(R u34 Z2137 34),Z3589,Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1126,(R u108 Z2254 108),Z3666⟩,⟨(R u1 Z420 1),(R (R Z1363 u31 31) u59 59),(R Z2511 u53 53),Z3903⟩,⟨Z664,(R u127 (R u95 Z1588 95) 127),(R u55 Z2860 55),Z3986⟩,⟨(R u18 Z890 18),(R u40 (R u34 Z1906 34) 40),(R Z3229 u128 128),Z4076⟩⟩,⟨⟨(R u1 Z205 1),Z1200,Z2276,Z3758⟩,⟨Z472,Z1406,(R u55 Z2607 55),Z3925⟩,⟨(R (R Z748 u31 31) u47 47),(R u95 Z1634 95),Z2946,Z4015⟩,⟨Z952,(R (R (R u103 Z2010 103) u111 111) u119 119),Z3437,Z4120⟩⟩,⟨⟨Z287,Z1248,Z2333,Z3821⟩,⟨Z542,(R (R Z1471 u31 31) u61 61),Z2681,Z3947⟩,⟨Z787,(R Z1769 u39 39),Z2992,Z4035⟩,⟨(R u82 Z1000 82),Z2100,Z3521,Z4138⟩⟩,⟨⟨(R u103 Z345 103),(R u18 Z1293 18),Z2365,Z3864⟩,⟨Z628,Z1513,(R (R u117 Z2751 117) u125 125),Z3967⟩,⟨Z816,(R u98 Z1828 98),(R u108 Z3111 108),Z4056⟩,⟨(R u18 Z1083 18),(R u108 (R u98 Z2154 98) 108),Z3596,Z4162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4167,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1095 18),(R u98 Z2163 98),Z3618⟩,⟨(R u40 Z366 40),(R u18 Z1306 18),Z2371,Z3875⟩,⟨Z634,Z1536,(R u117 Z2782 117),Z3974⟩,⟨Z821,(R (R Z1873 u39 39) u53 53),(R (R Z3198 u61 61) u64 64),Z4062⟩⟩,⟨⟨(R u65 Z127 65),Z1161,(R u108 Z2259 108),Z3718⟩,⟨(R u65 Z434 65),(R u95 Z1379 95),(R u34 (R u18 Z2560 18) 34),Z3911⟩,⟨Z693,(R u127 (R u95 Z1597 95) 127),(R u55 (R u40 Z2869 40) 55),Z3996⟩,⟨(R u82 Z907 82),(R u34 Z1924 34),Z3327,Z4085⟩⟩,⟨⟨(R u1 Z213 1),Z1214,Z2307,Z3764⟩,⟨Z512,Z1432,(R (R Z2641 u119 119) u123 123),Z3933⟩,⟨(R Z772 u111 111),(R u34 (R u1 Z1669 1) 34),(R (R Z2960 u123 123) u125 125),(R Z4023 u23 23)⟩,⟨Z966,(R u40 Z2031 40),Z3462,Z4125⟩⟩,⟨⟨Z302,Z1268,Z2343,Z3840⟩,⟨Z564,(R u95 Z1484 95),Z2696,Z3955⟩,⟨Z792,(R u103 Z1789 103),Z3001,Z4042⟩,⟨Z1023,(R Z2112 u97 97),Z3560,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1109 82),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3633⟩,⟨(R Z401 u104 104),(R u82 Z1323 82),Z2380,Z3881⟩,⟨Z650,Z1542,(R u117 Z2789 117),Z3979⟩,⟨(R u18 (R u1 Z836 1) 18),(R u117 Z1886 117),Z3220,Z4068⟩⟩,⟨⟨Z172,(R u95 Z1169 95),(R u108 Z2266 108),Z3733⟩,⟨(R u65 Z443 65),Z1395,(R u98 (R u82 Z2586 82) 98),Z3916⟩,⟨Z719,Z1606,(R (R (R Z2910 u104 104) u119 119) u128 128),Z4006⟩,⟨(R u82 Z914 82),(R u98 Z1948 98),Z3339,Z4099⟩⟩,⟨⟨(R u65 Z232 65),Z1222,(R (R Z2325 u111 111) u125 125),Z3773⟩,⟨Z519,Z1441,Z2647,Z3938⟩,⟨Z780,(R u98 Z1736 98),Z2965,(R Z4027 u23 23)⟩,⟨(R u18 Z974 18),Z2080,Z3488,Z4130⟩⟩,⟨⟨Z332,Z1280,Z2357,Z3849⟩,⟨(R Z590 u44 44),Z1501,(R u117 Z2733 117),Z3960⟩,⟨Z796,(R Z1796 u97 97),Z3015,Z4047⟩,⟨(R u117 Z1064 117),(R u34 Z2125 34),Z3575,Z4150⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u82 Z1119 82),(R u108 Z2250 108),Z3644⟩,⟨(R u1 Z411 1),Z1337,(R (R (R Z2458 u44 44) u47 47) u64 64),(R Z3900 u23 23)⟩,⟨Z654,Z1548,(R u63 (R u55 Z2811 55) 63),Z3983⟩,⟨(R u82 (R u65 Z862 65) 82),(R u117 (R u103 Z1894 103) 117),(R (R Z3225 u125 125) u128 128),Z4072⟩⟩,⟨⟨Z194,Z1196,(R u108 Z2270 108),Z3741⟩,⟨(R u65 Z450 65),Z1401,(R u55 Z2600 55),(R Z3922 u23 23)⟩,⟨Z723,(R (R Z1629 u31 31) u64 64),(R (R Z2934 u59 59) u61 61),Z4012⟩,⟨Z937,(R (R (R u103 Z2006 103) u104 104) u111 111),Z3417,Z4116⟩⟩,⟨⟨(R u65 Z239 65),Z1228,Z2330,Z3816⟩,⟨Z530,Z1453,Z2678,Z3944⟩,⟨Z784,(R u98 Z1742 98),Z2989,(R Z4032 u23 23)⟩,⟨(R u82 Z997 82),Z2093,Z3496,Z4134⟩⟩,⟨⟨(R u103 Z341 103),Z1287,Z2362,Z3860⟩,⟨Z622,Z1507,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3964⟩,⟨Z813,(R u40 (R u34 Z1812 34) 40),(R (R Z3093 u59 59) u64 64),Z4051⟩,⟨(R u18 Z1077 18),(R u108 (R u98 Z2145 98) 108),Z3591,Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1156,(R u108 Z2255 108),Z3670⟩,⟨(R u1 Z421 1),(R (R Z1364 u31 31) u59 59),(R u117 Z2525 117),Z3904⟩,⟨Z665,(R u127 (R u95 Z1589 95) 127),(R u55 (R u40 Z2862 40) 55),Z3987⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1910 34),Z3317,Z4077⟩⟩,⟨⟨(R u1 Z206 1),Z1202,(R (R Z2297 u47 47) u61 61),Z3759⟩,⟨(R Z484 u2 2),Z1407,(R u55 Z2613 55),Z3926⟩,⟨(R (R Z749 u31 31) u47 47),(R Z1658 u128 128),Z2947,(R Z4017 u23 23)⟩,⟨Z953,(R u40 Z2025 40),Z3439,Z4121⟩⟩,⟨⟨Z288,Z1251,Z2335,Z3823⟩,⟨Z547,(R (R Z1473 u31 31) u61 61),Z2682,Z3950⟩,⟨Z788,(R u103 Z1777 103),Z2994,Z4036⟩,⟨(R u82 Z1007 82),Z2102,Z3524,Z4139⟩⟩,⟨⟨(R u103 Z346 103),(R u18 Z1296 18),Z2367,Z3866⟩,⟨Z630,Z1514,(R (R (R u117 Z2752 117) u119 119) u125 125),Z3970⟩,⟨Z817,(R u98 Z1829 98),(R u108 Z3113 108),Z4057⟩,⟨(R u18 Z1087 18),(R u108 (R u98 Z2157 98) 108),Z3613,Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1103 82),Z2170,Z3619⟩,⟨(R u40 Z372 40),(R u82 Z1316 82),Z2374,Z3876⟩,⟨Z637,Z1538,(R u117 Z2783 117),Z3975⟩,⟨Z822,(R (R Z1875 u39 39) u53 53),(R (R Z3199 u61 61) u64 64),Z4063⟩⟩,⟨⟨(R u65 Z130 65),(R u95 Z1163 95),(R u108 Z2261 108),Z3719⟩,⟨(R u65 Z437 65),(R u95 Z1384 95),(R u34 (R u18 Z2561 18) 34),Z3912⟩,⟨Z695,(R u127 (R u95 Z1598 95) 127),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3997⟩,⟨(R u82 Z909 82),(R u98 Z1936 98),Z3328,Z4091⟩⟩,⟨⟨(R u65 Z225 65),Z1215,Z2320,Z3765⟩,⟨Z513,Z1433,(R (R Z2642 u119 119) u123 123),Z3934⟩,⟨Z777,(R u34 Z1719 34),(R (R Z2961 u123 123) u125 125),(R Z4024 u23 23)⟩,⟨Z967,Z2064,Z3463,Z4126⟩⟩,⟨⟨Z305,Z1271,Z2345,Z3841⟩,⟨(R Z587 u44 44),(R u95 Z1487 95),Z2697,Z3957⟩,⟨Z793,(R u103 Z1790 103),Z3003,Z4043⟩,⟨(R (R Z1046 u23 23) u53 53),(R Z2114 u97 97),Z3561,Z4147⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1113 82),(R (R Z2196 u47 47) u59 59),Z3637⟩,⟨(R Z404 u104 104),(R u82 Z1329 82),Z2381,Z3895⟩,⟨Z651,Z1545,Z2793,Z3980⟩,⟨(R u18 (R u1 Z838 1) 18),(R u117 Z1888 117),Z3221,Z4069⟩⟩,⟨⟨Z184,(R u95 Z1172 95),(R u108 Z2267 108),Z3735⟩,⟨(R u65 Z446 65),Z1398,(R u98 (R u82 Z2587 82) 98),Z3917⟩,⟨Z720,Z1617,Z2912,Z4009⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1950 98),Z3341,Z4101⟩⟩,⟨⟨(R u65 Z233 65),Z1224,(R (R Z2326 u111 111) u125 125),Z3774⟩,⟨Z522,Z1443,Z2652,Z3939⟩,⟨Z781,(R u98 Z1737 98),Z2966,(R Z4028 u23 23)⟩,⟨(R u18 Z981 18),Z2083,Z3491,Z4131⟩⟩,⟨⟨(R u103 Z333 103),Z1282,Z2358,Z3854⟩,⟨Z612,Z1502,(R u117 Z2736 117),Z3961⟩,⟨Z797,Z1799,Z3017,Z4048⟩,⟨(R u117 Z1065 117),(R u34 Z2126 34),Z3578,Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1120 82),(R u108 Z2252 108),Z3649⟩,⟨(R u1 Z414 1),Z1341,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3901⟩,⟨Z657,(R u127 (R u95 Z1583 95) 127),(R u55 (R (R (R Z2829 u23 23) u39 39) u53 53) 55),Z3984⟩,⟨(R u82 (R u65 Z864 65) 82),(R u117 Z1898 117),(R (R Z3226 u125 125) u128 128),Z4073⟩⟩,⟨⟨(R u1 Z195 1),Z1197,(R u108 Z2273 108),Z3746⟩,⟨(R u65 Z452 65),Z1403,(R u55 Z2601 55),Z3923⟩,⟨Z724,(R (R Z1630 u31 31) u64 64),(R (R Z2935 u59 59) u61 61),Z4013⟩,⟨(R Z940 u23 23),(R (R (R (R u103 Z2008 103) u104 104) u111 111) u119 119),Z3432,Z4117⟩⟩,⟨⟨Z247,Z1229,Z2331,Z3817⟩,⟨Z531,(R (R Z1469 u31 31) u61 61),Z2679,Z3945⟩,⟨Z785,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2990,(R Z4033 u23 23)⟩,⟨(R u82 Z998 82),Z2096,Z3498,Z4135⟩⟩,⟨⟨(R u103 Z342 103),Z1288,Z2363,Z3861⟩,⟨Z624,Z1509,(R (R u117 Z2749 117) u119 119),Z3965⟩,⟨Z814,(R u34 Z1815 34),(R (R (R Z3094 u44 44) u59 59) u64 64),Z4054⟩,⟨(R u18 Z1081 18),(R u98 Z2148 98),Z3593,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u95 Z1157 95),(R u108 Z2256 108),Z3697⟩,⟨(R u1 Z423 1),(R (R Z1366 u31 31) u59 59),(R Z2538 u97 97),Z3907⟩,⟨Z670,(R u127 (R u95 Z1592 95) 127),(R u55 Z2863 55),Z3988⟩,⟨(R u82 Z902 82),(R u34 Z1911 34),Z3318,Z4078⟩⟩,⟨⟨(R u1 Z207 1),Z1210,(R (R Z2299 u47 47) u61 61),Z3760⟩,⟨Z486,Z1412,Z2623,Z3929⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),Z2948,(R Z4018 u23 23)⟩,⟨Z961,(R u40 Z2026 40),Z3452,Z4122⟩⟩,⟨⟨(R Z296 u66 66),Z1256,Z2337,Z3833⟩,⟨Z551,(R u95 Z1474 95),Z2690,Z3951⟩,⟨Z789,(R u103 Z1778 103),Z2995,Z4039⟩,⟨(R u82 Z1009 82),Z2103,Z3525,Z4140⟩⟩,⟨⟨Z347,(R u18 Z1297 18),Z2368,Z3868⟩,⟨Z631,Z1515,Z2753,Z3971⟩,⟨Z818,(R u108 (R u98 Z1839 98) 108),(R (R Z3119 u123 123) u128 128),Z4058⟩,⟨(R u18 Z1088 18),(R u108 (R u98 Z2158 98) 108),Z3614,Z4164⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
