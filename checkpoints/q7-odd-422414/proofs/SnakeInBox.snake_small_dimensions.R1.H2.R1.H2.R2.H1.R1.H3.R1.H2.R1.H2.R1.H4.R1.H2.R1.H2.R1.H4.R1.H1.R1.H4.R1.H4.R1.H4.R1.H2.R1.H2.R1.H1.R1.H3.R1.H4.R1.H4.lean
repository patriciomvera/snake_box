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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 14362124374) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 368681) (lf 1663051) (lf 3187075)) (node (lf 9731956875) (lf 401423) (lf 14832803989) (lf 3195205)) (node (lf 118209782145171) (lf 66524279136309) (lf 139103322218701) (lf 100065222246416)) (node (lf 8117288054694580748428) (lf 139101174472877) (lf 132507057627309) (lf 12483584058))) (node (node (node (lf 10134560903) (lf 15436873824) (lf 10134560903) (lf 10134560903)) (lf 127005875314855) (lf 893005) (lf 3375385)) (node (lf 792721505079378056) (lf 864788446778294416) (lf 16711868617) (lf 3440987)) (node (lf 101715094462601) (lf 136901614297257) (lf 1089997568963535010) (lf 10939990040)) (node (lf 1318945) (lf 105565600006302) (lf 134156727894226) (lf 16644333688))) (node (node (node (lf 900812294115631238) (lf 16644882552) (lf 900812294115631238) (lf 900812294115631238)) (lf 15637815465) (lf 1728595) (lf 3326245)) (node (lf 12013756563) (lf 6863008549520194945170) (lf 51133398278171) (lf 3342697)) (node (lf 50031738707979) (lf 1414163272302936090) (lf 127008761233574) (lf 100066027552796)) (node (lf 53330676293661) (lf 630857) (lf 134706483601589) (lf 105565599039546))) (node (node (lf 13624500363) (lf 7315365933) (lf 981902380739747986) (lf 3211577)) (node (lf 47830836387863) (lf 16443220149) (lf 68725718605909) (lf 3424633)) (node (lf 8043618172539944263826) (lf 68723570860061) (lf 15906463915) (lf 102265185058846)) (node (lf 123708011454621) (lf 15503909063) (lf 136905641238713) (lf 15369502784)))) (node (node (node (node (lf 1204363) (lf 133055269191766) (lf 1204363) (lf 1204363)) (lf 1417379) (lf 13758980235) (lf 3350935)) (node (lf 10671480971) (lf 1360113478563840014) (lf 188022327394326) (lf 3211591)) (node (lf 7895918115861830975622) (lf 31339772715033) (lf 139103053652125) (lf 117657408552976)) (node (lf 8117414157133615890572) (lf 7084401006900703232156) (lf 132506990739632) (lf 14362001443))) (node (node (node (lf 13355835527) (lf 138553498501216) (lf 13355835527) (lf 13355835527)) (lf 1384489) (lf 13758980237) (lf 3391773)) (node (lf 1812111379) (lf 63225878470707) (lf 15101239449) (lf 3375457)) (node (lf 12416393353) (lf 136901614280857) (lf 958565) (lf 10201096216)) (node (lf 53328528793629) (lf 1441187618913386528) (lf 133605831098546) (lf 105565330604086))) (node (node (node (lf 5033287691) (lf 16913399932) (lf 5033287691) (lf 5033287691)) (lf 1400875) (lf 63228026183699) (lf 3440943)) (node (lf 1220629) (lf 3825639475) (lf 1558295504352788506) (lf 3342701)) (node (lf 102814874558611) (lf 12685107355) (lf 132506789404873) (lf 117658213859356)) (node (lf 53330676293649) (lf 1745097) (lf 139104664330421) (lf 123157785346106))) (node (node (lf 112710479093899) (lf 11611234445) (lf 6241820755) (lf 3473723)) (node (lf 30238650327047) (lf 31339772796967) (lf 68725987057693) (lf 3187075)) (node (lf 1286173) (lf 68723570745373) (lf 15839346858) (lf 119857371365406)) (node (lf 123708011454609) (lf 598087) (lf 2072701) (lf 136352327729216)))) (node (node (node (node (lf 1105927) (lf 14630559834) (lf 1105927) (lf 1105927)) (lf 1876137) (lf 1794251) (lf 3547567)) (node (lf 79724190736521) (lf 4362477585) (lf 118211661586583) (lf 3277139)) (node (lf 10330428900450345598996) (lf 35737953443865) (lf 9298167940976408625308) (lf 15436218384)) (node (lf 1288047087694594062) (lf 9298010295745849426076) (lf 1990771) (lf 15033720928))) (node (node (node (lf 7305658333200028598407) (lf 1966309) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3825541129) (lf 1062970472097464460) (lf 3473695)) (node (lf 5570224147) (lf 92487031319405306755432466) (lf 16711950489) (lf 3514795)) (node (lf 50029859676187) (lf 136901614182553) (lf 2007269) (lf 15369175064)) (node (lf 35736342749201) (lf 12953526449) (lf 68727329415221) (lf 123157516910646))) (node (node (lf 10403029131) (lf 102815948431499) (lf 133605361361107) (lf 3277107)) (node (lf 99516339626131) (lf 7852204085) (lf 120960977617050) (lf 3391859)) (node (lf 120409073885339) (lf 846779546229620890) (lf 136905372803273) (lf 15436316700)) (node (lf 88521357598865) (lf 1876181) (lf 9298262528114529304756) (lf 133053390143546))) (node (node (lf 918828892453707914) (lf 15906250925) (lf 7852433429) (lf 3350935)) (node (lf 100615582834835) (lf 1396146674501828630) (lf 123709890977949) (lf 3416479)) (node (lf 103914386186389) (lf 103916399665309) (lf 1639370194458083372) (lf 15436333086)) (node (lf 319523) (lf 598025) (lf 1711436585662906428) (lf 15033172035)))) (node (node (node (node (lf 2617368583) (lf 133055537627226) (lf 2617368583) (lf 2617368583)) (lf 1026919682631073954) (lf 1679437) (lf 3178773)) (node (lf 97316510998665) (lf 106114751733905) (lf 14430150809) (lf 3490135)) (node (lf 84122774184073) (lf 94298575369917379513745432) (lf 15101296800) (lf 138548129792016)) (node (lf 87421577519247) (lf 1581215) (lf 1666395641519685682) (lf 1966243))) (node (node (node (lf 84122371432583) (lf 16912449637) (lf 84122371432583) (lf 84122371432583)) (lf 12416524455) (lf 1622158) (lf 3195173)) (node (lf 14161191059) (lf 133602810945683) (lf 1117015867253227672) (lf 3309923)) (node (lf 32437673615371) (lf 33539064487979) (lf 127558852821190) (lf 136349643374616)) (node (lf 35736342732825) (lf 581699) (lf 136905641320661) (lf 16107618358))) (node (node (lf 11476787339) (lf 1417261) (lf 120410953375891) (lf 3408183)) (node (lf 117110136348821) (lf 16443154611) (lf 53332555817045) (lf 3309941)) (node (lf 120407194820747) (lf 35738222026781) (lf 9150634525732254580904) (lf 138548935098396)) (node (lf 106113677893785) (lf 14430052551) (lf 1693419988130267192) (lf 117660629778496))) (node (node (lf 2080514063) (lf 8707709976289488486540) (lf 1810645) (lf 3506497)) (node (lf 118208171548823) (lf 12282388647) (lf 121510733389981) (lf 83572547584016)) (node (lf 103914386137229) (lf 139100906021021) (lf 16980484301) (lf 138549069316126)) (node (lf 1368227) (lf 13490512009) (lf 139104597409980) (lf 16643981379))))) (node (node (node (node (node (lf 1138823) (lf 15369683030) (lf 1138823) (lf 1138823)) (lf 434217) (lf 1486229663507824650) (lf 3260675)) (node (lf 87420906365063) (lf 352295) (lf 1761367) (lf 3260741)) (node (lf 118208171532423) (lf 35737953558569) (lf 123709890863261) (lf 102264245534736)) (node (lf 8117414157133615939732) (lf 139101174472861) (lf 9298240007367613317292) (lf 12885426211))) (node (node (node (lf 13355786375) (lf 16107962464) (lf 13355786375) (lf 13355786375)) (lf 127005875298439) (lf 7315496973) (lf 3424537)) (node (lf 792721505079361672) (lf 1466419) (lf 14430052505) (lf 3490139)) (node (lf 101715094446217) (lf 136901614297241) (lf 827491) (lf 100065759117336)) (node (lf 18144022470681) (lf 1581121) (lf 134156727894194) (lf 16912449571))) (node (node (node (lf 900812294652502150) (lf 16913318012) (lf 900812294652502150) (lf 900812294652502150)) (lf 15637881001) (lf 63227757764691) (lf 3408169)) (node (lf 14161240211) (lf 8929061901273753084066) (lf 1558296054712647754) (lf 3178861)) (node (lf 87421711769747) (lf 1414162721943142426) (lf 1908841) (lf 102265050841116)) (node (lf 35736342700049) (lf 696393) (lf 139104933028053) (lf 12482797626))) (node (node (lf 7453250302387237781643) (lf 7315234829) (lf 1089988771796639890) (lf 3359035)) (node (lf 47832447000599) (lf 16443154581) (lf 68725718605901) (lf 3449251)) (node (lf 8043618172539944263818) (lf 68723839311925) (lf 15839543498) (lf 105563719991326)) (node (lf 106113677861009) (lf 14430036103) (lf 16712114361) (lf 15436611648)))) (node (node (node (node (lf 1335435) (lf 136353804124246) (lf 1335435) (lf 1335435)) (lf 1482915) (lf 14698520779) (lf 3449251)) (node (lf 10671480967) (lf 1450033) (lf 1540278906820018198) (lf 3342663)) (node (lf 7896026202252887867526) (lf 66524279136297) (lf 9298167940976811344076) (lf 119856431841296)) (node (lf 1302559) (lf 9298023808194401697964) (lf 16175169712) (lf 14362632278))) (node (node (node (lf 11208417415) (lf 1884261) (lf 11208417415) (lf 11208417415)) (lf 3288670247) (lf 15906611405) (lf 3359007)) (node (lf 3422724115) (lf 63225610002451) (lf 16711852185) (lf 3408225)) (node (lf 6789122479188201341064) (lf 106115288604825) (lf 1876195) (lf 117657945423896)) (node (lf 18144022437905) (lf 1441187618644951072) (lf 2007157) (lf 12214362166))) (node (node (node (lf 2885902347) (lf 136355683172466) (lf 2885902347) (lf 2885902347)) (lf 3959791659) (lf 102158438002440724053245970) (lf 3457327)) (node (lf 10182981059645553156114) (lf 4094074931) (lf 121510733439179) (lf 3285391)) (node (lf 120407060603027) (lf 103916399648939) (lf 132506789404841) (lf 119857237147676)) (node (lf 88521357631641) (lf 1876169) (lf 9298276040563618513108) (lf 15369453626))) (node (node (lf 95118293082253) (lf 15906218155) (lf 7852433491) (lf 3506491)) (node (lf 47832447049751) (lf 31339772698647) (lf 123709890978005) (lf 3219847)) (node (lf 85837127663781805736280084) (lf 95509714816837451367415836) (lf 129757540335786) (lf 123155906297886)) (node (lf 8265006124671624773776) (lf 7047028807) (lf 68727329235005) (lf 138551351017536)))) (node (node (node (node (lf 1006706695) (lf 15369715802) (lf 1006706695) (lf 1006706695)) (lf 1482925) (lf 14698504331) (lf 3383707)) (node (lf 97316511015053) (lf 106114751766673) (lf 118211594469526) (lf 3359063)) (node (lf 10330428896601853558792) (lf 66524816023593) (lf 1843297) (lf 16107307024)) (node (lf 1288047087694561294) (lf 9298023808193998979228) (lf 64329148424243) (lf 1884195))) (node (node (node (lf 22541666230281) (lf 16241279077) (lf 22541666230281) (lf 22541666230281)) (lf 7046897705) (lf 13624729743) (lf 3490079)) (node (lf 3422773267) (lf 133602945179827) (lf 16711753881) (lf 3539297)) (node (lf 50031738724379) (lf 7084382990303170461848) (lf 128108608643271) (lf 15436283928)) (node (lf 53328528793617) (lf 12953460897) (lf 68727597867061) (lf 12214640694))) (node (node (lf 11476770955) (lf 12550774955) (lf 120410819158163) (lf 3309875)) (node (lf 117108525670547) (lf 7852236853) (lf 120960977551514) (lf 3424627)) (node (lf 102815008776339) (lf 1548349) (lf 136905372803241) (lf 16107405340)) (node (lf 123705863954585) (lf 125358554317000) (lf 9298276040562678857908) (lf 136351925076026))) (node (node (lf 1171471) (lf 12684992653) (lf 1745107) (lf 3375425)) (node (lf 118207768879251) (lf 1396146674501730326) (lf 139103053766869) (lf 3441021)) (node (lf 121506572230805) (lf 139100906021045) (lf 16980517101) (lf 16107421726)) (node (lf 352291) (lf 7047028745) (lf 1711436585126035516) (lf 1884227)))) (node (node (node (node (lf 4764917767) (lf 136354072559706) (lf 4764917767) (lf 4764917767)) (lf 1368103) (lf 630859) (lf 3227925)) (node (lf 6493974569610265067656) (lf 132504104607913) (lf 15101255881) (lf 3539287)) (node (lf 101715094462613) (lf 136901614297269) (lf 1859683) (lf 85772107743256)) (node (lf 10671579279) (lf 1532087) (lf 1666395090623021106) (lf 16241279011))) (node (node (node (lf 92919001325703) (lf 16913309820) (lf 92919001325703) (lf 92919001325703)) (lf 15637749927) (lf 13557612686) (lf 3227941)) (node (lf 10403111059) (lf 102816619585683) (lf 1117010369560772760) (lf 3342691)) (node (lf 50029859659787) (lf 33539064422427) (lf 127558852821158) (lf 138548666662936)) (node (lf 53328528777241) (lf 614467) (lf 136905641320629) (lf 133053121708086))) (node (node (lf 13624270987) (lf 7315234859) (lf 133605092909203) (lf 3424567)) (node (lf 954862087519248530) (lf 12685090997) (lf 53332555817037) (lf 3252619)) (node (lf 120409073868947) (lf 68723839311931) (lf 9150666052578913616040) (lf 10603487262)) (node (lf 123705863938201) (lf 15503794375) (lf 206716307144760) (lf 119859653066816))) (node (node (lf 2080497675) (lf 3288686631) (lf 2007253) (lf 3522881)) (node (lf 100615582834823) (lf 828762948696850582) (lf 139103053766813) (lf 85771570872336)) (node (lf 121508719730837) (lf 106115557138589) (lf 16980484269) (lf 12214255651)) (node (lf 1400995) (lf 1908937) (lf 139104597278908) (lf 16912449603))))) (node (node (node (node (node (lf 1204359) (lf 15436791894) (lf 1204359) (lf 1204359)) (lf 10773348927599370633250) (lf 14698520779) (lf 3293443)) (node (lf 9731956871) (lf 352271) (lf 188022327492678) (lf 3293509)) (node (lf 118209782145159) (lf 35737953558553) (lf 139103322218653) (lf 105562780467216)) (node (lf 8117414157133615939724) (lf 139100905971869) (lf 132507057856689) (lf 12886237248))) (node (node (node (lf 10134610055) (lf 133055940280416) (lf 10134610055) (lf 10134610055)) (lf 819747502366670982) (lf 14832738507) (lf 3490073)) (node (lf 1204243) (lf 63225610018867) (lf 16711868569) (lf 3539291)) (node (lf 10268876937) (lf 106115288703129) (lf 860261) (lf 102264782405656)) (node (lf 18144022470673) (lf 1441187618913452080) (lf 134156727763122) (lf 16912769148))) (node (node (node (lf 1138699) (lf 16242311282) (lf 1138699) (lf 1138699)) (lf 15637749897) (lf 63228026200147) (lf 3309867)) (node (lf 14161436819) (lf 8929043885775664726162) (lf 1558296054712647706) (lf 3244397)) (node (lf 87421711769739) (lf 12685107379) (lf 1621353596925313064) (lf 105563585773596)) (node (lf 53328528744465) (lf 11953940565911115726914) (lf 139104933028021) (lf 117660227125306))) (node (node (lf 86321394720907) (lf 11879686315) (lf 1089990970819895442) (lf 3391803)) (node (lf 30238650327059) (lf 9002857885867424759956) (lf 68725718605853) (lf 3506553)) (node (lf 8043618171440365453450) (lf 68723839311917) (lf 15839543466) (lf 10603749406)) (node (lf 123705863905425) (lf 15503777927) (lf 16712016057) (lf 16107700288)))) (node (node (node (node (lf 1335443) (lf 138552827412566) (lf 1335443) (lf 1335443)) (lf 1417385) (lf 120410282221707) (lf 3482023)) (node (lf 711647915559436422) (lf 4362477613) (lf 14430134423) (lf 3342667)) (node (lf 7896026205551422750854) (lf 66524279136281) (lf 8265136760400524181660) (lf 123154966773776)) (node (lf 18144022454295) (lf 9298023808194401697948) (lf 16175136944) (lf 14630469667))) (node (node (node (lf 13355901063) (lf 1884389) (lf 13355901063) (lf 13355901063)) (lf 3825606697) (lf 14832738445) (lf 3408159)) (node (lf 1812127763) (lf 92484965266054652776169490) (lf 16711950537) (lf 3440993)) (node (lf 1269787) (lf 136902151184553) (lf 1908965) (lf 119856968712216)) (node (lf 35736342749209) (lf 12953559225) (lf 68727597867123) (lf 117659958689846))) (node (node (node (lf 5033385995) (lf 138554706460786) (lf 5033385995) (lf 5033385995)) (lf 3959775243) (lf 102158438020455122562727954) (lf 3522863)) (node (lf 86321931657363) (lf 7852171315) (lf 120960977617098) (lf 3482023)) (node (lf 102814874558603) (lf 12550824107) (lf 136904835915977) (lf 123155772080156)) (node (lf 88521357631633) (lf 1745101) (lf 9298276040563618513076) (lf 15436562490))) (node (node (lf 112710479126669) (lf 12685025453) (lf 7852499029) (lf 3522875)) (node (lf 47832446984199) (lf 30239992635415) (lf 123709890977997) (lf 3375485)) (node (lf 85837127663781805736280076) (lf 106115557187757) (lf 15168258218) (lf 10604027934)) (node (lf 8265006124671624741008) (lf 4899528713) (lf 1711436585663037532) (lf 14362001475)))) (node (node (node (node (lf 2617319431) (lf 15436824666) (lf 2617319431) (lf 2617319431)) (lf 1876141) (lf 1663115) (lf 3522823)) (node (lf 97316511015049) (lf 132504104607917) (lf 15101255893) (lf 3408215)) (node (lf 10330428900450345598984) (lf 66524816023577) (lf 193520556802080) (lf 133050571571216)) (node (lf 1288046537603203086) (lf 1581243) (lf 1666395641519816786) (lf 1884323))) (node (node (node (lf 40134926082057) (lf 16242221170) (lf 40134926082057) (lf 40134926082057)) (lf 89464347826477860678582280) (lf 1654982) (lf 3522847)) (node (lf 10403094675) (lf 102816485367955) (lf 1117015867253227720) (lf 3162467)) (node (lf 32437673615379) (lf 9150449853405433594024) (lf 128108608413863) (lf 16107372568)) (node (lf 53330676293663) (lf 106115557171377) (lf 112434676543674628493180980) (lf 15369420854))) (node (node (lf 13624254603) (lf 11611234443) (lf 133604958691475) (lf 3326259)) (node (lf 99516339658901) (lf 12416622771) (lf 120410617757850) (lf 3506547)) (node (lf 120407194820755) (lf 35738222026805) (lf 9150666052579048063176) (lf 133051376877596)) (node (lf 123705863954577) (lf 1630279) (lf 2039929) (lf 138550948364346))) (node (node (lf 17043571204107) (lf 15906349229) (lf 14832804051) (lf 3408193)) (node (lf 87421443301511) (lf 1396146124410372118) (lf 121510733455517) (lf 3539325)) (node (lf 103914386186381) (lf 103916399599773) (lf 16175177933) (lf 133051511095326)) (node (lf 417827) (lf 1646791) (lf 139104664527037) (lf 1966147)))) (node (node (node (node (lf 79187223900077411688054791) (lf 138553095848026) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 3691323431) (lf 7315497035) (lf 3277077)) (node (lf 720655664502898824) (lf 132503030800529) (lf 16711950551) (lf 3359067)) (node (lf 10268893333) (lf 136902151184567) (lf 1594329250314862626) (lf 86871619387416)) (node (lf 10671546511) (lf 1532063) (lf 134706483716275) (lf 16241680498))) (node (node (node (lf 92919001391241) (lf 1966310) (lf 92919001391241) (lf 92919001391241)) (lf 12416589993) (lf 6510190609) (lf 3260709)) (node (lf 12013723795) (lf 133602945163411) (lf 1117015867253129368) (lf 3211625)) (node (lf 50031738740763) (lf 1414163272303001642) (lf 1044962122311188646) (lf 86871887822876)) (node (lf 35736342732817) (lf 680003) (lf 139104664576213) (lf 136351656640566))) (node (node (lf 11476885643) (lf 4094042157) (lf 133605361344659) (lf 3506487)) (node (lf 1237015) (lf 16443187381) (lf 68725987057755) (lf 3375481)) (node (lf 120409073868939) (lf 68723570860085) (lf 15906660555) (lf 10940039198)) (node (lf 106113677893777) (lf 13490512007) (lf 206716307046456) (lf 123158187999296))) (node (node (lf 2080497671) (lf 401451) (lf 1745045) (lf 3547567)) (node (lf 118207768879239) (lf 1515577) (lf 139103322218709) (lf 86871082516496)) (node (lf 121508719730829) (lf 139101174472885) (lf 139104396091597) (lf 12215148598)) (node (lf 1466531) (lf 1646729) (lf 139104060407996) (lf 119861129461846))))) (node (node (node (node (node (lf 1335431) (lf 16107880534) (lf 1335431) (lf 1335431)) (lf 1384611) (lf 1679563) (lf 3326211)) (node (lf 10671497359) (lf 319503) (lf 188022327492630) (lf 3342661)) (node (lf 6715326495144419672198) (lf 66524816023607) (lf 139103053717661) (lf 9664225296)) (node (lf 8117414155484147122316) (lf 139100905906333) (lf 16175169768) (lf 1335363))) (node (node (node (lf 11208351879) (lf 136354475212896) (lf 11208351879) (lf 11208351879)) (lf 1035927981061849222) (lf 15906480331) (lf 3522841)) (node (lf 1543675923) (lf 63225878454323) (lf 16711950549) (lf 3318163)) (node (lf 12416393365) (lf 136902151184565) (lf 893029) (lf 105563317338136)) (node (lf 35736342749213) (lf 1441187618913452064) (lf 1099011914909499570) (lf 102266795671606))) (node (node (node (lf 1812062219) (lf 16644964472) (lf 1812062219) (lf 1812062219)) (lf 8560118009301034123400) (lf 63228026216531) (lf 3359023)) (node (lf 7748434236364146507923) (lf 1482805) (lf 1558296054712582170) (lf 3309933)) (node (lf 120407194837147) (lf 12685107371) (lf 136905372803303) (lf 10469531676)) (node (lf 53330676293657) (lf 1679561) (lf 136905641074869) (lf 119859250413626))) (node (node (lf 112709673787531) (lf 12684992683) (lf 1089990970954113170) (lf 3440955)) (node (lf 47830836371475) (lf 1499191) (lf 68725987057741) (lf 3539321)) (node (lf 8043618172539877081226) (lf 68723839311901) (lf 129757540335786) (lf 117658348077086)) (node (lf 123708011454617) (lf 1035945575462789254) (lf 136905574121656) (lf 133053792796736)))) (node (node (node (node (lf 89070240874630) (lf 123159932829786) (lf 89070240874630) (lf 89070240874630)) (lf 1482921) (lf 13758980235) (lf 3514795)) (node (lf 1187857) (lf 4362477609) (lf 14430036119) (lf 3162451)) (node (lf 1253401) (lf 66524816023605) (lf 9298154428528259072156) (lf 15369109520)) (node (lf 1288047087694594070) (lf 9298023808194401632412) (lf 132506990739632) (lf 14631067738))) (node (node (node (lf 13356032135) (lf 1966181) (lf 13356032135) (lf 13356032135)) (lf 7046832169) (lf 15906480269) (lf 3440927)) (node (lf 3422740499) (lf 92487031301390908245950482) (lf 15101141145) (lf 3490145)) (node (lf 32437673631771) (lf 136902151184537) (lf 1941733) (lf 123155503644696)) (node (lf 53328528793625) (lf 12953559217) (lf 66528306159701) (lf 119858981978166))) (node (node (node (lf 9597722763) (lf 138555109113976) (lf 9597722763) (lf 9597722763)) (lf 10994520700901422022666) (lf 118211795902611) (lf 3162419)) (node (lf 117108257235091) (lf 4094107701) (lf 990912328639266970) (lf 3359091)) (node (lf 120407060603019) (lf 12550758555) (lf 136904835915945) (lf 15369207836)) (node (lf 123705863954589) (lf 1876173) (lf 9150688575524852891828) (lf 16107651130))) (node (node (lf 918828891648401546) (lf 11879686285) (lf 6241820693) (lf 3277117)) (node (lf 87421443301523) (lf 1396146674501828646) (lf 139103322218715) (lf 3391869)) (node (lf 86322065875085) (lf 106115557187741) (lf 1941613) (lf 15369224222)) (node (lf 1335331) (lf 860233) (lf 1711436585663037500) (lf 14630469699)))) (node (node (node (node (lf 1543626759) (lf 16107913306) (lf 1543626759) (lf 1543626759)) (lf 1876149) (lf 14698504331) (lf 3293449)) (node (lf 97317584773263) (lf 132503030833297) (lf 16711868629) (lf 3424599)) (node (lf 10330428900450345582600) (lf 66524279021593) (lf 15101304993) (lf 136349106503696)) (node (lf 10805829775) (lf 1581239) (lf 1666395641519816754) (lf 1966115))) (node (node (node (lf 9740205152083657228297) (lf 16644874360) (lf 9740205152083657228297) (lf 9740205152083657228297)) (lf 11879653543) (lf 1654926) (lf 3178789)) (node (lf 12013707411) (lf 133603213615283) (lf 1008923978503880856) (lf 3260771)) (node (lf 50029859659795) (lf 1531963) (lf 127008828350631) (lf 133051108442136)) (node (lf 18143888220177) (lf 869298094524989600) (lf 139104933028083) (lf 15436529718))) (node (node (lf 10403045515) (lf 837764100167843978) (lf 133605361377491) (lf 3359031)) (node (lf 117108525703317) (lf 12685058227) (lf 1810525) (lf 3539315)) (node (lf 102815008776331) (lf 35738222026797) (lf 8855486620552901755048) (lf 136349911810076)) (node (lf 88521223381137) (lf 1468213065706651654) (lf 206716307144808) (lf 12885450816))) (node (node (lf 17043571204103) (lf 15906218125) (lf 16443416787) (lf 3440961)) (node (lf 100615985504407) (lf 12416639155) (lf 139103053766861) (lf 3383707)) (node (lf 121506572230797) (lf 139100906021037) (lf 16175177901) (lf 136350046027806)) (node (lf 811043) (lf 15638012103) (lf 139104597410012) (lf 16241279043)))) (node (node (node (node (lf 9597689991) (lf 15369764960) (lf 9597689991) (lf 9597689991)) (lf 3691307015) (lf 761933) (lf 3326229)) (node (lf 792721505079378060) (lf 132504104607889) (lf 15101255833) (lf 3391835)) (node (lf 10805780631) (lf 101717107875993) (lf 16309346531) (lf 10200834072)) (node (lf 720663361889681550) (lf 1499295) (lf 133605898215603) (lf 16643981347))) (node (node (node (lf 110511187435657) (lf 16242229362) (lf 110511187435657) (lf 110511187435657)) (lf 11879653513) (lf 6510157841) (lf 3309861)) (node (lf 14161207443) (lf 133603213598867) (lf 1794139) (lf 3309929)) (node (lf 50031738707987) (lf 1414163272303001626) (lf 127558852591782) (lf 10940022812)) (node (lf 53328528777233) (lf 811075) (lf 139104664576181) (lf 138550679928886))) (node (node (lf 13624369291) (lf 7315267629) (lf 1089990970954121427) (lf 3522871)) (node (lf 30238650343447) (lf 12685058197) (lf 53332555816989) (lf 3408249)) (node (lf 6862900449933387776138) (lf 68723570860077) (lf 15906660523) (lf 100066161770526)) (node (lf 123705863938193) (lf 127008023060679) (lf 16712114409) (lf 12885729344))) (node (node (lf 87420906365067) (lf 401447) (lf 16443482325) (lf 3178821)) (node (lf 118208171532435) (lf 35737953558581) (lf 123709890928797) (lf 10939924496)) (node (lf 6936696433977169445004) (lf 106115557073053) (lf 139104396091565) (lf 12482723875)) (node (lf 1859747) (lf 15638012041) (lf 3162371) (lf 123159664394326))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19cc428c6f70c55 0x192242ac18f10a7 0x16421b46498dc6 0x216609e818e90af) (w 0x19ea42dc0590119 0x21761d5867b8c22 0x18cc1d5860f0cf1 0x218637186e090bf)) (q (w 0x21962ec88638cee 0x4f43e448678756 0x21ae28f853890d3 0x191a436c4a307a5) (w 0x214436e46478dee 0x1b8c356486f8326 0x1f32439c6e110e3 0x1aa243ac815027a))) (q (q (w 0x1bdc36e487790a2 0x182c37085da90f3 0x198e37b866290f7 0x133243cc8790cad) (w 0xf5421a487d8822 0x22061f0843490ff 0xf4a441c23b0ab5 0x183c37248858812)) (q (w 0x222602b8436910f 0x10da445c41309a6 0x184431a488d880e 0x223e04284388c6b) (w 0x1d4a448c0270871 0x18c2449c81709be 0x2162366c64b0d9a 0xd643a9489581d6)))) (q (q (q (w 0x22661ea8438912f 0x64244dc0870871 0x6c4386489d827a 0xafc007489f836a) (w 0x1ba432748a183fa 0x228e18382ee8c9f 0x14d61fb85350ab1 0x64a452c35b0749)) (q (w 0xb02453c1af01be 0x9ac2fc48a985aa 0x198c33948ab84ce 0x1faa457c33d115b) (w 0x22c63ed87dd09de 0x186a459c5730b0d 0x79c28c461b8db6 0x22de2db85a4916b))) (q (q (w 0x22e61d488530325 0x22ee3f5836f0fa9 0x22ec1c183790f81 0x1bbc37886aa9177) (w 0x22fe3c5800e917b 0x1aba309c6130dd9 0x230633c86af8d62 0xbcc461c60b0cb5)) (q (w 0x18ae309862a918b 0x231e37786f10ce9 0x1bdc34e48c98752 0x19aa465c6a90d3b) (w 0x1bc433248cd8c1e 0x1a8a467c62d0ccb 0x1e3c00748cd919a 0x234634e86ec8f1f))))) (q (q (q (q (w 0x3a469c7a5001d 0x1e4400747858f0a 0x1e063c0800e8f23 0x12a41e985010a31) (w 0x13f41e948d5895e 0x101426948d78a02 0x126443648d989ee 0x1836306864a90db)) (q (w 0x5860b1800902c1 0x176a0b1c6f70cad 0x218c2ed464b910e 0x221e0b186728caf) (w 0x183c32e48db85e6 0x237e31982f311bb 0x238629785310bed 0x18bc471c6e30d2d))) (q (q (w 0x1a4a473c48911cb 0x23a636e86938dee 0xbd2475c8c30c5d 0x3a476c63311ba) (w 0x1844326477d8efa 0x192e32586988c9b 0x1f643d683071015 0x23c627b83d291df)) (q (w 0x18ca377c6f10ddd 0xc1c413460f8c1e 0x862319c7b10fba 0xf123c5c8030f16) (w 0x14c42fc48f38cfe 0x1e9410c48f58a5e 0x182432047a59076 0x104c2694609840a)))) (q (q (q (w 0x23de46083a88c83 0x196247cc0890f09 0xbd419f88fb8cca 0x23fe28f856491fb) (w 0x1a7a480c155001d 0x241634a89038de2 0x151c4244907898a 0xf8421c49099086)) (q (w 0x24361ec84389217 0x243e40385471009 0x196a488c57d0b15 0x5ec06d46498c92) (w 0x2320bdc2df0902 0xb7e21c843500b6 0x146421a842507a5 0x244e47381928cb7))) (q (q (w 0x1d6248ac4471029 0x1f4248bc35b06b2 0x64a48cc75506b2 0x8ec2c6491b90be) (w 0x14c42f3491d846e 0xfec2c6491f8a5a 0x20a4272880e9243 0x9d42b449238e9a)) (q (w 0xf9421c492584ce 0x24a62a1858c924f 0x1b4a495c2910755 0x24b633386d38dc6) (w 0x162a37bc6f70d9d 0xf8c21c492f8ade 0x83410983349263 0x24d611e82a09267)))))) (q (q (q (q (q (w 0x17c449bc8c7074d 0x24ee37886589273 0x184c367493d8da2 0x17c430586f28c27) (w 0xb421c460b8dc2 0x17b437786de8d9f 0x192417746e18bb2 0x24fe37485fe8c93)) (q (w 0x250610280010c6e 0x176a4a1c5430bb1 0x16b43bb45af8b5e 0x1b4637886d0928b) (w 0x162a4a3c6f70db9 0x15bc2c349498516 0x1061fe80409297 0x24a2c9450ef1))) (q (q (w 0x10da2ffc6010bfe 0x16b42cc46018826 0x253e0aa8790929b 0x1ce2288c4750a21) (w 0xd024a8c305060e 0x18443364953915a 0x19b62b785f28c23 0x14824aac30d0bb5)) (q (w 0x1bb2290c1ff0a56 0x17c2b649578cc6 0x104421d405d80ba 0x256e208843692b3) (w 0x257602c805b0ad9 0x15924afc3070755 0xd4c2fd49618ae6 0x15cc2fb49638b56)))) (q (q (q (w 0x259e183876292cb 0x23c24b4c2a90b35 0xf6421a44f389e6 0x23ee47d833c91e3) (w 0x25ae2fe82e10bed 0x26a4b6c2a9067d 0xf6c21c496f8532 0x25ce2a4858692e3)) (q (w 0x17f24bac28b0b19 0x1ba4347497788fe 0x2406480881a8d1f 0x14f24bcc41109a9) (w 0xa44389497b8a86 0x25fe18687e892fb 0xf4a4c0c45709a9 0x13b4266498389da))) (q (q (w 0x261e1b08744930b 0x23e24c4c47907a5 0x9042ac48f98116 0xf4a4c5c5870b16) (w 0xf4a4c6c47b07fa 0x124a24ac4950936 0x73c28c498f87c6 0xf4c23c84d09323)) (q (w 0x265625683d29327 0x1a7a4cbc3f507a5 0x1094268493b9276 0x13ae27589829333) (w 0x19fa390c721001d 0x19fe1e28001127e 0x17f2103c207001d 0x11ec2fb493f86a6))))) (q (q (q (q (w 0x266e23984cc9307 0x1d224cec611067d 0x14524cfc7fd0266 0x17c21d48f791ee) (w 0x16824d0c089033e 0x114426889a388fe 0x269e2088434934b 0x14524d4c3f50925)) (q (w 0x26b60c789ab90ee 0x63a4ccc99909a9 0x14dc29049af81c2 0x26c6378862c8a6f) (w 0x16820f4c1e90a31 0x23ac0c949b38a3e 0xd9c1d349b585e2 0x26e632b83a6936f))) (q (q (w 0x10a4ddc29b0b11 0x1632011c02307f2 0x26c434f49bd8a8e 0x4f426388590d3f) (w 0x12bc25483d29363 0x24a61458928937f 0x270618a83ab0bba 0x63a4cac4a71329)) (q (w 0x69438d49c3825e 0x7c02149c58df2 0x124a00fc0a3013e 0x137426349c787c2) (w 0x10e401382de9393 0x222602f88889397 0x273626288cb0a29 0x100c30386710d19)))) (q (q (q (w 0x15e42b149cf8002 0x237434c49d1880e 0xbc24e9c2f111bb 0x27560c788eb91d6) (w 0x1a5e34b88710a29 0x121c438c8e50325 0x3ac473818e93af 0x8842a5853a91cf)) (q (w 0x1a1e34383c493b3 0x17ca4edc0390255 0x20421b49dd918e 0x1a66358869893bf) (w 0x2786359867b136d 0x10d232fc67d0cbd 0x26724f1c4370052 0xd8419f499d827a))) (q (q (w 0x279e0d0851893cb 0x27a621a89e307cd 0x1b624f5c0eb031d 0xf142da86850d4e) (w 0x27be471848693db 0x88429d49f18d5a 0xacc2d149f38a9e 0x11cc23049f58b76)) (q (w 0x27e61f2854093ef 0x220e29c88830a81 0x22461f288910a81 0x15a24fdc8570ad1) (w 0x27a24fec2490802 0x28061e989ff880e 0x131a4c2c40b1309 0x1a141e24a03827a))))))) (q (q (q (q (q (q (w 0x16a416c85d28d0b 0x9942c54a058b42 0x28262a18586940f 0x15a2351c6b10d45) (w 0x278428a4a07940e 0x27ee20a89fa93c3 0x282e2de84fd0bed 0x17da506c4790a31)) (q (w 0x99c12b4a0f91ae 0x101c1e94a118696 0x28562a185d69427 0x161a50bc9570be1) (w 0x7e41124a198a8e 0x89e0fc8226844b 0x173a2e5c5310b95 0x14c42e845cf8a62))) (q (q (w 0xb160fe82c48ba3 0x14d212bc1fb04ad 0x14c42e645358a5a 0xb0e0fe82c28b9b) (w 0x174a160c1fd0581 0x14b42aa45d38a62 0x155e29685568aab 0x160a2adc52d0ab5)) (q (w 0x14b42ac45838a5e 0x22a60fe88a88ab3 0x28424c6c5311319 0x14942a24a1183fa) (w 0x16d629485b48a8b 0x93a201c3bb0805 0x7d415841f383e6 0xabe0fa82ae849f)))) (q (q (q (w 0x15c2156c1f50559 0xef422642b18a4e 0x112e1de844a889b 0x14721ebc3b907ad) (w 0x1e84480451d83ee 0x24061dd89ce8ae3 0x2302c6050001 0x180c00046078c0e)) (q (w 0x7630a801c8003 0x812301c6370409 0x18ec10246158c72 0x18e631e82048c6f) (w 0x8d2102c63f0409 0x1a041e242358c86 0xf1634183c48c77 0x188a314c6f10c51))) (q (q (w 0x1ac431246238dc6 0x189e33e86268c4b 0x1ad200ec67d0039 0x1bac30a463d8dd2) (w 0x18ee375863a8c2b 0x1ada31bc6db0c6d 0x1b2c000463f8d96 0x18e636586388003)) (q (w 0x185a1e2c6cb0789 0x1a9c30246178d4e 0x190e35386848c0b 0x195230fc6710c3d) (w 0x19c430346558ce2 0x7e60fc800e8c0f 0x3a105c20b001d 0x7bc00741ff83fe))))) (q (q (q (q (w 0x7ee0fd800e83df 0x3a0fec1fd001d 0x1e1c00742098412 0x19f63ae800e8ce3) (w 0x3a340c795001d 0x1e6400746838f3a 0x1a9e39f800e8d0b 0x3a358c7a1001d)) (q (w 0x1c10c400f8dfe 0x2e0058218800f 0x1472006c00d0431 0x14d210cc523077e) (w 0x4cc4f2451d8476 0x2c00381fc8a6b 0x1ade28185188d6b 0x168a365c359074d))) (q (q (w 0x283a36dc461018a 0xc541d546e38afa 0x1bae2be898a8dd3 0x642378c67b0751) (w 0x181432946ff8d3e 0x176c47484868e7f 0x1e1e097833e8ebb 0x197c178479586b2)) (q (w 0x1e7609889ea8f33 0x16a23d0c4751345 0x132223bc5a308ee 0xc541d348e9920a) (w 0x11044e349a386b6 0x27964ee83a8939f 0x1462507c6070d75 0x28762818a1b83be)))) (q (q (q (w 0x18ae2f9862b0321 0x150c1d588630bb9 0x287e2c585870516 0x16342b7828b13c9) (w 0x18ba4f2c5470b0e 0x15bc2f649ef93de 0x288e46884c49443 0x3842628905090d)) (q (w 0x38c3ae4a25888e 0x24be49785f28ebb 0xd840998a230be1 0x14d42c984c49447) (w 0x214c1d34a278be2 0x28ae2bb858a9453 0x13941b388c90be1 0xde42fd48c98b5a))) (q (q (w 0x28be1358582945b 0x3844f74a318ada 0x28ce071848693df 0x176a3aec30d0eb9) (w 0x190c35f460b8c16 0x185435e85448d7f 0x283e50782188d7b 0x28d617885930bb5)) (q (w 0x214443086731381 0x11cc43e49c18c5e 0x288e2728a22946f 0x289a51cc12d13d5) (w 0x1312513c4e50266 0x17f251dc13109ca 0xb842e74a3d85c2 0x290636986a0947f)))))) (q (q (q (q (q (w 0x175a521c0290925 0x28fc2fe4a099412 0x10942b14a3f8bee 0x291e0e088f6948b) (w 0xf4a524c2330a89 0x17f4525c5070a12 0x293e2998586949b 0x294626184010ac6)) (q (w 0x17f2529c51b0b35 0x295e2c58a5584da 0x28fc4c1c4791305 0x296e0e383a694b3) (w 0x17b42f882610561 0x297e36282b094bb 0x252a530c5490a71 0x252e2eb85ed0a86))) (q (q (w 0x298e09886ff098d 0x161a532c2190b2d 0xa7c2c64a6787ee 0x281628f8a0494d3) (w 0x168a535c51f0ac5 0x16b45044a6d8b7e 0x1224058844c94df 0x29242ed4a71890a)) (q (w 0x102c2b14a498bae 0xdec0054a738aea 0x29de14f83b694eb 0x145253cc57314cd) (w 0x230428a4a7b917a 0x190c3638a5c94fb 0x2a06133825694ff 0x14ea541c03d048d)))) (q (q (q (w 0x1452542c54107ee 0xd6452349f193e2 0x2a262a18a68950f 0x118a545c3fb1165) (w 0x2614546c4d30186 0x26161e684ed0816 0x252a510ca210b0d 0x28fa4a5c6ef10c2)) (q (w 0x15cc50f4a8f8afa 0x2a4e124833c9523 0x2a5627c84f507a5 0x158c2b6842b145d) (w 0x2a5e2b98a18945f 0x89254cc29f0b15 0x15f42fb402f805e 0x14ec01785389537))) (q (q (w 0x2a762ae8586805f 0x158a54fc5750b0d 0x15441e94aa18aea 0x128424b83d29547) (w 0x2a9e2a68538954b 0x2aa625984ab07a5 0x17f2546ca8d0999 0xe9a492c57b124a)) (q (w 0x52c2684aab86b6 0x2abe1ad83a8955b 0x1632558c3830bf9 0xe1c2fe4ab3847a) (w 0xa8255bc57b156b 0xd6c47b4ab984ca 0x2af61ad89e49577 0x288255fc0df031d))))) (q (q (q (q (w 0x26a510c4dd0dda 0x15fc2fc4ac180d6 0x1b6e36d85a09587 0x21fa562c4070869) (w 0xd845134ac78802 0x121456384c2944f 0x2a32564c6930d3a 0xf4a565c87d08e6)) (q (w 0x12ac2c38acd8aea 0xf8429c4acf8966 0x10d41fa89e895a3 0x220256ac41115a7) (w 0xf041eb4405880a 0x2b430389010d16 0x130c262801b009a 0x10d2026c487090a))) (q (q (w 0x9ac12b40ad882a 0x2b5e2b0858a8d17 0x17e256cc0810875 0xa5c2c54adb8af6) (w 0x2b7e1f089a695bb 0xf5a570ca9509a5 0xf5e24384850036 0x28fe1e98579147d)) (q (w 0x2882026c4470099 0x252c3564a15942a 0x15b24a5c5150d56 0x2b8e20a8a2190ae) (w 0x15cc54589830969 0x285636e8a1495cb 0x10d251bc479146d 0x101c5504ae787b6)))) (q (q (q (w 0x33e06780c69543 0x1452574c5ad0be1 0x18ec344487390e6 0x1a261e4850c8c77) (w 0x2b22575c0eb0325 0x1cc21c4ac9888e 0x2bbe212898895db 0x10da441c3fb1105)) (q (w 0x16e42d04af1882a 0x11740ad84d495e7 0x2204213858695eb 0xf1c4ff4af78a8e) (w 0x2a2c4c183d293ff 0xf3425a4af98ae6 0xb5c1604afb878e 0x26ee2a589ba95fb))) (q (q (w 0x4f4263869f0329 0x2c062b9858a95ff 0x1aa4349869d0099 0x106c4804b038a2a) (w 0x51c20884d28837 0x27e611189f8960b 0x2ab2583c40113c5 0xf9429f4aad88ba)) (q (w 0x11cc2324b098446 0x30c05d89c69617 0x2c3e0eb8182961b 0x158c2b2841504ad) (w 0x220e44185389623 0x1b52589c6dd0bad 0xf345474b158d32 0x2a9e1ed8aa6951f)))))))) (q (q (q (q (q (q (q (w 0x179a58bc2370449 0x10e258cc54f0642 0x111c24343dd87ba 0x2c760a1819e9637) (w 0x26e258fc4470909 0x111c4eb49b98b5a 0x111c3ae4b2181c2 0x2c961bd817e9647)) (q (w 0x2c9e26189050915 0x269a594c8cd0681 0xf6c4d34b2b87ea 0x28fe46b8a3e965b) (w 0x2cbe2c385471401 0x2cc628c84ad11ad 0x161a599c0df1369 0x174259ac3d30856))) (q (q (w 0x2cde2f385d188f6 0x131259cc51f0b45 0x2fc0fc4b3b8266 0x137455d402b8056) (w 0x278627489e09577 0x1ef259ec4011101 0x147c2b64b3f862a 0x2d0e4ee8aae9683)) (q (w 0x2d1609a81390c0d 0x2d1e1878363074d 0xd8c1d382d10be1 0xa34147860285a3) (w 0xd6c4a98aae9693 0x4dc09d86049697 0x140c27f83d2826f 0x2d3626f8a8689ff)))) (q (q (q (w 0x2d3e146828f0409 0x1ed4006800b0ef9 0x138c270863a96a3 0x1a74349804d07ae) (w 0x16b42ca404d888e 0x13860138b1687af 0x14fc270858d0f71 0xfd41fd84390f6e)) (q (w 0x16b426e894a89c7 0x252e26f89cc8c77 0x259258bc00716a1 0x151c2ef8521148a) (w 0x2916459857315f2 0x2d462c385470f6d 0x7143af80870e01 0x2b243548515035e))) (q (q (w 0x1c8c3d684dd0872 0x26545548aa50f62 0x29143df8b510aea 0x28525a8c7bb0f6a) (w 0x1ea2026c5ad009a 0x7140e3870114d2 0x1343d6886d0e46 0x21842eb854307de)) (q (w 0x137431d85ed0de6 0x1ecc3bd87ab0f6a 0x2b24376404d8b5a 0x2bb4590463b8bda) (w 0x13943a081cf0ebe 0x1c8c3d681a10c76 0x1ec44df84950a32 0x1efc23c85ad009a))))) (q (q (q (q (w 0x15bc2ba857307a6 0x18ee3dd84e30f6a 0x1ec43a089910ebd 0x135c26e84e50276) (w 0x100430284c30992 0x86405785630d72 0x16542cc801b0a36 0x1eac2238b1f090e)) (q (w 0x1ba43d4401b8ef6 0x127c0f081a10e46 0x13943d887410a32 0x44a374c4d709ba) (w 0x289c18b80350196 0x29fc156863701ba 0x112422282cb0926 0x8642ca85970882))) (q (q (w 0x1b1431e864f0c36 0x10643918a5d0d86 0x1eac3da8495093e 0x17b413087b30ef6) (w 0x1ea201ac5ad0be2 0x10fc1ad8701053e 0x11141658a7f055a 0x8642ca85970892)) (q (w 0x2974361863d0c9e 0x17c401a87b10842 0x6c3d686e90bda 0x1a4c34e86f70dde) (w 0x1b7c33d86270c22 0x16b42eb86e70dba 0x150c3dd87b30f56 0x18ec2c5828b0b0e)))) (q (q (q (w 0x10d200dcb510f7a 0x1efc57c8a8f084a 0x6e3da8b510036 0x6e00d89a70f5d) (w 0xd623d84730b41 0x147c01a8aa107a5 0x138c3da801b0f6e 0x2c84391401b8f72)) (q (w 0xb2e28f80348227 0xc5e58f844711d1 0x1ef40d084ab0225 0x16543a085ad0302) (w 0x1a5448186d11476 0x28dc3d78b1f088e 0xf4c3df847908fa 0x147c2ba85730f76))) (q (q (w 0x1ed457185690a36 0x1cc20a83d509c6 0x2243af804f00ae 0x1edc1f087ad15e2) (w 0x2a3a089c7b90036 0x13743df8af9148a 0x1ed43dd8b0309ae 0x44a210c77b0f56)) (q (w 0x1ea2089c41510ae 0x6843de87231346 0x146425384a903c2 0x15d4527444588f2) (w 0x111c48344499542 0x11243dc447d963e 0x1ef2224c01b0f6e 0x186e3da899514de)))))) (q (q (q (q (q (w 0x186c3d884dd14a1 0x1a5448184470f72 0x1ebc58f86930dba 0x1efc00d83d5146e) (w 0x138c22483d31306 0x1eec3db861b8f6a 0x1c8c0d784208c77 0x108625384ab0f62)) (q (w 0x1aec22286550559 0x176c3d882190592 0x16b402685990b2a 0x1df405284210f7a) (w 0x19ec08987b707ca 0x1a4c36e86d10d36 0x28ec3a0863b0ade 0x2c7c34a8903088e))) (q (q (w 0x6c1ea87bb0f5a 0x11241e98a370f5e 0x1363dc87b509c6 0x1343df8af90f71) (w 0x1eda026c7b50892 0x6c026811387c2 0x44e089801a809b 0x16b43d889950f79)) (q (w 0x15bc2f985ef09ba 0x1e9c3d4835b0c36 0x2be43df839d0732 0x1a5437787b70f72) (w 0x1d7c08987ad163e 0x6c1ea87bb009a 0x11241e98a370f5e 0x1eda00dc7b509c6)))) (q (q (q (w 0x11241e9801b0596 0x14da00dc4e30f6a 0x1044565404d8b22 0x134c06184cc8227) (w 0x11161c285fa8843 0x1cc224c0e11225 0x186e54f899489c7 0x130a31dc35b1371)) (q (w 0x121232ac5151196 0x12f2361c4c9120a 0x2c5a25cc4b90792 0x28744df44bd8f6a) (w 0x3440a481828d8b 0x61405a818881a3 0x9141ff801e816b 0x147c518401f8146))) (q (q (w 0xfec1e9424594d6 0xadc2dd85a287ff 0x1ba6136858a8dbf 0x6040c1827300dd) (w 0x1df609881908e03 0x23643dac3db07a5 0x23660df873c9197 0x165a447c3e3111d)) (q (w 0x254c1d448e98552 0x254e46d83aa9227 0xb024d1c0bd03f9 0x28562d485a105b2) (w 0x16a2518c4570b51 0x291622b85a105b2 0x115c52282c10b51 0x264e4cc8992948b))))) (q (q (q (q (w 0x8924a9c30512a5 0x266629c85410476 0xea2527c145033d 0x263a528c359037a) (w 0x5644a74a5d88e6 0x29be0458926929f 0x158a4c9c9a91325 0x14fa345c56d0d16)) (q (w 0x3fc3904a7f87f6 0xf842a04acb8e56 0x2c861f08998962f 0x16625a8c92d0b31) (w 0x15bc2b44b538552 0x247c41b4b558802 0x2d6615482ee96af 0x14ac2968ad11059))) (q (q (w 0xefc291894096b7 0x19cc0b182ee8a47 0x9ee13d833c96bb 0x2d7e01380290a81) (w 0x1a2a2aac3fb0aa9 0xa445574b618866 0xc004810a96c7 0x118e23a846296cb)) (q (w 0x179a5b3c5470a75 0xbc11c8b6988f6 0x1adc4df4b6b8a76 0x29fe1ed8a7e96db) (w 0xf9a5b7c3f707cd 0x15442c34b7187ea 0x132c55286da96e7 0x15942b685fb0a5e)))) (q (q (q (w 0x16842d1834d068a 0xffc2f34b758b6e 0xffe16088a9042e 0x168c2d080c516ea) (w 0xd2c1604b758b6e 0x17e421282d70ad6 0x2dd21a5c5790bee 0x1684062834b006a)) (q (w 0x160a1a5c5b70b46 0xccc106823d0b1a 0x2aa41e983fb0bce 0x1b7c1ca85650a5e) (w 0x3141a583ff069a 0xcce01a85a30b42 0xffe2b284270ad9 0x2b8c06289e303f5))) (q (q (w 0x95a2b5c3ff084e 0x84c2b58563081e 0xccc1ff834d0582 0x3162d185a1018a) (w 0x28a199c0eb090d 0x6cc382440f80da 0x1d4a2b5c7dd0ec6 0x2dd63e78773025e)) (q (w 0x246a5bbc4e90a29 0x15dc2b24b7981be 0x2c003868296f7 0x1c3c04b7d906a) (w 0x1e0600687cb0016 0x1dbc003800b0cf9 0x1e125bfc76f001a 0x1f84003800b001a))))))) (q (q (q (q (q (q (w 0x21ce43985da9703 0x15025c1c3e50061 0x147c29d4b858a3e 0x173e4bb85ce970f) (w 0x17324bbc57b0ac9 0x137c3ac45cd8b9e 0x137c3a145cf89ba 0x15cc2c44b898f92)) (q (w 0x17862f0858e9717 0x173c3a584e91039 0x2e362d688188b9f 0x2c6a5c7c5b70bf1) (w 0x146c2a046978d2e 0x2e4e01e80a09723 0xf261e383c90a1d 0x14622e7c5cf1245))) (q (q (w 0x2d741d243c98792 0x2d760a784d29247 0x28f62b98a3d12c9 0x17e25cac5470b11) (w 0x15cc5cbc5c506e6 0x2e6e2a98ab29733 0x1d8a5cec5531165 0x2e745bf4b9f872a)) (q (w 0x15cc2fc4b999732 0x1dbc3718994973b 0x2e862ef89648dc7 0xdf43b189491699) (w 0x1cf41e9857d0bf2 0x13cc52584790ed2 0x2dfc371876b1742 0x1dbc2a985510bbe)))) (q (q (q (w 0x1b8e4598b990ec2 0x156a5a6c28b10b9 0x17962f2824307f6 0x21aa5ccc4dd0ed1) (w 0x1a2a5d0c3fb07ea 0x2a843b94ba38012 0x147c3b782cb07a6 0xb2c1e94ba587b6)) (q (w 0x2ea62c68772974f 0x2eae2d182b30189 0x15d45d6c54907a5 0x156c1e38244975f) (w 0x16ec5d8c5bf175e 0x2dfc15985a308ee 0x18412a8a6b1332 0x150411d876f0006))) (q (q (w 0x9565d2886b0a3e 0x95a36fc6df04ad 0x2ec25d9c5a3056e 0x2dfc36f8bb30b82) (w 0x8ec3b7826b0ac2 0x2e94435851f0a82 0xe6c12b46df84aa 0x2ece44889989763)) (q (w 0x2e9412a82131762 0x21842eb42558a3e 0x9942c58772976b 0x8ec36f825516fe) (w 0x2e94435851f0a82 0x1dcc1658bae84ab 0x15945d2886b0ede 0xe3a12ac51f04aa))))) (q (q (q (q (w 0x2c9a1c6c38d0426 0x9d42c5438f888e 0x2e9630985ee8dbf 0x2ede1bf837b16fd) (w 0x17f4028842f00dd 0x2dfa5dcc1830312 0x1dd25ddc29b052a 0x2c542cd4bbd84aa)) (q (w 0x163258ac4471636 0x68c55f4bbf8aa6 0x1bf40e4876a957f 0x15e42fe489f913e) (w 0x2f0e02a80709783 0x26fa5e2c4f10a31 0x16ac1724bc78a06 0xcfc2f880c90546))) (q (q (w 0x18a433286ef02d6 0x135c28a40c986c2 0x2f261fa843882d7 0x13aa5e5c5c907a5) (w 0x75428c4bcd8936 0x15661fd8558979f 0x15aa5e8c3970035 0xdc4068456b913e)) (q (w 0x1ad600686b481a3 0x2eba291c1f70a45 0x85c554489f8a5e 0x20a40d48758975f) (w 0x1e063e5878097a7 0x2f5623b85d30b45 0x192a521c0251485 0x2f5e58f864b8b5a)))) (q (q (q (w 0x2f66296852f0b11 0x156a5edc1bb0e89 0xc625eec53b150a 0x146218cc6150cc2) (w 0x99412b461595de 0x198647f8a6b00c2 0x179a1eec08b07b9 0xd8457442e185c2)) (q (w 0x2c00686b097bf 0x1ffa5f0c837000e 0x20325f1c80f1636 0x278a5f2c8090b5a) (w 0x15fc2c54be78822 0x28ec46885f097d3 0x15fc2e68ac291a3 0x2fb6281849497d7))) (q (q (w 0x20dc41a85ad1075 0x234c2d68b7c906f 0x1c005800d0d62 0x340ff4837906e) (w 0x20ee29580070016 0x21125f7c00d03f1 0x19ba5f8c8490b5a 0x54426946398c72)) (q (w 0x2fce02b867c8cdf 0x2fd624983f51311 0x2fca4bdc3d512f5 0x184c5744bf3804a) (w 0x2fe614d858c97ef 0xa6c5fdc54b0b19 0x27a620889e897fb 0xbc25ffc32d0bcd)))))) (q (q (q (q (q (w 0x2e942cb4c018552 0x2ffc193883a974b 0x2dac4cb4bff8bce 0x231c5744b6b8a8e) (w 0x40c56548c78752 0x343904acb8906 0x1cc400387310016 0x11045a883428e43)) (q (w 0x133626984cd025a 0x2d46006800703f5 0xf4a601c29b177d 0x2622602c5c31222) (w 0x30142fc85fb0afa 0x17545ab858d0aa2 0x17e42c285e6980b 0x3026097874a980f))) (q (q (w 0x3012605c191113a 0x151c0174c07980e 0x1c0fd8960981b 0x303e41d800d0016) (w 0x300c60385310b8a 0x303a2e2cc05052a 0xdf41c085d516ae 0x14bc2c34b578b8a)) (q (w 0x1b4c3174c038a5a 0x179c2fa858e980b 0x2d5c14d85c50aa6 0x2d5e2db85e68b8b) (w 0x1a603c13d1811 0xcb41938681105a 0x20b40054c098b8a 0x1714193832d1812)))) (q (q (q (w 0x14b41da85889813 0xcb42b98c09001a 0x14c42fc85c5064e 0xc9c2b98c09001a) (w 0xc7460685c5065a 0x1714193832d1076 0xed614a858a863b 0x30263958b330f59)) (q (w 0x303e07580df0e55 0xa542e285e10bf1 0xc762b9831d0702 0x2c00680070f21) (w 0x60c028806e8b8b 0x4f439e45e18312 0x3843e24c118266 0x1eb2609c7250ec2))) (q (q (w 0x3056607872301c2 0x305e0d581af0e19 0x171260cc00b001d 0x1c34045c5903e) (w 0x20b6416800b001a 0x264a5bec00d16f9 0x3ac1794c1b88ae 0x2afe0978abe983b)) (q (w 0xe9a4bbc25312ed 0x60a60fc305035a 0x28ea610c17f085a 0xa0c1794c238d3e) (w 0x18bc33288c30682 0x1b42854c258c5a 0x2eb2285c18302fe 0x2aa25d6c02f1542))))) (q (q (q (q (w 0x246a613ca190aea 0x2d4a614c29100f2 0x265c21a4b53888e 0x161c2ae8575132f) (w 0x83c2e38547181a 0x30b645985ca9857 0xf4c55085331589 0x172c616857312e6)) (q (w 0x30c61cb8c2a985f 0x30bc28f83971759 0x17c25d6c20f1862 0x1bbc19f85990982) (w 0x2292260c6650da2 0x2f1c3a449dd93ba 0xb02618c49f1006 0x28465088c338012))) (q (q (w 0x30d639981ad0ee1 0x23461b384e511a1 0x27a594cb29098d 0x64261bc27704e2) (w 0x265a61cc13d00f2 0x1e43b349979006 0x1b1e36382b09877 0x30f62ee88630749)) (q (w 0x30fe18583010c11 0x256a620c149117d 0xdcc3c54c4380e6 0x2f944744c4586ee) (w 0x104c4ef48e99012 0x311e042892693bf 0x1d22624c8ef0755 0x137427487fd155a)))) (q (q (q (w 0x10442104aad89ae 0x313611b802e9897 0x313e2cb892d0679 0x1452628c68f1691) (w 0x314e1a0866b0d5e 0x6d41ad84dd027a 0x4e609c85fe98ab 0x297a62bc5470bcd)) (q (w 0x11ec2e946378c6e 0x201c487858c94bf 0x316e0ed851898b3 0x10443fe813d1391) (w 0xa2c4524c5d8802 0x17bc37a867b0b1a 0x168c23b85ab113e 0xd6c47f851f0ade))) (q (q (w 0x3186203856898bf 0x1b742ed4c638aea 0x15d4205856898cb 0x11044bc87fc98cf) (w 0xcfc2cc812d027a 0x2862634c6630dee 0x1b143a44c6b8ade 0x26e44044c6d8e12)) (q (w 0x69c63687fe9373 0x1cac40181b50362 0x11dc2304c6d835a 0x233c0ca4c6f8b52) (w 0x1632639c34118e3 0x1abc5bb4c758a92 0x31de097833f0cd6 0x31da63cc0e90bfd))))))))) (q (q (q (q (q (q (q (q (w 0x152c5c54c7786c2 0x31ee137817e9717 0x176262dc50518b5 0x145263ec6dd045e) (w 0x79446a4c7f8d52 0x320e26f8b3a9903 0x1592642cb01100d 0x11ec2fd4c8784ce)) (q (w 0x322e2db85fa9913 0x17ba646c3810f15 0x201c62b85ab18d6 0x2ab445f4c6b900a) (w 0x15bc4ee8a6f15c6 0x1f141ad851f0cc2 0x26e44064aad8516 0xd6c26e892e991f))) (q (q (w 0x1044510868a925f 0x288449787fc9443 0x1bbc647851f155a 0x201440383a70cea) (w 0x1f14406835b0ffe 0x22fc0778b1c925f 0x311c0438437082a 0x7243a4872b0e12)) (q (w 0x24bc0d081c1038e 0x202c47787ff100a 0x2daa497c3a10fb2 0x2ab628f886b1542) (w 0x13a43fe8b050e91 0x1caa5b5c4d709ba 0x2dac4f281c7159e 0x200c4038805121e)))) (q (q (q (w 0x1f143ff892f06b6 0x24be1d087d9101a 0x2a844cc80350f69 0x135c30547b58a3e) (w 0x2f944dc81a10a32 0x20343ec880b11de 0x2b3e487861a8c17 0x201453787b50c16)) (q (w 0xf4a305c803100e 0x2dae2c589210856 0x10ac216801f0b1d 0xe84305892e991f) (w 0x1f1440687d906b6 0x4bc2748c528c17 0x168c5d68bd4925f 0xbba5d6c51f08ee))) (q (q (w 0x2eb440448fb91f6 0x23ec629c2a30552 0x201440387ad1006 0x314e62989b49923) (w 0x24bc3a481d9182a 0x20343d688030342 0x21842ee4c938ffe 0xa8c2a1833d0cce)) (q (w 0x200c28f8bad0a76 0x2014403860b0f8a 0x21844a14c959016 0x146c333853b1287) (w 0x2f941548c4f067a 0x1f143d68c951012 0x324410d880b100a 0x2272648c60b0f8a))))) (q (q (q (q (w 0x104435287fd0c6a 0x24ec1774c9598ba 0x2eb45a082a318ba 0x25e249dc80d1006) (w 0x1ff464bc12d0882 0x1b44260896d0b32 0xaa45ac86590cca 0x203449d880917ca)) (q (w 0x324412482831016 0x1ffc30587c50f5a 0x1d22260c805100e 0x1ffc0d081d9125e) (w 0x14c14f809e925f 0x1e45a0868b0e12 0x1a8c1448c5d00e6 0xcf4334866b0c1a))) (q (q (w 0x200c28f8bad0546 0x201440387c5101a 0x1f407286049923 0x230c14482f500f6) (w 0x19a433386b90c1a 0xaa4627833d0432 0x1fb4648880917ca 0x182c3e287ad0f12)) (q (w 0xa7c49046699016 0x6cc2698709152a 0x1ff43a4819318ba 0x4f4097860f0d46) (w 0xcf4639866b025a 0x19a414382e905d6 0x1f144068803125e 0x1cac40387ff0c16)))) (q (q (q (w 0x202c3b384c1061a 0x26743fe46698f5a 0xa8c62e84110d4a 0x20344018bad1682) (w 0x1bb427385f0933b 0xaa45d286f70562 0x26744048be511d2 0x30fc35d86c90432)) (q (w 0x130433482490496 0x1f143d687891002 0x20343ff87670c16 0xac64058805100e) (w 0x1c24186807918a5 0x7640ee872b182a 0x201c3d688030342 0xa22260c80b100a))) (q (q (w 0x2a145d346498c92 0x1eb440186490436 0x201c402851f1542 0x14c12b46698546) (w 0xa7c04f858b186e 0x1e414387091276 0x200c5d6866900e6 0x201440387ff0f5a)) (q (w 0xac41b087490982 0x1f143058767101a 0x23a437b8c6480a7 0x200430486bb0432) (w 0x20341ae835f0f12 0x2a242ec466997ca 0x58c03c86dd0e12 0x19a410e82ef0c92)))))) (q (q (q (q (q (w 0x14c4048be50552 0x1d9c30587ad0f8a 0x14e158880b100e 0x147c3308585005d) (w 0xa2417581928c93 0x23a436b864d0c6a 0x1c2403c81b30c92 0x1aec14f829b0432)) (q (w 0x14c17e8c3f076e 0x1ffc3d687891002 0xd4c4058805100e 0xd843a484c106be) (w 0x182c3b3880d0562 0xa7c38440538f8a 0x325417e81b3076e 0xbae4068b411276))) (q (q (w 0x23a407280e9141d 0x196430786d1032a 0x19263c487ed0cba 0x394074830b1281) (w 0x202432482f516b2 0x93419d833905d6 0x14c12482850506 0xd7c1ae87490982)) (q (w 0x1fb4158835306c2 0x1eb43e287891002 0x1ffc3b3860b101a 0x14e4058805100e) (w 0x324c158c3610e91 0x2014403880d0982 0x22a462e8ba285d7 0xd4c32e83b70d46)))) (q (q (q (w 0x2eb415188fb05de 0x20343d6880305d6 0x201c3ff860b0f8a 0x24ba175c8050a3e) (w 0xac640684c10562 0xd4c16b8a111339 0x1cac1588bad076e 0x200c17582fd061a)) (q (w 0x1ffc30587ad0f8a 0xbae4058805100e 0x23ec0b18c7d0cd1 0x2f9413f827d16b2) (w 0x30fa19cc8090552 0x8642f786bb04be 0xd4c6348c4f0dda 0xc3439582b1076e))) (q (q (w 0x2f94154833905fa 0xa0413f82eb1012 0x202c029828b04fa 0x1f143d687891002) (w 0x14e40687670c16 0x1cac2d5832f18ad 0x1b4c28d88a70b2e 0x19ac333853b0c1e)) (q (w 0x23ec19e821b050e 0xaa4402890f100e 0x315c61585d08563 0xce6556832f05d7) (w 0x202415882fd05d5 0x1eb44018805155a 0x2992158c807121e 0x315c36886bb0b56))))) (q (q (q (q (w 0xc2417e862d0c12 0xce43958c09114e 0x6cc03c835f06ba 0xaa43ff8a690e12) (w 0x200c4028aad1012 0x20043c4880d0f5a 0x2e942d58bfe85d7 0x15b42b785770a36)) (q (w 0xbac15882490ad2 0x1c2403c81b3192a 0x2ab440482a914d2 0x201c4028053121e) (w 0x182c3d687c51006 0x14e40687ff0ece 0xac6185821d05dd 0x1ed209ac1350271))) (q (q (w 0x282209cc51f1122 0x218437685ef0ade 0xbae19e86670cc6 0xf6c54e89cb0a79) (w 0x12ec4cb829f0a92 0x1464618850316d6 0x200c3a481e1141a 0x148a184c807100a)) (q (w 0x3a447483010616 0x23f43698b5901ca 0x93412586670c92 0xbac4b682850506) (w 0x2f941848361025e 0x201c3b3880d1016 0x4e456788090552 0x1eb44018807100a)))) (q (q (q (w 0x92e0728c788273 0x182c3e2813900a5 0x2652029c60b0732 0x93628c81398a06) (w 0xbae301863d0431 0x162a184c28b1909 0x201c19cc5730cc2 0x9f447d433b80a6)) (q (w 0xcec40482a91246 0x2012260c7ad0f8a 0x22bc1d245238676 0x2024154827f0506) (w 0x1eb43e284c10a46 0x13063ec88ef100a 0x201a304c57d07a5 0x14c305c805152e))) (q (q (w 0x193628f834a8c93 0x30b2260c6490981 0x17e42838a4b0a92 0x200c40385730bfa) (w 0xd4c02988050a46 0x1f1426083590e92 0x1306029860b0fb2 0x30ba291c37d1919)) (q (w 0x148c2fe85f908fe 0xcec40385731376 0x201426080531006 0xcec18e88068677) (w 0x1812029c4c100a6 0x1d9a19dc07d00f6 0x11e45b544c1982a 0x192628285188a47))))))) (q (q (q (q (q (q (w 0x1d9a330c39f00a5 0x19843b34669873e 0xa1464a8b408d93 0x1ff2369c8050492) (w 0x147c3698c551442 0x1d9c0da87c5100a 0x14c1cf880d0ffe 0x315413e88c68da7)) (q (w 0x1ed60da835b09ba 0x44a457ca7b15d1 0x1ff4457811389ae 0xd6c3ff81b50f6a) (w 0x19a4404880b0f8a 0x1ed640680530da6 0x231e18d83210f15 0x23a613282710ad1))) (q (q (w 0x162c2c685811545 0xa7414b878a8b03 0x23f6035809e91f7 0x61429084d71579) (w 0x4b4097874916f6 0x1c240f680790322 0xa5c132826d04de 0x1ed40298323118e)) (q (w 0x19cc42887670da6 0x20341ad828b0752 0x1bbc63587d90f8a 0xd6c14583a90cea) (w 0x1f643da87c5101a 0x1f643da8c59100e 0x1b4e043843683db 0x19a20f6c66103d9)))) (q (q (q (w 0x14c0f687b5836a 0x2faa0f6c7ff0fb2 0x22ca463c78b04da 0xacc53649238482) (w 0x131a49dc51f125f 0x198c34e834113fa 0x1d241ac83a90ce6 0x13cc52587fd133e)) (q (w 0xa2c4b984d71006 0x28f458085730fb2 0x22ca4a0c1ed0f8a 0xce446389978a96) (w 0x7b440289411602 0xa2c5804339900e 0x25062bf8a18918f 0x7b60f6860b0671))) (q (q (w 0x7b219cc9731499 0x1f643ff80530f6a 0x317c18782ae83db 0xcec12482a30ca6) (w 0x22741a0833f015e 0x16441ad813d10b2 0xf4a057c66310a2 0x4b44d282af9742)) (q (w 0x1ff45398c430322 0x200c3f68851015e 0x1f6417387c50f12 0x14c1cf87670a3e) (w 0xd4566858a815f 0x19cc557828b18ea 0x1f643e28803015e 0x201440588070a3e))))) (q (q (q (q (w 0x76c39540af901a 0x135c4dc8519062a 0x1bbc5138ae90e92 0x19cc33a86630d3a) (w 0x227a329c80906b6 0x162c2c681e5141a 0xa2c38483150e56 0x194c5578b63074e)) (q (w 0x44c574465386b6 0x1ed640486750dde 0x1cac1e981e51419 0xa2c384831518ea) (w 0x1ed45578b63074e 0x200c32987fd130a 0x2014057880706b6 0x1f643e2880d03da))) (q (q (w 0x151c30d40af9016 0x7b44018ace8c37 0x1caa057c807015e 0xd6418a874918b6) (w 0x201a329c3a90756 0x2274039888d15f2 0x19cc33488511006 0x7b402983090ca6)) (q (w 0x1f143ec880b015e 0x10445358a588613 0x13bc40388050ae6 0x2bc18487fd03da) (w 0x7b430580ae83db 0x7b60f28518815f 0x1f640578c6d0d91 0x13744d58c38815f)))) (q (q (q (w 0x1d542d687588613 0x194e39f824e8c17 0x19a642784dd1035 0x1662364c29112bd) (w 0x214c0c8473f888e 0xee41de848a8f6b 0x7d405986528f8b 0x3ac47589ea8ca7)) (q (w 0xdae31c836a91d7 0x22e22f8c4dd0be1 0xa745df463980f2 0x18e6148863892bf) (w 0x1c8a4cec1311359 0x1c9a391c951167e 0x1c724bfc95112fe 0x267e2418c1501c6))) (q (q (w 0x2ab24d6c25316f5 0x2c5a849b98a8e 0x27f62bc8c609397 0x28263ce84df1355) (w 0x2fa2507ca130ac5 0x1b345754a11852e 0x284e1ea8b1e8d9b 0x2df24cec4df1339)) (q (w 0x135c49f4a27906a 0x29365cc8778927f 0x29b63a983671091 0x29ce3a98131102d) (w 0xbd4544c2830685 0xd0413e83a8953b 0x18b442886650ce6 0x2ab65de87709547)))))) (q (q (q (q (q (w 0x227414082851695 0x2b361ad813d1546 0x14a629485250bad 0x1eba567c2370b11) (w 0x307259fc7fd01d6 0xa5c47e4b41910e 0x2d065a083aa91fb 0x9fc4624b4b836a)) (q (w 0x1ac04e48c58c5e 0x2141118b8296a3 0x31025b5c03901f6 0x5bc04e4b7d829a) (w 0x2e6603581849707 0x2e8603280810139 0x2725d1c03d0135 0x48c0514ba7807a))) (q (q (w 0x1c0068c18975b 0xb6616c86b497ff 0x1e9a604c51f1079 0x1b40c04c19827a) (w 0x2e661c38b989857 0x602616c47f0305 0x4aa27ac4f501ae 0xa745fd4c2f81aa)) (q (w 0x94c2bb82789863 0xf4095425380d6 0x30de08c809c84f3 0x30e60e081c90df5) (w 0x1772620c0f10cf9 0x89c1234c4f860e 0x91e1b8878a844f 0x12f625e830717c1)))) (q (q (q (w 0x2c003800d0d4d 0x1c006868498a7 0x111c2cd4c558016 0x50420d4c5d8552) (w 0xe2c13981808283 0xe2e1368be884e7 0x179a20dc2710135 0x6a43a245e78b76)) (q (w 0x318613289ca98bf 0x6a43a14c698482 0xe041be883a98d7 0x6a40d986fa86fb) (w 0x31f635a8c6e98f3 0x1de25e9cbd30ef1 0x1bf2642c7d5113a 0x270a46ccc7911b2))) (q (q (w 0x6943a64c798352 0x19944618a9c991b 0x282254ec62d0c5e 0x6cc1844a098352) (w 0x1cd40e387e48613 0x6d40d787269923 0x6d40e3871c9927 0x3441d8c7c992b)) (q (w 0x2c003878e98fb 0x6a438d4c99801a 0x6ec39e4c9b835e 0x26ea0ddcc9b0e3a) (w 0x20c462a4c9b8ae6 0x32664098c9898ab 0x31525ffc70f17fd 0x1c7264ec293053e))))) (q (q (q (q (w 0x1be264fc1b3038a 0x327e64f86fd035e 0xeda2e3c5c7096d 0x289a650c1dd0526) (w 0x10443454ca386f6 0xdfc1bd8c98994b 0x32a60128926994f 0x2162655c5731621)) (q (w 0x26c2656cb1b11ca 0x10940314caf8802 0x3216642881c9963 0x10e2650c37f1941) (w 0x4f43814cb38102 0x64c0c780790e16 0x40408281fe996b 0x29d61bf8a74996f))) (q (q (w 0x1f4c4278c770ead 0xf845ad888298ef 0x14b6296853896b7 0x32e61b781dd076d) (w 0x2fbe005800717dd 0x15ec2e6838115b5 0x2e243e345cd8702 0x7760ee818295b7)) (q (w 0x2e260ec8a75076d 0x32ee3a181310f8d 0x31da18cc2330631 0x15b263bc7570352) (w 0x1d3c6294cbd83f6 0x6660cc8bf298a7 0x267a565c0f91595 0xa6464e499f85ce)))) (q (q (q (w 0x173610985cc97e7 0x2faa129c29704a5 0x149c31b4beb8426 0x18de0d886388a4f) (w 0x160231cc1b11851 0x2ec0cc4581842a 0x94e1ba82528333 0x148a4eec35b13b9)) (q (w 0xa5c2c0452397b2 0x26760d4899c8b03 0x290a4f0c1c113c1 0x9ac4e54a439616) (w 0x252e099894a97b3 0x1b6a614c25b0679 0x283425d4c9d89de 0x33060998758997f))) (q (q (w 0x1da438581ab0e59 0x33160d586fa9987 0x1d624e2c9c50e39 0x1d4a663c7790346) (w 0x1712664c7730346 0x13b44df4ccb86f6 0xdec1db4ccd83da 0x27140d18cc4999f)) (q (w 0x33463e287ec998b 0x334e3a881331029 0x14c41e88c9d11c1 0x17bc272860a87a3) (w 0x182e2f78b8d0be6 0x1daa470c4210d05 0x2e3646c870d191a 0x1d32646ccc90e69)))))))) (q (q (q (q (q (q (q (w 0x3243164c9d8346 0x1e1e1b087869993 0x148a5efc4e517bd 0x335e28c8cd5853e) (w 0x1d0c38180790ef9 0x6dc37e4cd98f8e 0x271666289c50e7a 0x21f2662c07312b1)) (q (w 0x1d8266dc44109ae 0xa641db4cd999b2 0x324c64a876299bb 0x7160e2870499bf) (w 0x33863e081c70e49 0x29ee26e8a7b0be1 0x338e2088a2f0841 0x2b82672c08115e1))) (q (q (w 0x3dc6204ce7829e 0x110426b89f081ef 0x1c9a4f8c4d509a6 0x75c0954c41838a) (w 0x317c3b14ce9819a 0x100444c86c298bf 0x6d439e4899886e 0x134262fcc5f0382)) (q (w 0x6d43b84ceb89f6 0x1040954ced8fc6 0x1e140da867c8083 0x33c601f809c99df) (w 0x7d60fa81f70b35 0xf4a0fbc06110ad 0x99c5f546eb8dd6 0x2f5242bccab12c2)))) (q (q (q (w 0x7ec10581fd12c2 0xd6c4574cf383fe 0x33de533843499eb 0xd844574cf98822) (w 0x2d365a686b299f7 0x33f606080c30b51 0x33fe0e481c70df1 0x1c12680c1c10d4d)) (q (w 0x6fe61c8745037e 0x30e63b781b50fc1 0x256434583e50a41 0x95a4acc0030822) (w 0x162c2b488e991d2 0x2974232898e9a07 0x145214465800a 0x290e20389e2931f))) (q (q (w 0x167c29f85e505f5 0xf64056459f962e 0xaf422d85a8815b 0xf342138a8c857b) (w 0x14b629688828bcb 0x17ba441c08915e1 0x24b44b64937926e 0x29762038494925b)) (q (w 0x22044c585750929 0x1302682c49b14ba 0x21e460044c1933e 0x341e0de86f8933f) (w 0x34260dc81c30df5 0x2f72683cd070e35 0x7fc53781f9040e 0x5643204bdd94de))))) (q (q (q (q (w 0x28413780708c83 0x65c4ad4071813a 0x343653789989a17 0x1a12687c55d0869) (w 0x1a120a9c15302ae 0x20c41e941578112 0x341e6848d069a23 0x20724bfc97f0f51)) (q (w 0x69c37d4cc19982 0x4f42624d098362 0x345642c869f1a27 0x327c3978c170ed5) (w 0x1da40da87da982f 0x1da40d3874a993f 0x1c9c0d187629a2f 0x6b438d4d198e8a))) (q (q (w 0x4cc1b08b289a37 0xf414c80a29653 0x307c06f88549a3b 0x1cbc0e1870c90ab) (w 0x327c4074cff99fe 0xa7414b8c98993f 0x3486215898a9a3f 0x17c268dc1a71a35)) (q (w 0x69c3b54d238dda 0x317e62f87dd0e9a 0x1a22692c8df031d 0x15cc4c54689878e) (w 0x1f6c0e0874a9a4f 0x33fc62087dc9a53 0x225e44b87e49883 0x1cf2695c7230755)))) (q (q (q (w 0x346468d871d0372 0x1d640d387ea9a33 0x1d846118cd89a37 0x308e3e387d50e86) (w 0x1bf266cc11b02fd 0x208a696c73d037a 0x1dda697c7530382 0x349a698c827036a)) (q (w 0x34246964d2791ea 0x2f7c4ab85349a13 0xcfc4ab8ae897bf 0x34b61cc877492af) (w 0x83c2a9832d166d 0x13043af432d863a 0xbdc45444c1982a 0x22a64e9848685ef))) (q (q (w 0x281a594c4e51651 0x23942454a078aee 0x1d441b087cc91cb 0x30564668b3a966f) (w 0x32ba699c39700a5 0x30ec3844d3589ca 0x34de03c81929877 0x34e609787b514a1)) (q (w 0x1eea69dc5230a31 0x4bc0c84d3d8736 0xc00481089a7f 0x10bc21581889a83) (w 0x47e25b83d3023e 0x2a623780a90cfd 0x2a0a33fc459138d 0xc7e110854b063e)))))) (q (q (q (q (q (w 0x2a0e50c82711379 0x50c6a1c087033d 0x7043aa81c90e2a 0x35160da87750342) (w 0x20e041807f0d05 0x313a6a3c1770139 0x212c2c388610a86 0x2294554856f0cee)) (q (w 0x274145806d13ba 0x20d409582fd0142 0x352626e87d10f76 0x5d451382dd0bf5) (w 0x28447e809d053a 0x2e0c0958d49109a 0x206401c88451a8e 0x67c0a281470d06))) (q (q (w 0xe7c1ce8d450106 0x7043aa81c90e2a 0x6d43ba81c70e6e 0x109421b4b838342) (w 0x20d404e803f07a6 0x51461b818108f2 0x3d4041868300ca 0x1d5438a8b8301de)) (q (w 0x7040e487750e6e 0x20e0d081b5038e 0xdec0ba896f144d 0xe643f3496f86fe) (w 0xa645134b838106 0x46c06a809b1942 0xa7c42241198232 0x2e2261bc7e70237)))) (q (q (q (w 0x30dc04d803d0242 0x1f9c41a806500ae 0x289a5c4c7150e6e 0xedc61bc32b064a) (w 0x25bc04e806b0236 0x2e2434180250042 0x1c5439b87e70176 0x2e4c51340218eaa)) (q (w 0x1ac61b83b706f6 0x11e45e483d28237 0x289c06a837b03ba 0x1ac036811b0532) (w 0x2e8a08dc755106a 0xdfc1bd8a270532 0x1d5408d811902fe 0x238c43f84888233))) (q (q (w 0x2bfc0ca84010c5e 0x202440c84dd027a 0x1a0c05f80f309a2 0xf4051804f02fa) (w 0xdec1c18a27109a 0x37465c83b70fa2 0x13e61b802500e6 0xa6451380d51649)) (q (w 0x3282027c04f0126 0x13c035837f19b2 0x1c543aa80210232 0x6bc0d981a90e6e) (w 0x1f9c0d08b830eea 0x2eb40bf40218106 0xa4c035837f1942 0x35468e8a26809f))))) (q (q (q (q (w 0xf46514119809e 0x30dc08c812b02fe 0x33745134119809e 0x46e61b80d502f2) (w 0xf404c8ccf144d 0x30dc08c811b0256 0x6a438a8755009e 0x6841cc87750366)) (q (w 0x13e01080830fce 0x5bc1db80990255 0x2bbc21b411982ea 0x4a4051411b812a) (w 0x5d6149806b1942 0xdec0b88279144d 0xfc08d417d986e 0x289c06a812b0312))) (q (q (w 0x4640be83b70532 0x1c543aa8175186e 0x68441a81b30352 0x13c01080830fce) (w 0x8604187e71a5a 0x8439b81af1a59 0x2092010c0830fce 0x13e0d080210a32)) (q (w 0x20940d08cd71089 0x6ac69640838042 0x20e39b80830e2a 0xa7c38a81a51a59) (w 0x146427f87550a46 0x20940d084af106a 0x20e42280830042 0x209441a84af11ad)))) (q (q (q (w 0x2f1c3aa41198042 0x844128835037a 0x46e38a80830fce 0xa2c2a183071879) (w 0xe7c2c585870f76 0x12c442589bf0856 0x1dd408c884d06ce 0x21143628755034e)) (q (w 0x1f9c41a8021104a 0x28a08cc11b0106 0x13a08dc181024a 0xfd444d404f8232) (w 0x209441a84ff0233 0x1c540d687750042 0x1cdc0dc87550386 0x2f3c04187e7009e))) (q (q (w 0x8441281ad0eea 0x13c39b81c30e2a 0xf4a010c0830fce 0x14ec553823916d2) (w 0x14cc21a404f8a9e 0x5f654b884482eb 0x1c9a0eecb1b0fb5 0x192c58d42798356)) (q (w 0x192e20084c88a9f 0x65243fc5ad0bb5 0x111c264496f91ca 0x24b64968b52964b) (w 0x13225b4c6e30eed 0xf54271469f8d3e 0x2e0e10785d089c7 0x1f3a597cb73165d))))))) (q (q (q (q (q (q (w 0x1a7c3ce4b898552 0x25c21c4b938262 0x2f1e17d83a09747 0x2f2639380e30f51) (w 0x30de130825b0681 0x2a3a391c72312fd 0xaa4454497f8a02 0x2a3e15482f49153)) (q (w 0x2ad261eca410989 0x1a7c44e4ab58afe 0x111c262469f827a 0x37c0d689529947) (w 0x21560d688549973 0x28a24d7c1ad135d 0x69c5ab877d11de 0xd4c0b487d90726))) (q (q (w 0x1d9c61d81908727 0x2bc1ce87669453 0x34ca636c3a318da 0x31b663687d9072a) (w 0x2ba615c5031855 0xe7433040af9a66 0x333e26e85148cc3 0x1b41458aa91891)) (q (w 0x20340c48bb90142 0x1ffc28a8ccf09ae 0x5443fe880316da 0x9401d820d0692) (w 0x2144354867316fa 0x19843b380dd031e 0xe543ec8c6d025a 0x201a08ec11d015e)))) (q (q (q (w 0x2db43ff4c498b1a 0x1aa46368803199e 0x5443fe885119b3 0x90c6244cdd815e) (w 0x97c2f94d1d847a 0xb4410283650752 0x12433d86ef0c0a 0x13744e486b30d56)) (q (w 0x1a7428c87ff199e 0x3474095817319b2 0x33740c8818f01ca 0x1fb43c488010fb2) (w 0x4b4330876718da 0xec11487ad0022 0x5443fe811d16fa 0x322425a4cdd815e))) (q (q (w 0x28a2644c3f51496 0x1b146444a2998da 0x64403980311452 0x4b43b38c6d1006) (w 0x2df401d86610692 0xc61988239015e 0x9741b582d30bb5 0x218433983a70756)) (q (w 0x202c018862f10a2 0x1e2440082fd0662 0x8a419b816918da 0x337440687d9023a) (w 0x201a018c0af072a 0x8e64018aa90afa 0x8e440588ef0bb5 0x64431788610473))))) (q (q (q (q (w 0x4b43b38c6d00e6 0x5cc2fe85fb0b56 0xec08e80310256 0xe5466e880d16fa) (w 0xcc605786610692 0x28a211cc6dd0471 0x17f4096823910a2 0x4ac0b985fb0b56)) (q (w 0x2df401d811d0062 0x337440686610692 0xcc404e80af072a 0x474018812b02de) (w 0xc60578b7d0076 0x3540b7841b0f15 0x178c16e83348077 0x1e2c13880a2823b))) (q (q (w 0x21ea11cc0d502de 0x12cc317880b11de 0x4ac06e811f031e 0x16ac23d811d0472) (w 0x47e0968c6d1006 0x1acc14588ef10b9 0x142428a80a31552 0x47c2fd84d702ee)) (q (w 0x2df401c8c6d1006 0xbba08fc7d90ffe 0xeac225822b0b26 0xd9417e86910c06) (w 0x4ac000824b08d6 0x17b416885f30076 0x1cc06e80e50092 0x63c263867b0dde)))) (q (q (q (w 0x1a7435986ab0322 0x333c4e6885102c6 0x47c40684dd19b2 0x31b43f687891002) (w 0x5443fe812d0ece 0x1eb433083490022 0x2bc5be80390062 0x1f6440186c50ffe)) (q (w 0x1abc66740018ade 0x17e433c880d0023 0x31b417e811d0756 0x5dc2fe403b8fb2) (w 0x214466c809d101a 0x31b406e8025031e 0x5443fe812d0ece 0x2df401c86610692))) (q (q (w 0x180a08fc001015e 0x1241d5824b0606 0x6440c789c90cf6 0x214434e86b306c6) (w 0x137466c8ccf11ee 0x1e2c2fe8259101a 0x47c09580d502e6 0x1fb43c488010076)) (q (w 0x1ff4096876718da 0x1eb4330834902a2 0x2bc5be80390062 0x1f6440186c50ffe) (w 0x5bc051403b8002 0x5be1458b7d0072 0x2aa411785dd1015 0x92c1b2806d0c06)))))) (q (q (q (q (q (w 0x1241d382d10136 0x19ec377886100e6 0x1ab40c8818f1392 0x214434e86b30d56) (w 0x203426e8cd9199e 0x4ac17e811d0bf2 0x1fb43c48801023e 0x1ff4096876718da)) (q (w 0x2df401c87ad02a2 0xa2c40186c50ffe 0x1f64000803b02de 0x2bc33083490062) (w 0x91a000c0af072a 0x200c362403186ea 0x26e0eb80008077 0x12d208ec23d0145))) (q (q (w 0x90c1fd812b01ae 0x177406e886e823f 0x23bc2c68543023e 0x200c2078aa91016) (w 0xf401d81d718da 0x1d9c0398053072a 0xa74403411f900e 0x23ec050411f823e)) (q (w 0xf410781d7100e 0xf4a08fc661023e 0x18c212816f99e2 0x35c06688bf04a2) (w 0x200c035817f030a 0x4029811f0062 0x2d34050417383ae 0xbca0bbc4d70a2a)))) (q (q (q (w 0x23bc0bb422b850e 0x10b43ff8c6d175e 0x5fc1ca87d90306 0xec000878b01aa) (w 0x14c08f803103ae 0x484063423982e6 0xf4c23f847505ca 0x22fc15a8239007e)) (q (w 0x60c0bf842d00ca 0x200c0b9878b01aa 0x4029811f0062 0x5ce367812183ae) (w 0x75c06a8b510f15 0xc940bb87d88473 0x4ac03582fd0f16 0x5cc11c818302fe))) (q (q (w 0x1ffc63681210072 0x4029811f0062 0x60a000c1d70076 0x214406686a902d6) (w 0x940c98b7d021a 0x1ffc0eb8c6d01ba 0xc433087670076 0x40398053023e)) (q (w 0x93c13f88a28243 0x180c1b5864f0b5a 0x177412e80e5045e 0x21841d583a70326) (w 0x1ab433d86350cbe 0x1f6428a88730d66 0x2ebc19282fd1016 0x2443c5812b058e))))) (q (q (q (q (w 0x5fc26b842d00d6 0x31b43c488010306 0x75c0b483370f5a 0x19843b3803b0ffe) (w 0x1cc029811f0062 0x22fa018c1210002 0xc406680850102 0xb82000c0010136)) (q (w 0x4395403185b6 0x26e19385e68077 0x235208fc39500a5 0xc1401d412183a6) (w 0xc1448d403b8e92 0x1eb4636872b0982 0x137c263416b8ece 0x5de11786bc82e7))) (q (q (w 0x1f644778865136d 0x2db2117c5d518da 0x265c3c5423983b6 0x15cc2fc837306ee) (w 0xa2c2a188668487 0x161c40588ef048f 0x90c2d58a190b16 0x148463683950fb2)) (q (w 0x90e403857300a6 0x91e2c582470b0d 0x31b41838be5126d 0x174462b425d901a) (w 0x278c022808c84e3 0x1c2431c824b086e 0x2fec3b3860311f6 0xd941b1839d0452)))) (q (q (q (w 0x15742bb825d0f16 0xc1c5f282470ade 0x31b43f687891002 0x47c3ec880d0a42) (w 0x14c3d688070486 0x97647d89bc808b 0x333c28a81130ff9 0x1c2449586790d5e)) (q (w 0xbf430d87ff04ba 0x31b4022880b04e2 0x203429088071006 0x11608f87d90486) (w 0x84c10782a118b1 0x19da089c11f008a 0x2f94364858d1286 0xa84089880b11de))) (q (q (w 0x201c3d68c6d0e12 0x83c08f87d90486 0xeaa089c0450426 0x1634145825d8cae) (w 0x2f94123855d02ea 0x201c636880b11de 0x47c3ec82430a42 0x1d244f18b7c84e3)) (q (w 0x17bc151836706a2 0x19d437b86ef0b2e 0xd9c01d42dd8ce6 0x1eb463683a90756) (w 0x1d9c2f588548077 0xd441ce8515025a 0x1ffc19482d50e56 0x1abc2d5861b18ae)))))))))) (q (q (q (q (w 0x157401d867905ba 0x31b450c856f0abe 0x146c40488030f5a 0x1f64121880d00a6) (w 0x151c0188113023e 0x114403852104e2 0x1484138854712ea 0x23bc12e403b900e)) (q (w 0x1f64636880b17ca 0x1140278c0c808b 0x201455088b3023e 0x201c401858d0516) (w 0x31142fc403b8076 0x31b412385ab17ca 0x41ce84c0809f 0x1b2413f870905e6))) (q (q (w 0x1b9c33d865f008a 0x2f9411785d90e92 0x23bc0278573101a 0x1eb463680530fb2) (w 0x151c405854b0a86 0x14c1ca88070076 0x17d4123403b900a 0x91a022c5ab18da)) (q (w 0x154c5ab404f98da 0xec40382fd11de 0x23bc0274113823e 0x2b0c5c785ab1016) (w 0xec40383770afe 0x90e029811f0fb2 0x202c4778573009d 0xec40385ab0b6e)))) (q (q (w 0x201c5ce811f0fb2 0x16244908608809f 0x2d5c2d2823d08e6 0x26fa11ec5b70aa6) (w 0x4ac0f584ef1536 0x1ff422e845101b6 0x18e41c9816b01ba 0x23ec11f87091876)) (q (w 0x1694559858d0516 0x1d9c01d88071006 0xde43a48345073a 0x14c1b9878b0226) (w 0x47c3ec804f0486 0x1b7 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,7896026205001801146454),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,1932112966128984096),(13,1490998),(14,130868802688602808906743815),(15,8596975459854200217740),(16,16241279009),(17,109412682498185),(21,116009685147786),(23,1044962122311057576),(24,136904768463029),(26,16309305557),(29,133055269748822),(32,455612715245090992391564951686),(34,5132056293188799143085166408769592),(38,124807925784691),(39,1139528366086864982),(41,117660227911766),(46,15167873163),(56,61661120461090940959932552),(65,133053859905569),(77,1121529913448865973),(84,16617236399593237087901235419493253126),(86,14430052491),(87,14362820694),(90,8117414157133615882380),(98,1121530463943147702),(100,69289822828910869351608530264234631194),(103,64383048328715367900954771),(104,8117409665079062012051),(109,9335151507163823128662),(123,6752197464743073595422),(137,9335016371684190634041),(140,13490184337),(141,544746815925295618040519598220),(142,6826056503580221866120),(143,117660697673814),(144,1139536065151099033),(154,117570471193471488694116358),(155,122407096840658888262115334),(156,1121521666642124957),(160,27505829673574941681926150),(169,1080966725577695366),(171,1080951331542392966),(176,981886983952629915),(177,3383607),(183,564564738509565222836507885708),(185,12765583798203610013722),(186,128108608643274),(187,31737992437986521508053026),(189,121508719665298),(190,1139547611164631154),(204,85222285762590),(221,711654513232846881),(223,864776900026572833),(226,7084198295981418356761),(238,103371201222221288014610454),(244,123709823656081),(246,123709823328401),(247,80273610948643),(249,1342104577746755594),(250,203417369329699),(251,1400971),(252,91819019944070),(253,94018043199622),(254,98416089710726),(255,124804368777350),(258,14905419600110310195234),(259,92918531571846),(260,95117554827398),(261,99515601338502),(268,2900067),(274,100066833784966),(275,574473698252265859756401426566),(277,1396146674501599247),(279,4340911079167280080233661442211869),(282,125732122414916735919767560),(284,125359426347161),(286,76473745663681218561327273),(289,1139528365684138070),(290,9298253519815964197066),(291,72846488039983529633185824),(293,117570471175457090184601610),(294,1121521666641625245),(295,11289920815357093109778),(297,1085470326144606353),(298,133606166216734),(299,102266125508746),(313,41875144472763757057525538908229812372),(316,7084234306634415071249),(317,11584825526706189508647),(342,11289668611578937106450),(343,1094501718346596556),(344,1396182408629731369),(350,1094498968694874259),(352,837769598330101906),(353,1089973376620331187),(354,1089971177462849682),(357,16309346517),(360,114859759342597481028821024),(364,1103507265045233832),(367,108862255530118),(373,3689794699695275442210),(379,102266997989522),(388,4612122917622981582865),(395,4243161012353010024474),(396,2129900615736198756450881027457048),(398,139104932995265),(399,72846303851798961763590289),(406,1121529364297031849),(409,1540278906819895327),(412,76473450484245344258850973),(413,14942159955973921456143),(421,1139547611231699126),(437,2515266397298923014271456770277404),(446,1139535513248047272),(453,139104395698349),(454,1135012671898730652),(455,34760011924705551143452694),(474,132506990420141),(482,14794739153262386675778),(484,9298172442926029996188),(488,9335147001915733975254),(491,13651153631026661310546),(494,13490184327),(511,15168282794),(513,181424519471114),(514,127008291610829),(519,7563957791726800871560),(528,120960977551507),(546,1139544860908757149),(548,3210048738393644539918),(550,12470512453668838203410),(561,1089992620221554834),(562,1089990971020722311),(571,133605831123122),(574,4243165518152533065754),(586,125359426822348),(604,136354475983000),(606,74960116241692341310070841),(608,963870386419859479),(614,544759813427198308464242081834),(624,100067437764751),(625,7342448203914019069977),(629,1026944424931451080),(633,1139536064883155144),(634,66196547657538609962229900),(639,1026944424931295389),(645,41875225666782005104206695762565955729),(648,9298167940976341516444),(654,136355079839911),(656,16242229475),(657,16175046832),(659,4021732510230617849890),(660,25233924197),(662,1117024664487215302),(666,11585118278274758623261),(667,133056142303399),(674,197919140020264),(679,37783396492986990186659862),(682,136355549880550),(683,1080992019110232232),(684,136355080093864),(685,1117024664621220008),(693,1008911880251637793),(696,74959267578856266007511130),(704,1121528812594897041),(705,1135039063399170220),(719,4929219814729612028616048897212566),(727,1693419988063002680),(730,13724936101522781667380),(738,1008905284121591904),(739,75264672184530761504170136),(741,1135043461982863572),(742,1139547061408506029),(743,1135030266030686301),(745,1135043461982617780),(752,544755279439118145865691332752),(754,8929291605748087439565),(760,14020088509750865256508),(767,14351864145614343323654),(768,14698004619),(769,14315123789751604543522),(770,14942159955973048975366),(771,15089733908562725388294),(773,7707939644315490162489976549113916),(774,3481903),(775,3514655),(776,3547451),(777,3121523),(778,1026944423723335840),(779,3318025),(781,1121528813870416097),(783,3350805),(785,3449113),(786,3514649),(787,3547417),(788,3416349),(789,309517654212945806846964482062),(793,9150593972441799458873),(794,3547423),(795,292766963208470545),(796,292764764185214993),(797,37783396492972694656450592),(798,3187043),(799,3285347),(800,120960977199243),(801,14942313105852063088706),(803,3383599),(804,139103321718941),(805,1558357077607989274),(806,1139547611231740086),(807,3186995),(809,282270278373146871828672757766),(810,3579082731498653696032),(813,8412728724089369837728),(815,3547447),(817,3383611),(818,3416379),(820,9298276025712023183453),(822,1711498158918041660),(823,990912328102273181),(824,80273610948675),(829,3547457),(830,711649014735487006),(831,1040451924875460755),(832,126453636219014),(833,1089951383434608754),(834,131951194357894),(835,15052993570294320398402),(836,1008927827197239452),(837,124258371453066),(839,3187027),(841,3383639),(843,34760196396652087761698838),(844,3514711),(846,3383643),(847,27506087995559712257204238),(849,3514715),(851,702641815480746012),(855,3514721),(856,1116972981198831736),(858,1026919683100868776),(859,123708816752797),(863,13318999627365622546498),(865,3357699279667662995482),(866,1026944420635943057),(867,222108664299564),(868,11806461178466844016657),(869,11806208973589243494429),(870,11179118752074287013902),(871,10134601863),(872,3416435),(873,13557293201),(877,9003105606939157643476),(879,132503836164269),(880,37783396497499936804012088),(881,9335174030106943537182),(884,132506990387373),(885,76473708761179824573808840),(887,3416445),(888,1950094376806252576),(891,3383667),(895,1562766664964194318),(896,544755278406032920444406988938),(912,810742502202212376),(913,1116998272919207993),(927,13651113095329869389874),(942,4464634531228745654297),(958,10551947455322220896270),(960,837768498281513018),(962,864771402066083904),(963,11585118260681968443421),(965,963869287847886934),(967,981864992377716826),(968,1008886590141939808),(970,11584848044704326213661),(972,1950089428668399638),(974,86441553801710807428620317),(976,133605831188693),(978,1135006073687965820),(986,1445673074652561422),(994,188022327369750),(1046,126455918198952),(1051,76171477310752275358351477),(1053,124806650757288),(1064,3383583),(1065,2629919),(1066,2398346975798534291481),(1067,9335169527061703049402),(1068,10551947470165694996502),(1069,770202407363797126),(1071,1292568830941724704),(1072,3449209),(1073,3088705),(1076,8264979067335235330075),(1077,133606233923782),(1078,125358755643545),(1080,1544752266454679566),(1081,4464634536726974890016),(1082,1035947773545144347),(1083,2892063),(1084,3088695),(1086,14765744338),(1087,1693422187489157176),(1088,15503909066),(1089,1302667),(1090,1026937276897755275),(1091,2629943),(1092,1269899),(1093,14765744267),(1094,1679502),(1095,14429593735),(1096,15503999111),(1097,1080983767806124125),(1098,86441553801713007995387935),(1099,1080969474154668091),(1100,639561180704817178),(1101,13288857745),(1102,10551947470165694996494),(1103,1085497817962438868),(1104,1094477525801844870),(1105,11437526296992653131814),(1106,11806479192865622130736),(1107,10551974489564368805902),(1108,34759827416717023030730774),(1109,139104596893867),(1110,2629947),(1111,37783396492990289057120288),(1112,8154325639884241059904),(1113,16980517096),(1114,123709823656089),(1115,1139547611231568050),(1116,19647258394216945615552526),(1117,851266649557827642),(1118,3121505),(1120,2892097),(1121,3449143),(1122,1292563883072299030),(1123,16980516913),(1124,309521584070549411513952895005),(1125,76473081513328474905436314),(1126,2842939),(1127,2580767),(1128,37783211917454912755327005),(1129,1134987379708313724),(1130,1139536065151107225),(1131,1139536065151606984),(1132,711654512695975969),(1133,1445686270402805782),(1134,2810167),(1135,1292563883072208918),(1136,73148129640476875603099762),(1137,3449175),(1138,1292580927314640918),(1139,3210048751038095417370),(1140,909829391189893258),(1141,26296202859679909463449626),(1142,1292563332980850710),(1143,9150548936445525671993),(1144,14430060745),(1145,14315123807345938333762),(1146,16980418748),(1147,3579082717203525926944),(1148,864778549428609088),(1150,8892109854235006476430),(1151,133606502359210),(1152,2804242887868810346502),(1153,3416411),(1154,2842967),(1155,1544785255830536218),(1156,138555177115772),(1157,15503909006),(1158,14430052494),(1159,136904835776598),(1160,139104395829424),(1161,19647258443765338347929626),(1162,1035947768780873811),(1163,1134992872366907451),(1164,8929061886975671803965),(1165,19647110820264355939139598),(1166,16174620839),(1167,16711983288),(1169,139104395600041),(1170,139102986518701),(1171,15503310983),(1172,16174096433),(1173,1441187618644819985),(1174,287236849089221411937397956634),(1175,1139544311555612853),(1176,14429569159),(1177,1116998273120780461),(1178,864792845160382608),(1179,37783211994006760236449824),(1180,37783211921949166198521888),(1181,1139544311891157173),(1182,3039543),(1183,139104059367485),(1184,1139547611097522349),(1186,9298275992726473170974),(1187,3088755),(1188,16175169585),(1189,3579078222949680152605),(1190,13651153631026661179442),(1191,8265127720761850642528),(1192,1116976274834137143),(1193,19647073926779507122053142),(1194,1693419988129865753),(1195,309521584070553912365539541018),(1196,1089991518830313607),(1197,1794190),(1198,15167774859),(1199,136905372278929),(1200,139104396001450),(1201,139102985822269),(1202,139104597450972),(1203,7084261359569871495198),(1204,13651108582383788974135),(1205,139104060407989),(1206,11585073225236054728730),(1207,26297162157915291007500302),(1208,15503794318),(1209,132506990731465),(1211,139103389049005),(1212,14698561690),(1213,1040455769877454919),(1214,131951059542065),(1215,9335169527061703041229),(1216,1094495120404332698),(1217,16980476117),(1218,1089994819580379341),(1219,7084252354570109820987),(1220,125359158296776),(1221,9150670557827942875336),(1222,16443342985),(1223,1089990971020664967),(1224,123709823377565),(1225,8412701704141543784598),(1226,136904500322508),(1228,1040455772025569414),(1229,120960977641674),(1230,436899193714614294),(1231,13909362977973501091862),(1232,891800697821118603),(1233,98416425255046),(1234,1094498968963555482),(1235,1794246),(1236,118211594494102),(1237,157786428899360),(1238,132506319282349),(1239,10551929459065653248025),(1240,27808651491856696322809878),(1241,134156727935186),(1242,16926990841650492131688462),(1243,11806479192865420607517),(1244,9187573055923462897846),(1245,1085497268072095913),(1246,136905372786864),(1247,125359426732185),(1248,10589516532344294735897),(1249,10551803340134145040406),(1250,711654513233231905),(1251,127008023134358),(1252,12765709902292852490266),(1253,1026919682631098536),(1254,3579082731498653351962),(1255,127008022642771),(1256,16980394189),(1257,1544765462205054998),(1258,16926990841650492131721238),(1259,3210102781589172961294),(1260,1085494518957400233),(1261,55616491349509745386070151),(1262,37782916774043986778587184),(1263,14698029195),(1264,563003284097794077),(1265,1654919),(1266,616566985867709920896671514656),(1267,15101296673),(1268,126458535788744),(1269,10551929453568162258970),(1270,2515308503280075497729613917339700),(1271,1292580927314321433),(1272,66196141802114400741752854),(1273,1121523315976364201),(1274,1121529913046130869),(1275,119861130453138),(1276,127008761110663),(1277,1933451),(1278,16980222122),(1279,15436792013),(1280,1035953272983814344),(1281,12765561280205473407007),(1282,76171477315283916290687186),(1283,16174891181),(1284,3579078225698190778397),(1285,1139544312227045589),(1286,15101239456),(1287,1062974871553343688),(1288,139104395567249),(1289,1540340481685938263),(1290,8966135548799832473746),(1291,1418702609883824188),(1292,136905372827879),(1293,123709823361169),(1294,123708816728209),(1295,8892393559564879331360),(1296,15168397498),(1297,4612208486017445355549),(1298,34760011924705548257411097),(1299,1089970077414260850),(1301,16174678189),(1302,1139544860908806301),(1303,1135039062661112010),(1304,1094498968963571890),(1305,1540278906819895321),(1306,931024605758256125913531342870),(1307,1794261),(1308,10552235715936553009183),(1309,12765709898993713274909),(1310,139104395952309),(1311,76473708765682324488224968),(1312,3039579),(1313,1679495),(1314,73450582456316567458594962),(1315,3579082717203525926941),(1316,1693551380105429064),(1317,1139536064882999453),(1318,9298140884736309698590),(1319,5903674262249538699403),(1320,11806208973588706598929),(1321,1666456664415027250),(1322,1139540462862213293),(1323,1139543212715376813),(1324,1139547061408858332),(1325,11806353092076122865689),(1326,125359426822347),(1327,138555110105268),(1328,1085494518957547718),(1329,27808651491841852848709646),(1330,1666526483470770226),(1331,132506990485703),(1332,132506721984657),(1333,133606502359242),(1334,1135039057962213437),(1335,15503450247),(1336,103375628089504463476916294),(1337,1080983767805583387),(1338,8412584596254762442891),(1339,8892199941622528737425),(1340,139104395796679),(1341,4612208489316584226848),(1342,176478126571552),(1343,15503794342),(1344,103916332474506),(1345,136905372786861),(1346,127008761258150),(1347,3579082717203458818077),(1348,1414162721943117850),(1349,16980517065),(1350,8929215044004330766538),(1351,11437499272096353927190),(1352,9335137935332045422624),(1353,1414224295265525810),(1354,1026942225773822109),(1355,139104932995303),(1356,132506990420113),(1358,10588696840927222906902),(1359,16175136973),(1360,16175087821),(1361,10588723865274370228250),(1362,136904500240588),(1363,136904701657289),(1364,136904500150425),(1365,11806479192865622130720),(1366,10604134430),(1367,11806479192865622065184),(1368,1139540462862344349),(1370,1139543211641249949),(1371,139102986281117),(1372,864788446711185552),(1373,37782510941170765541015584),(1374,616566985867709920896671506464),(1375,10551803352778528759833),(1376,53199119357155448965939336),(1378,1679558),(1379,614471),(1380,1860049874197373015),(1381,968361341193633816),(1382,4612095881731566207007),(1383,1085497268139008167),(1384,127558852821207),(1385,15436792010),(1386,15436832982),(1387,132504775688363),(1388,111063963148427),(1389,8265123232005697019962),(1390,132506990256273),(1391,15503941847),(1392,8412701696994047139994),(1393,1851531),(1394,1139547061341651158),(1395,15503802569),(1396,14020088512500852293692),(1397,10551929453568162258958),(1398,1622031),(1399,125359158288584),(1400,1163403),(1401,1121529913046376658),(1402,1094495119531794579),(1403,1121528813870309581),(1404,139104396017868),(1405,136354475983053),(1406,851282596369686674),(1407,27808651491856696255627278),(1408,16980517040),(1409,284755528881373902946118680608),(1410,120960977199261),(1411,1105995),(1412,127558852468871),(1413,133055538421906),(1414,127008022683795),(1415,66497856761726133561622673),(1416,129757540204716),(1417,226507516444776),(1418,4243192539750297124886),(1419,127008761372838),(1420,1121530463137489065),(1421,1540294300586926102),(1422,5903674262249538740366),(1423,1540294300586926150),(1424,1040455773166420102),(1425,36574286205931623916429337),(1426,12765664862997775466522),(1427,27808651550416138681237526),(1428,4612095886679368613917),(1429,1794249),(1430,15503941833),(1431,9187564045975227646164),(1432,1139547610225057952),(1433,16926990841650492131713038),(1434,8892375604000712196296),(1435,1035930179346604093),(1436,134156727935154),(1437,12765561280206010277917),(1438,15503908939),(1439,8043744286519219970071),(1440,215421213946507966182341214239),(1441,309517654212968340240143351840),(1442,123615100291544634567647238),(1443,11806479223652350337056),(1444,14315123796898967068706),(1445,240186664156269352916145717279),(1447,14905419607257672720418),(1449,111829918476942290041921591),(1450,11409399883),(1452,11437499272096421175334),(1453,1117024664487215319),(1454,990912328102027403),(1455,127008760782983),(1456,1017922929676116106),(1457,11806479192865621934097),(1458,963870386017198219),(1459,1121528813870399654),(1460,9335137963375833579550),(1461,1040432129505370247),(1463,1049465171377447046),(1464,126458200121478),(1465,136905372827849),(1466,1080966175754780699),(1467,1585335794820972573),(1468,160949132097932079029763121166),(1469,132506319167658),(1471,810742502202261534),(1472,864790096045736000),(1473,138554908754089),(1474,133606166544550),(1475,133606233923750),(1476,1080966172868272179),(1477,1139543212379472041),(1478,1008893188419747873),(1479,1139547611231781052),(1480,127006881923171),(1481,225331384312115152915699851293),(1482,1121528814205984944),(1483,1139547610761617589),(1484,76472675437228434505547921),(1485,136905372410025),(1486,139104597450940),(1487,102814940921886),(1488,720662261773983880),(1489,108863530737809),(1490,37783212025555599678210098),(1491,6235720156976579199116),(1492,127555161276446),(1493,1121530463943147701),(1494,55919313131750608111542412),(1495,136902889349273),(1496,100616858067082),(1497,127008761233590),(1498,231455318769768),(1499,7121294485151041167390),(1500,626464157735231702525732356240),(1501,8892199937224012447774),(1502,127004197142558),(1503,136905372336297),(1504,139102986543292),(1505,918845935957803149),(1506,123709756276893),(1507,58035302359057819451506838),(1508,7084369463005371957271),(1509,9335156008563756302517),(1510,1026944424931451095),(1511,123709823377553),(1512,1581110),(1513,9298167906338033598497),(1514,9298276039463032750258),(1515,37783396492986990186774584),(1516,1067478468093370536),(1517,7084252339176946802713),(1518,9150666051474771034250),(1519,37783396492986988307562525),(1520,1116991675178483832),(1521,103371422700298190545747990),(1523,1794183),(1524,139104395591853),(1525,9335169527061702738093),(1526,1026944424931418269),(1527,1026919682631073959),(1528,1135040163111444597),(1529,106114953126033),(1530,8412710711340798935190),(1531,13688047119174080364604),(1532,132506721984681),(1533,132506654736553),(1534,132506654875817),(1535,810742502202146832),(1536,11437499272096421175318),(1537,1974501),(1538,3039519),(1539,981870484633411611),(1540,16309420259),(1541,86446239585456102966550542),(1542,9187564043226314096808),(1543,963853886832238615),(1544,711654509138894875),(1545,7896044219949998620695),(1546,11621863147636018077725),(1547,1008893188151312417),(1548,6863008500583537827867),(1549,8966144560948835467414),(1550,11437373169657520111647),(1551,11806208974138932191257),(1552,7564011834922329391252),(1553,5111707018198229858482824394784800),(1554,86742641432381656462999574),(1555,1121528813870416025),(1556,11585046203638290464813),(1557,68009641239055374371422353),(1558,74054565611136138632970388),(1559,55617266144289887205113992),(1560,132506654679185),(1561,837769598330101899),(1562,1035914785914888225),(1563,1414190210337841178),(1564,1031429878388105249),(1566,1670886045396910106),(1567,123617129618052973334986786),(1568,1008911879848984609),(1569,1794063),(1571,15503335559),(1572,127557711560790),(1573,14765744275),(1574,8560329705972183736487),(1575,1693419987324641335),(1576,12507342877675431010338),(1577,810742502202245148),(1578,131953476337832),(1579,1121530463808970936),(1581,139103321694361),(1582,111829881506892948957519927),(1583,1008911880251736097),(1584,1026919682966642856),(1585,16174915754),(1586,226507516444728),(1587,132505849667754),(1588,1049464069583937707),(1589,6862891410292029530143),(1590,14362001441),(1591,8966135553199758000274),(1592,1418650926796947470),(1593,18136064199188363872485390),(1594,132506654941360),(1595,623996740063539188497021026335),(1596,10551974491763392094230),(1597,56826044448500371395133588),(1598,73450656238788712510881960),(1599,226505905635360),(1600,1139536065151049873),(1601,12765583798204147130397),(1602,708177872841491411418101317646),(1603,129757540229293),(1605,1139547611231649980),(1606,1080950782457741345),(1607,72845935015996678770720913),(1608,1080969473886527521),(1609,864774697848676383),(1610,711652310518341665),(1611,14697521179),(1612,981883686357368922),(1613,1139543212379611305),(1614,8264843959342521901081),(1615,8265123235304366096417),(1616,869295894763380881),(1617,12765664863547799822362),(1618,124259512303754),(1619,8043649714780571410522),(1620,15503384711),(1621,1139543212044009644),(1622,34759975013187609233186838),(1623,61356379956211997005307926),(1624,66800715464475091397607563),(1625,13288743051),(1626,86446239720610821031845910),(1627,1022435325195247754),(1628,2398324453952576544793),(1629,8043618171433854951451),(1630,1017924576259162246),(1631,9150598488137263218840),(1632,9298140883638609731611),(1633,8043492068451037167649),(1634,14698463247),(1635,9297870667660967288857),(1636,47689867897405986416921665534679031834),(1637,67706967192906584519057504),(1638,1026944424796692625),(1639,1585335794821455904),(1640,188030850195478),(1641,1035947771532107803),(1642,132505983787153),(1643,1085491218207735953),(1645,14697603155),(1647,864778000075071521),(1648,7084387477404552478753),(1649,1135039062661095571),(1650,1187979),(1651,8412701696994047139979),(1652,55616380669045303061651592),(1653,1139531116342124698),(1654,1035933478015475745),(1655,58034269170230913495998497),(1656,7416311777693990502540),(1657,9150679567770338803846),(1658,309521584070576447956265164832),(1659,132506990493897),(1660,132506990633161),(1661,309521584070576447955862290461),(1662,133605830647955),(1663,1008889889078911009),(1664,47153494035810483368894497),(1665,1085497266125881482),(1666,1117025214041694423),(1667,702645114417717281),(1668,711654512695713825),(1669,14698160287),(1670,1040455772025569439),(1671,15906660550),(1672,131955624083656),(1673,12765561280206010277919),(1674,27808651527885493341773846),(1675,8043492070646436339745),(1676,864778000343957537),(1677,9298023790048297885727),(1679,8892312527214696603738),(1680,74962293182703810289180872),(1681,15200680130468276559932),(1682,16926990787607296603275286),(1683,9335169526511208825020),(1684,8043645193034236903457),(1685,96723215973969593341706272),(1687,1080987066340745249),(1688,9150593953745940783137),(1690,502641438239300500158173913110),(1691,1288047087694561297),(1692,160950038533970314825782403086),(1693,132506252083360),(1694,133053457252406),(1695,10551803340134145040398),(1696,963857191877664907),(1697,720663361889681553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36c0b5c54b1009 0x44c11e880b008a 0x13c1b983450f16 0x200c08f87d90486) (w 0x116029803b100e 0x2012027c63f0ca1 0x1c2206dc03b1672 0x1d2433d80010d92)) (q (w 0x31b42ec822f0dce 0x150c022880d0f5a 0x147c5bd40018fb2 0xd3415b878b100a) (w 0xec00085ab01b6 0x93a000c053100e 0xa046928b330166 0x34ac5a4864f04fe))) (q (q (w 0x16cc32940db968e 0xbcc2ec80470032 0x21840c7819305e2 0x19cc33b885102c6) (w 0x439584c101b6 0x1e24400839d0ece 0xcdc3d68c6d0fda 0x114406803b0b22)) (q (w 0x1f64405854300a6 0x201a000c11f11de 0x19ba000c00102d6 0x243c00040458816) (w 0x201428f802e8003 0x14ea029c0010076 0x2014029851f046e 0x312201dc0010076)))) (q (q (q (w 0xcca000c03b0002 0x14e22386a111c6 0x288a06dc13302e5 0xfd457741138b5a) (w 0x1dca08fc4370872 0xd4c639416b8732 0x404082868482e7 0x8be68b87da83d7)) (q (w 0x2c7c2448b3f0ed1 0x1f4c18387c0847b 0x1dd447387ba8487 0x21c08f8bce84bb) (w 0xb56257861484e3 0x211c42281a71191 0x21243f28753102e 0x283c2998a9f0ee6))) (q (q (w 0x23544ff8a6b158a 0x1b1466682d50516 0x12c424f8a0d095e 0x21c0f689bf0856) (w 0x1fa40d3875685bb 0xb5416e843685c3 0xc0e24f8ad285bb 0x29ac23e808311cd)) (q (w 0x6c3b98a73102e 0x21c181843507aa 0x10ac1cb803b086e 0xa7c26b849f137e) (w 0x333436282dd03d2 0x84575403b85aa 0x1f3a041c7bb0eea 0x1f7216ac817027a))))) (q (q (q (q (w 0x233c3c342dd9926 0x1e1c0978c708607 0x30044438aaa8653 0x10e41f0883e8663) (w 0xd262ba8b2e868b 0xa2c3aa85231321 0x1f4401083ab0d96 0xe4e1cc87e7073a)) (q (w 0x14640e78d0b0c15 0x21341ad89dd09ae 0x150c2c6828b0ae6 0x19dc37788610bba) (w 0x287c2b783930cea 0xc1c1ce87d10042 0xe643f3839f0f76 0x10445704393908a))) (q (q (w 0x13743aa8819028e 0x206220dc83509d2 0x17cc66784d7160a 0x19e43aa86ef0d5e) (w 0xd6c55589e10cea 0x287c2b78573109a 0xc1c1ce87d10042 0xe643f3839f0f76)) (q (w 0xe4c412444b908a 0x5f441f43938896 0x20d430d883e82fb 0x2062225c3931096) (w 0x279426e841b1656 0x84426835b107e 0xe643f3839d0fa2 0x112c41283931096)))) (q (q (q (w 0x5f61c9884b02fa 0x258465582651601 0xe4e64385fc84cb 0x20620bec17d1089) (w 0x5f43ba813d12b6 0x20d44468af88837 0x1f444228acd109a 0x112e010817d0eea)) (q (w 0xd4c48c85730671 0x2274551883f08a3 0x2b34426844b00e6 0x1dd40108835027a) (w 0x112e42287d102fa 0x19d417e812f0191 0x2abc4ee8755071a 0x15bc42684d7152a))) (q (q (w 0x22cc51384210516 0x30c4341858d0b0e 0x2141ed8533140e 0x256c4d384110a42) (w 0x1dd40108835194a 0x277c1d187d102fa 0x326422844b1032 0x21342b7835b0be5)) (q (w 0x135c27d843514ce 0x10443aa84d315c2 0x64440c812d025e 0x1dd40108835113a) (w 0x1bbc339885102fa 0x5f43ba80790cea 0x5f403c8774871b 0x20fc228884c8897)))))) (q (q (q (q (q (w 0x112c0c88b631546 0x1dd401088350836 0x32438a838d02fa 0x215a225c7d1108a) (w 0x292c5b989730a42 0x1d541a985730bfa 0x2d8c69c83a9109a 0x1dd401088350522)) (q (w 0x112c03987d102fa 0x1f440648715071a 0x138453f40c9908a 0x146429184ff023e) (w 0x6421c6c39703c2 0xebc0398a271992 0x47c1d8829b052a 0x20d428c852309ae))) (q (q (w 0x5f43ba812f0042 0x37c1868c24875f 0x26f439b884b157e 0x4bc1d783b303ce) (w 0x20fc1c6875506c2 0x5f43ba8835108a 0x3243f383970f76 0x25fc57c41e78fa2)) (q (w 0x79c4268845063a 0x79e06487e7106a 0x20241ea841b04b9 0x8403983450872) (w 0x1f9c3e8839702fa 0x2b9c570425d8192 0x1d5441a883f0822 0x4b409e812f1032)))) (q (q (q (w 0x20221a2c17d0eea 0x22041ea838d91ce 0x5f43ba8021086a 0xe321d7c3970f76) (w 0x1dd401083d507c2 0xe361cb87bb02fa 0x1d541d9c5731561 0x280c06d884d09ae)) (q (w 0x240c1d784011392 0xd140c8883f0c5a 0x36e010817d0eea 0xe3406d89a71031) (w 0x211412e8345107e 0x3243f381e7104a 0x1ed41d440c98fa2 0x79e1ca80c881b7))) (q (q (w 0x21b212ec9231601 0xc145bc4345878e 0xc140d68b32871b 0x4ac1fe8988875f) (w 0x112e1458b8a8837 0x28fa228c14902fd 0x34da235c4a9095e 0x78c05144738362)) (q (w 0x3ac4728aea88fb 0x134c28884d4896b 0x20840d7873289c3 0x6b416e45118ee2) (w 0x337c397876b05bb 0x16262148bc28abf 0x18da0eec1dd0fb1 0x210c3a8871106ce))))) (q (q (q (q (w 0x29b41d445b38fc6 0x29343b545d18fca 0x1dc431b87108bab 0x16ec62b45e38fc6) (w 0x38c24445e78636 0xc0e18189c28beb 0x300c28c8a8b11ad 0x56c0ae86828c13)) (q (w 0x14be2978bd88c7f 0x317a328ccb305bd 0xcac1db465799d6 0x69438246618532) (w 0x19be68487450ec6 0xb7207bc0fb01ed 0x78c33042dd821e 0xc7e14e831e83c7))) (q (q (w 0xf42330c1df1855 0x10ac2f243d18a56 0xee0f2803a8a57 0x262a1c6c1ad0719) (w 0xf1c69045e59806 0x1af60d38d388d23 0x11aa0bbc52502ed 0xc328446b8962)) (q (w 0x8f6241823c8a4b 0xd122cfc59f138d 0xf3c34843458796 0xf3e1f0859e8797) (w 0x36e03c829101b5 0x167e1958325000d 0x20ea328c1d30a31 0x1d7a1bbc37706e6)))) (q (q (q (w 0xc34439469192ce 0x1cae5af890a8e13 0x247429f47499642 0x4cc3a647878a96) (w 0x1ddc223894c8f13 0x33843e4478b8ed2 0x6ec64e872e8f5b 0x1bfe37f84c48f6b)) (q (w 0x15d42c58c690b0d 0x37c3d747fd87fe 0x1440c447ff8e5a 0x60a400c16702c2) (w 0xc543e9427384e6 0x2b3c29d48038e4a 0x30cc12b480b8a96 0x302c65d8190901b))) (q (q (w 0x116c15f85a890bb 0x219602b8166857f 0x1fa2164c2c90ca5 0x1a443bb48679a62) (w 0x90e12187a690df 0x1ee43f28307108d 0x22fe1838aaa90f7 0x31a477c0f319d1)) (q (w 0xd9c3ea48fb81e6 0x1112487c9170e86 0x20040c144458b7e 0x134c23184d49003) (w 0x24661ad8b4288c7 0x14be2b1852f0ad9 0xf261e486150da5 0x122a2b1c41319cd))))))) (q (q (q (q (q (q (w 0x15aa30ac2f511ba 0x2c0c3e348dd873e 0x1dfc3e187d10f92 0x248e54085689243) (w 0x1c3223cc4791669 0x6fc3a687dd037a 0x250e2dd8baa837f 0x259e06180c1116d)) (q (w 0x25d638e83150eed 0x1252228c0cd08a1 0x34644db4989943a 0x11e24c5c7630e7a) (w 0x1dbc3b989918a8e 0x1c7418a898a932f 0x13c156498b8ec6 0x13142ca80b30432))) (q (q (w 0x1da4223878b0226 0x127c3b3404f8eee 0x1a74173830f009e 0x1ddc57486ed0dee) (w 0x13e1cb876306ce 0xe942a1828b1751 0x21844c5804f0bb2 0x2ba437a86f30cf6)) (q (w 0xe5c3b18367128a 0x2ef43bb87790e7a 0x13ac46b84ff132e 0x25b2027c4d70ede) (w 0xaa45ef40b3919a 0xab61b38b9e8227 0x1bcc43089450bb5 0x1ddc26b877515d2)))) (q (q (q (w 0x1de43b982551322 0x21ba2ecc76f11ae 0x15bc37048cd872a 0x1b862c6858b0a86) (w 0x1d8446682ad0bb1 0x1dcc4c887770226 0x13c3af82550eea 0x235c3bc84eb0ed2)) (q (w 0x1dc43b784ff0e7a 0x140427e8d10809f 0x29e446b425587ea 0x1dc212ac2551806) (w 0x65c40a875114c6 0x100403986090342 0x141426b84350872 0x95641e825509de))) (q (q (w 0x2156c325076d 0x91a27ec0af0736 0x30443a145d9860e 0x1f8446b48cd8262) (w 0x301c46687c69317 0x26462bf8972919b 0x19944b6896316a5 0xc143ed49638da2)) (q (w 0x30643d749978e5a 0x1dcc0d387529387 0x27960da8acc93bb 0x111c58d89051675) (w 0xe4e2bd8392920b 0x33f21a4c3cd0691 0x68404f4a038a3e 0x288e2128880943b))))) (q (q (q (q (w 0x1c6c39781c10e4d 0x28a60dc874c8e37 0x28de51b8b2b07a5 0x150c3f588b30fc9) (w 0x1b9c4aa85dd0b5a 0x29e61f880a894c7 0x444179801900f6 0x197c453818f022a)) (q (w 0x107c53186350c4e 0x1e0c3eb87df0a2a 0x298e06f851305ba 0x18d432f822b114d) (w 0x1c9c06f8a630d66 0x8ae39187a90fd2 0x298e1f08ac510d9 0xa8250bca170681))) (q (q (w 0x1f8a540cb0104ba 0x9e0138029170a 0x1e1422e8a0312f1 0x9c3f1851f12ba) (w 0x2e5411b8c0c804f 0x6c43b9402996ce 0x9e254dc7e50e26 0x9e63f087050472)) (q (w 0x6c437c870f0471 0x15ac13cc279035a 0x14c689470f8cde 0x16b45a94ab1888e) (w 0xabe16582ae9567 0xe5c04289270fc5 0x1322493c3970f0a 0x278c3c24abf827a)))) (q (q (q (w 0x9e43374ac3872e 0x1f6c223869f11ba 0x1f9c56184010822 0xe6c3e087d90a3e) (w 0xe7c3b1870500f2 0x1f8c1f282230a82 0x9e61cb8785124e 0x1dc440289af0e65)) (q (w 0x20244d787368fb3 0xd9c3a848058eea 0x1e43b94ac39086 0x943674acf8e26) (w 0x1ce40d687768d9f 0x2cae203868a960b 0xc8c48f8a431551 0xb544d787349487))) (q (q (w 0x151c58449af8ee6 0x2cd63e787cd165f 0x119259cc3e5134d 0x88c0018cb7079e) (w 0x30244fc422393f2 0xe7c2af43cf965e 0x111c4f74b3b872e 0x205c3b98735135e)) (q (w 0x1413c8a43108a 0x2bc1e7839f0006 0x2cbc59c82230736 0x88c2568a008447) (w 0x214c42c43cf894e 0x6b407082fd1556 0x1dbc1e888130f4a 0x8543e58731123e)))))) (q (q (q (q (q (w 0x12c41e782170422 0x2bc001800504f2 0x3245838b248423 0x1f643168903015e) (w 0xc0028279027a 0x88c3b888150446 0x88c3e684b10422 0xe6c5f3849d073e)) (q (w 0xf3e56688148423 0x2cd442183d18ee2 0x12dc1e68af8894f 0xe7c2538c031516) (w 0x9e45218b3b17ce 0x88c00280030736 0x2b1455242118422 0x20f4601821107c6))) (q (q (w 0x2ec4bc42118446 0x10ac2c74223817e 0xf8e0d3874e84f3 0x129e62f849f1a31) (w 0xf8e3f083e30edd 0x317a25bc397094d 0x163e1cb8d19095e 0xaec4a688cd1879)) (q (w 0x10cc51742bb8546 0x162c04f84351812 0x26fc577842b085a 0xec64081a10b1e) (w 0xf8c68c8c5f0cde 0xe6c0b047cb872e 0x111c09282bb018e 0x117c170822f0146)))) (q (q (q (w 0x12a425884eb085a 0x31b40d0858f137e 0x346c01d80f1096e 0x34641f18c5f1902) (w 0x8426b83970cde 0x317c68c81ed0f96 0x1a9a092c3970cde 0x18a0b0c927034e)) (q (w 0x2224204806703ee 0xec05040678102 0x10da0fbc0850072 0x20401d809f00aa) (w 0x68409281f702c2 0xf8c3378d1918be 0x1cc25a4125872e 0x111c454416187aa))) (q (q (w 0x51403f819e8577 0xb86043890a828b 0x2d9a216c8c11555 0x14ea254cbef1076) (w 0x9241a144b7989a 0x1a9e48580008b1f 0x318c2038a0704ad 0x1f66039888c8f97)) (q (w 0x320a2c1cd0289 0x124a409c37b06fe 0x16842d28533017a 0x157429e45a18bbe) (w 0x29c44044853886a 0x220434783c307d6 0x20fc30181770822 0x1774146828f05a6))))) (q (q (q (q (w 0x21841d58a5b0bb6 0x1aa4356867b0d26 0x71c419879b0d66 0x79c3f38315097e) (w 0x10445f388e082ef 0x5dc28a84d7051b 0x79c3f381c713be 0x11644bc41778e6e)) (q (w 0x277c44786830c7e 0xf0c1a48a368787 0x5dc422884b106a 0xe6c06441778192) (w 0x5f43ba40c98f76 0xf0e580884482fb 0xa7414b8a3d144d 0x135c26e884d0786))) (q (q (w 0x229c0be4297908a 0x19ec31a83ab0502 0xc1414b85150d66 0x79c3f38737038e) (w 0x5de06481771032 0x315c4598b830541 0x212c4de85471506 0x79c3f382fd062a)) (q (w 0x2e0c62b4297907e 0x2a0c45989350542 0x151214ec9bd0a8e 0x176c2ee846d0d7e) (w 0x1abc28a829d1096 0x24ac33b867910c2 0x1fdc21e843f052e 0x1f9c39b81c71066)))) (q (q (q (w 0x21140bb871503ce 0x27842da4297907e 0x190c30f86d90196 0x11bc05385db0d0e) (w 0x145408a81171096 0x1fdc21e843f053a 0x218401982031066 0x19e435786770c46)) (q (w 0x71c38a883f1256 0x5dc42282970622 0xce0f387e70e6e 0x29e0f3829d107d) (w 0x17d208bc3db10a5 0x276429e87bb07aa 0x1cc224817c82ef 0x157421a843707aa))) (q (q (w 0x20fc682880902ee 0x287c3398693106a 0x17742a1858d046e 0x70c495867710c2) (w 0x212c0f387e70e6e 0x16341508033104a 0x177450f85430aee 0x19dc43080a71096)) (q (w 0x1cdc38a81c31256 0x322053c1e70fce 0x1cdc0538177860a 0x29e42281e70fce) (w 0x26245e6839b10b9 0x246c3dd80e11012 0x146408f8073071a 0x841d5867310a2)))))))) (q (q (q (q (q (q (q (w 0x20d413887750fce 0xcc28b88248407 0x201424e8d04852f 0xa5c14688190262) (w 0x1dd410181df0eaa 0x19cc4288ce504e2 0x1cdc01088350756 0x209405381e70fce)) (q (w 0x182c42542038066 0xa5c377828d132a 0x1d544db83670cea 0x1f9c010883503be) (w 0x15bc580884d03ce 0x80c145858b0aea 0x29c019882519ca 0xa2c01988251a76))) (q (q (w 0x1cdc0bb88450406 0x148a019c1e70fce 0x159a053c1ed0076 0x15d412085331572) (w 0x148c577865b08f2 0x29c2578a0d137e 0x211441f81e70a2e 0xa820bbc8350066)) (q (w 0x162c218854b04de 0x26fc2ba8a9f080e 0x211441f80a702ee 0x5de01981e7106a) (w 0x32208dc1d70235 0x20d4531880901d6 0x1132064c83f0066 0x121c28a8ccf08d2)))) (q (q (q (w 0x19cc3548b4718a2 0x2134317885111c6 0x26f458081931096 0x1e6c14582810192) (w 0x1f9c01088251066 0x298c40480a503ce 0x20fc6728c470d06 0x20d40198177108a)) (q (w 0x135c14688188193 0x20940108515199e 0x34f43e841d782ee 0x19ec1d58aaf060e) (w 0x1f9c01081d70d66 0x20fa0ebcce503ce 0x80e41a8033184e 0x212c0eb8ae51099))) (q (q (w 0x20d4019817714c6 0x211441f80c90406 0x2c0452a8a808193 0x2b8427041d78ae6) (w 0x14cc29b8573022e 0x15b42b488890a42 0x269c42d808d18ce 0x21144ad841117ce)) (q (w 0x3240c58177106a 0x18d41cd8082822f 0x137455d86b31242 0x15cc4268083999e) (w 0x2204046880913f6 0x62c41289e3086e 0x211440c80790522 0x32438a8117107e))))) (q (q (q (q (w 0x79c3f381770042 0x62c04188248407 0x45c40c80790522 0x5dc01080c90e2a) (w 0x2faa010c1e70fce 0x2022041ca810716 0xa74041884d0042 0x79c0648845107e)) (q (w 0x20d4101840710da 0x10044e440218066 0x86010817c8067 0x1e12064c3071695) (w 0x4061cb81050202 0x125420388810e65 0x260c25d41058e62 0x14ea08bc5731516))) (q (q (w 0x15920bbc5870aba 0x95c0bb85330b0a 0x8c112839d0142 0x10dc47e839f1862) (w 0x226c6728c47010e 0x5de39a87330047 0x226a0becb850041 0x820f3c3d307b2)) (q (w 0x5dc38d42038696 0x68467f8c950746 0x9ec5ac41778e5e 0x2b7c39942418552) (w 0x9c6518802084df 0x1ddc38b81b3104d 0xa3619382e484f7 0xa5e39a80e30f71)))) (q (q (q (w 0xb6214ec0df0209 0x13bc26842a18a62 0xc462d4802085b3 0x2c421a5c3990ebd) (w 0x135c4b143c3872a 0x317460281948863 0x8221ec0eb027a 0x29dc60b443f916e)) (q (w 0xa7460744498342 0x11362238b92853b 0x12bc337804f03d9 0x11a64ee87e483db) (w 0x29a0f6c1ed1a31 0x317c2348d1907c6 0x5dc5e443e38cde 0x5dc393446981c6))) (q (q (w 0x11be4d787e488db 0x12ee37e81ad0df1 0x12ec0e181b10e39 0x28142e089b28363) (w 0x145e47f80208977 0x8229bc51f1285 0xacc010445788ae 0xade15b80208567)) (q (w 0x8215cc2b90041 0x1704010453d8b76 0x159e2df80208a8b 0x822d1c5a30041) (w 0x169c01045a58b4a 0x147e28f80208b4f 0x822d4c5910b95 0x167401045b59142)))))) (q (q (q (q (q (w 0xb162c882c48b3b 0x822dbc5b70041 0x115401045bb8b7a 0x117e2c8845e88ab) (w 0x82233c59108cd 0x116c010445d88ba 0xb0e2c882c288b7 0x822dcc5b90041)) (q (w 0x164429045bd9302 0x16fe4d280208a43 0x822e0ca0b0041 0x21ac01045cb940a) (w 0x187e3d080208c17 0x8223bc4770041 0x1644546462394d6 0x190e36d80208c7f))) (q (q (w 0x261232dcaf50041 0x164451f46838b22 0x1afe2c88a588d1f 0x8201ac0350041) (w 0x291401042cb8596 0x31606280208db3 0x82122c2450041 0x16445f546db97aa)) (q (w 0x1bf62c88bf08df3 0x8238ac591106d 0x2854010471b971e 0x1d5660d80208e6f) (w 0x823bacc8b0041 0x24bc010479b9276 0x1eee4fa80208f43 0x823e8cc6f0041)))) (q (q (q (w 0x26e4010464d8c9a 0x1fde60480208fcf 0x822e6c5910b99 0xaf401048059366) (w 0x20262c88856857b 0x263a295c5910a55 0x33cc01048198b22 0x11962c88464904b)) (q (w 0x82419c59112b1 0x1644196483599fa 0x20de2c8897e865b 0x8241fcc7d0041) (w 0x26c0104845970e 0x179e2f380208137 0x11aa425c5911615 0x2bcc010446b8b22))) (q (q (w 0x118e2c88462909b 0x82429c9670041 0xafc0104445888a 0x215e5018020857f) (w 0x82157c2af0041 0x16440414027804e 0x16462d080208107 0x8225dc4bb0041)) (q (w 0x225c3e740218a6e 0x7160e381c48a6f 0x2f2a29acc150a69 0x85c2fe85fb0afa) (w 0x2d40b38184842f 0x209c641875682cf 0x168647681948afb 0x1a3a2fdc50115f5))))) (q (q (q (q (w 0x1a3e1e683c7093a 0x18fa42ec99b0c7d 0x18fe1e6840b09ee 0x11f2435c1cf1789) (w 0x120420d4897807a 0x4a41db4481879a 0xb6e16d83349143 0x246219ac06d137d)) (q (w 0x2582454c28b0ade 0x159c298858b18c2 0x15fc67c45319016 0x15fc52b821509e6) (w 0xe2e1c586f89017 0x1be245bcadd037d 0x25cc3f146f9870e 0x17e42dd81c907a6))) (q (q (w 0xf4c4b988209183 0xf4c4b9871091c3 0x16ec10a88e11182 0xa541c5857f0bf2) (w 0x2fa42bf85fd0a12 0x23862bf83b49183 0x284447088c1037d 0x2a2c28083d29183)) (q (w 0x17f42fc85bb1182 0x1ba41c5857f042a 0x68459845bb8afe 0x16ec18e88b68dd3) (w 0x2dcc52548b78afe 0x15fc45b82151183 0x1ba445b8ab70b76 0x2ad2374c2150b76)))) (q (q (q (w 0x22de2bf82151182 0x1be2460ca6714c1 0x17643f146f9916e 0x318428b88410a2e) (w 0x85410682131602 0x17e42d588b70dd2 0xed42bf83870df2 0x28243b043b58afe)) (q (w 0x43a187c70f92 0x25dc3e645d985ce 0x25241d446f98a42 0xd644b686630ce6) (w 0x15fc66987510fc6 0x202c47083b50dd2 0x1e2440743598df2 0xd644a0838a8dd3))) (q (q (w 0x10940ba853086b3 0x1a2438d85e50b0e 0x17e423f850d06b2 0x2fa413685fd1016) (w 0x9540bac3b50afe 0x8544c888d684db 0x15fc52b817504da 0x317c66a8b8c82eb)) (q (w 0x1e440d9800e842b 0xd6607e879084db 0x14242838a8b07a5 0xe0c47a438b842a) (w 0x8541c5881f1872 0x62c2828823042b 0x1d2c55887428717 0x1c94482872c876b))))))) (q (q (q (q (q (q (w 0x6c14e83b50346 0xe5463687b5072e 0x13bc26b818b1a32 0x1d3a1dac18b0f6a) (w 0xed20d1c7310346 0x1ed428081a3092a 0x6bc1c541a38316 0x141410a87350346)) (q (w 0x11b20d1c18b0346 0x8521c5c71d0732 0x68c0b585050732 0x1f8c2a6853a82d7) (w 0x1f8458a83d30a36 0xc144cb87230436 0xaa41738c0105ea 0x7740e38be2876b))) (q (q (w 0x11a41da865d0d32 0x6a1dacc6d05ce 0x1eb41da8469873e 0x141c27d85090716) (w 0x14140b5855f0346 0x5ac1ce855e8717 0x7121c5c5050716 0x11b43f087dd03ce)) (q (w 0x142428385050abe 0x207c0f341c58716 0x11b40e28cff038e 0x14241c5816b0abe) (w 0x28a20b5c5050a0e 0x2f6c3ee41c5838e 0x1c120e2c46d038a 0x1c9c4c581b70232)))) (q (q (q (w 0x5ac0e28d190e8a 0x2d94028819e8233 0xb9c0438071013a 0x1cc40dc874e80a3) (w 0x6841fe805080e3 0x34642348d071a32 0x46403888d7092a 0x1460b581c50a02)) (q (w 0x142038c0e31209 0x1c43b041198732 0x1cf424a8c6d072a 0x4643b7871d0ed2) (w 0x68c26b84ef0a02 0x1441cb801b02d6 0x4660dd876a80e3 0x68c0b580710732))) (q (q (w 0x241c58d407180a2 0x6a4411416b888e 0x87c17a41a38ea6 0x1f8c0e087508373) (w 0x6f43ab41e79042 0xb6432b438b8e2e 0x20d405e875485b3 0xb0a138c6d904e2)) (q (w 0x16b43ae43b585ae 0x2d6449e8c5c87fb 0x141e5fb8ab289df 0x1e1222fc47508bd) (w 0x2cc64145099a02 0x1f3c3a987b90a6e 0x14362238a328167 0xe9a298c669104d))))) (q (q (q (q (w 0x261c3f543a7860e 0x29f41d3457f921e 0x1b6660188308caf 0x20437cccef0f21) (w 0x118c23347318ad6 0x19f402d8199177a 0x1dc44408025017e 0x2fc012867d00b6)) (q (w 0x3de07b8af1004b 0x3dc084c6cf0211 0x9421c40f7817e 0x10d2012c0f70922) (w 0x2b636c80ad110a 0x42207bc4150d01 0x1a02084c48d017e 0x3ee05f810901f6))) (q (q (w 0x3ec2a08ca903fd 0x602015c02b017e 0xaa07dc05500be 0x1cc438402b8a4a) (w 0xf5422084370916 0x15aa084c0af0826 0x158c27883f91742 0xe5c08481a1024a)) (q (w 0x3741cd888b0db2 0x960158491004a 0xea2084c1b50fc9 0x944fb419992fa) (w 0x960158491017e 0x12441038467107d 0xb4012820b0412 0xfe636c80bf0056)))) (q (q (q (w 0xfe40ff839b1949 0x2fc015802d004a 0x2fc367810c804b 0x243c3e04025804a) (w 0x11d4380402b8afe 0x1234012402d879a 0xfe60398afe804b 0x11d63b081af0e49)) (q (w 0x12463b481af0e59 0x3ee0d080fb18bd 0x2b64204805502dd 0x9202ac6d90102) (w 0x1b3c085416f873e 0x42e0b780bf091a 0x824103820b107d 0x2fc208841508ce))) (q (q (w 0x9408580f901ea 0x67421b410b8db2 0x2b2012c10b004a 0x41c086848f0932) (w 0x29d2056c3970006 0x32c40c241078db2 0x1b644c4406980d2 0x43636c87fc8217)) (q (w 0x23520b7c6d907a5 0x1b6446b42098db2 0x102636c886c87a7 0x1252233c6d909e5) (w 0x1b644ca448d8db2 0x125636c89be891f 0x32279c6d90b95 0x1b64005400d8db2)))))) (q (q (q (q (q (w 0x1e36c80068017 0x2be2292c6d91549 0x1b6454a45418db2 0x15fe36c8aa88ac7) (w 0x292a2e5c6d91325 0x1b6435a47018db2 0x1d3e36c88ca8d6b 0x2fd23aac6d915dd)) (q (w 0x1b6419c475d8db2 0x1dbe36c87e68673 0x4e2362c6d90d89 0x1b6412641398db2) (w 0x1e2636c8a0e849b 0x309a3d6c6d91395 0x1b6457047e18db2 0x1bae36c86ea8fcf))) (q (q (w 0x29723fec6d91a09 0x1b64275480b8db2 0x207e36c8bec89d7 0x8e227fc6d909fd) (w 0x1b6408f42398db2 0xee36c803a823f 0x3202090c6d90241 0x1b6463048318db2)) (q (w 0x106e36c841a906b 0x11aa41fc6d917dd 0x1b642cf446b8db2 0x11e636c84788b3f) (w 0x186a1e4c6d90791 0x1b641a4461b8db2 0xabe36c82ae8693 0x204a254c6d90951)))) (q (q (q (w 0x1b6405348138db2 0x7de36c81f6814f 0x3332436c6d9146d 0x1b6425d48718db2) (w 0x1a3e36c868e8977 0xcd2240c6d90901 0x1b6413843358db2 0x1b6636c8bcc84e3)) (q (w 0x45221fc441087d 0x221620f811114f2 0xf5e1de83bf07ad 0x22042c584270811) (w 0x22de1ce87649117 0x1ca2465caf70a49 0x165411c85eb183e 0x19ec36887470fe2))) (q (q (w 0x1a6c34a84e509ba 0xee407587c5164e 0x17ae1de83bf0776 0x1f1618282810755) (w 0x23562b1814b0305 0x231e18388c70755 0xefe1de83bf12d1 0x235e28f8aa1055d)) (q (w 0x23861de83bb157d 0xd0c1248c6310d9 0x1fbc36b86110552 0xefc36a86a311c2) (w 0x2b9c2b148ed91ae 0x4b409784d30e8e 0x23843f7841111da 0x235c1df86d50d46))))) (q (q (q (q (w 0x1d1c0d487f091db 0x1fb42b184eb096a 0x1cc21a888107b6 0xee4208895b09a6) (w 0x33144b748f5877a 0x1fb433880eb07ca 0x4b40ae8adf02b6 0x1f0c1de83b911ea)) (q (w 0x22d4394415d91da 0x6cc0d587d70fe2 0x17ac3eb447388e6 0x9743058a690ff6) (w 0x19c4068800d0a96 0x1c1c6728253188e 0x2bb40c981a108e6 0x2c9c26b88ed0f86))) (q (q (w 0x1d1c34d86350772 0x1a5448184c90262 0xeec24180eb19a2 0x17ae0ae87ef077a) (w 0x19c40688c310019 0x11cc3838ce504a6 0x2c3a239c4d70342 0x1f141d4872906a6)) (q (w 0x5bc1ca80d30fae 0x1c1c672888d0ce2 0x12d403980790502 0x17ac1f283db08e6) (w 0x132409681310e8e 0x135c33d86351206 0x3344593869b0d2a 0xeec1dc848301d6)))) (q (q (q (w 0x1fbc47687c3077a 0x137432a40d382ba 0x12343fd87f10abe 0xef41dd85410812) (w 0x1fb41f08395158a 0x23b43e1818b01a6 0x22dc069c15d0fde 0x1fbc59487468263)) (q (w 0x30430f85bf030e 0x1fec0b782c1016e 0x99c134810d0db6 0x2c44124821302ea) (w 0xeec28b88c10052 0x4c43e1851f05ce 0xa42ba82ae8053 0xef41dc84848053))) (q (q (w 0xa41df86d50d32 0x150457b86be816f 0x12743fe41318ae6 0x4c43fd84dd0fe2) (w 0x2b7c3f784c309ae 0xef41dd80b70fda 0xa41df86d50d46 0x15042fd86be8053)) (q (w 0x1b441eb87fb0ae6 0xef41dc84850d2a 0x1f0a05bc7ed0ff2 0x34c3b28029073a) (w 0x21f447885628053 0x1d72069c4570822 0x22243e5815f0176 0x115c069897910fa))))))))) (q (q (q (q (q (q (q (q (w 0x15b4096858e81a7 0xa601487f282bb 0x1d220c3c51f1441 0xa43fa42698a3e) (w 0xa41cf87aa8053 0x258441a8b00877f 0xf5e28f89d90f36 0x1fca22bc2131761)) (q (w 0x1fb2239c7f511ae 0xee61de83b9090a 0x1a8403988e31216 0xef41dd88e10d3e) (w 0x1f5c1df8765036a 0x1fc401487ab072e 0x2b9c3f343bb8fe6 0x6443a3812d077b))) (q (q (w 0x1a6c31a8c431a7e 0x1fbc2088adf0772 0xefc3b281b50776 0xa43d583970fae) (w 0xe6c3e187f30fe2 0x11ca014c0290f56 0x120c014861b016e 0xee64058880816f)) (q (w 0xa43fa80b70fda 0x147c44840298fe6 0x2dc28f8998816f 0xeee1ff82ae816f) (w 0xf1c12243bf8a3e 0x1e8423b889f0ab6 0x188c29782b30f76 0x8ec28f83bf00c2)))) (q (q (q (w 0x18605b817d0c16 0x168a159c51f0a59 0x11ce28f82f90bbe 0xbe41eb84570db5) (w 0x5f428f84730566 0xeec03080b70c16 0xf6c0b740618a3e 0xf6c01a816e816f)) (q (w 0xace03085790a3e 0xbe61ed840702dd 0x18415985c10c46 0x188c17c80608567) (w 0x95a1ddc51f006a 0xbc3e8839b0012 0x163432182370542 0x2a141fb83df048a))) (q (q (w 0xacc030851f078e 0xefc1dd826b0ac2 0x12d400d42378596 0x14640cb81a1177a) (w 0x10ac1ea8b2b0736 0xf8427e816f15c6 0x8dc21b80730a3e 0xefc1dd856100c2)) (q (w 0x16d418841978596 0x2b8c0cb8b2b0882 0xb2c11b816f07ca 0x642030c51f00c2) (w 0x11642e5419790be 0x40c07f88d2846f 0x134c210815e8207 0x9161ca87e482bf))))) (q (q (q (q (w 0x17f2135c08b1261 0x10442de42a18e02 0x33e22780ce8567 0xbd460e80470591) (w 0x18d432f89eb15d6 0x6ac3b142c98052 0x6c60d887270e0a 0x137466788bd0bd9)) (q (w 0x136c26c89ec8597 0x42c38c43bb8052 0x331c0d781ab1052 0x70c49543bf8ef2) (w 0x113e3b7884287bf 0x188a22bc51f0e55 0x11ce1578579080e 0x147c22d803509e5))) (q (q (w 0xd457181fa806b 0x147c15783ff08ae 0x147c4ae890a806b 0x894106880c8907) (w 0x164418888450572 0x7ec22d82bf057a 0xffc22b80350906 0xd6239851f055e)) (q (w 0x1f743ed84dd1399 0xaf61ce877283f7 0x19cc0b18c1d0d4d 0x1cc14382810756) (w 0x120e5628408857f 0x1cd400084f387c2 0x13f63dc80df01d6 0x145e0c988c51235)))) (q (q (q (w 0x21ec3dc82bf09fa 0x2c7215fc83d0746 0x6b415e41cd839a 0x159c40242bd8e6a) (w 0x16ac2d144bb8976 0x14b62748cfa89fb 0x1dcc4ee8a6d0c55 0x108c293455b9092)) (q (w 0x1e5c2ad816d05a2 0x18b4377862914da 0x1d4c42489b7045a 0x64442886730ba2) (w 0x156c12f83a30ee6 0x64442886730ba2 0x1b1a116c7730746 0x107402482630c0a))) (q (q (w 0x5b42f980b1002e 0x1bbc0c78a3b098e 0x19d4428869d0c52 0x5e01484e50ce6) (w 0x34fc14082851225 0x1f3c3b9812d1546 0x27740ad85370ea6 0x2c60a581550fca)) (q (w 0x69441188710e25 0x1d4c3b98c8d0352 0x97e42b883c82db 0xaa40758a9d13d5) (w 0xe5c33f87b9100e 0x1dcc05d812d0162 0x20f40ad87cf02aa 0x5540a5816d04be)))))) (q (q (q (q (q (w 0x56e22e89790163 0x7440e585370331 0x98e1cc87e484bf 0x1692168c3991921) (w 0x6d4122441d94be 0x184454942458ee6 0x212436b856906c2 0x119c2cd87530a56)) (q (w 0x2cb428d87e702de 0x56c3e78009194a 0x2c426584530882 0x312c20889791102) (w 0x56c3e782a90162 0x14046895a86c3 0x269a211c39d0012 0x586220895b02c2))) (q (q (w 0xaf441186610929 0x1dcc0b0824502da 0x2c41ca87e5073a 0x1ee422c88070172) (w 0x20f205cc4230736 0xe7c3dc824586c2 0x144ad808d0172 0x2e412242bd8012)) (q (w 0x5b45ba822c848b 0xf6c1cb87e70fca 0x148426b87b90e9e 0x9144d38073010e) (w 0x10444ad8ca51896 0x2422980b9057a 0x2c44bc815b0162 0x31e446787948163)))) (q (q (q (w 0xcac1928c548173 0x208c09980b282b7 0xcdc0e581d30ea6 0xed4610857e8267) (w 0x350a0b6c0cd018e 0x70428a41d183a2 0x1d4c1cc87e51126 0x8b6030883c8383)) (q (w 0x2c40e082459046 0x146425784fe8383 0xd865b08998857b 0x24002883d0a3e) (w 0x97a211c39d076b 0x108c1ce819f0342 0x19ec07783990fca 0xd840cf425f8d66))) (q (q (w 0x1f3c62e81330a36 0x14223883d073a 0xe6405888170012 0x1bdc40387b901de) (w 0x72c1da819e8267 0x3bc12f839d0382 0x60c22f816c8383 0xea4495835310f6)) (q (w 0x33415e88230392 0x4cc3398a510ea6 0xe740cf87cf076a 0x7444be87130162) (w 0x5b607783990fca 0x224c63f81330381 0x6840e581d31046 0x17da099c0b102da))))) (q (q (q (q (w 0x3340e58181085e 0x16ac42484d71126 0x1abc2ed8ccf0a2a 0x24ac33b867910c2) (w 0x208c423887b0392 0x1c4c24f8409094a 0x2c440b813303a2 0xe7c07783990fca)) (q (w 0x224c32888228267 0x4cc0a180b109ae 0xaa4223853482db 0x2c440b883d10ae) (w 0x2c3441e41c18f9e 0x21240e081cb900e 0x140a981d30412 0x1ee409981430ea6))) (q (q (w 0x98a0e9c16d073e 0x72c09942099a5e 0x214c22380b28397 0x70432b8849108e) (w 0x205c1cc87e50a6e 0x140a9812d0162 0x72c3dc81430ea6 0xe7c09981430412)) (q (w 0x2ce0e9882302da 0x333c42482030971 0x17d434986a9102e 0x201c002899907aa) (w 0xd41cf87b90e6a 0x2c405980611046 0x1fdc030882305a2 0x4ce05980b1107a)))) (q (q (q (w 0xaa434d83050f31 0xe643e78a330fca 0xe7c1ce87b9052e 0x201c22380b30e6a) (w 0x54e05888170266 0xaa418289d31635 0x70618283de82db 0x271c590844114a5)) (q (w 0x7043f241cb907a 0x1b5c38983990cf6 0xaa441e81cb05c2 0xe7c3dc839d0f9e) (w 0x14099815301fe 0x27a059c0b30e6a 0x146201dc03b066a 0x2c41164133823e))) (q (q (w 0x1cd4182863882a7 0x77c38981e10fca 0x74e11c87348397 0x1dcc40b8acd0f9d) (w 0x1f9405880b30413 0x65a12fc39b072e 0x98e3b9897d159e 0x2cc002808d1215)) (q (w 0x11ba15ec83d0012 0x1dcc40b844713de 0x42c15e42d18e6a 0x2cc05882d1100e) (w 0x316c1cd839702a6 0x2a6a12fc25f1092 0x97c0d687350d8a 0xe5c3f280b30ee6))))))) (q (q (q (q (q (q (w 0x1dc03a890084bf 0x1e5c16a8195164a 0x176a03ac0eb102e 0x60c37e836f10f6) (w 0x1b7403a81490c92 0x1a5434986351206 0x140c22383330d36 0x125440388470832)) (q (w 0x205c052849f0962 0x1ee405987730162 0x76c066815304be 0x211a03ac6c50e26) (w 0x207c28c40778272 0x21241fe807683b7 0x1cd412f87b90a0a 0x76c403844700ea))) (q (q (w 0x1464058881702a6 0x1ee403a829d0396 0x1d6059877304be 0x238c03bcb1b102d) (w 0x1d4539818f0c5e 0x72e05987730162 0x72c40383b91079 0x127c0b588068397)) (q (w 0x1c4c418884909ca 0x205c0e58c8d034a 0x1dcc03a8a730ea6 0xa720e5c0b10166) (w 0x72c0758807093e 0x8220e5c0b30ee6 0xe5c3f2884913ba 0x1ee41cd80b10166)))) (q (q (q (w 0x36a0edc0750396 0xe5c3f289dd0a6e 0x1d453981cb0f72 0x1cd441887130162) (w 0x76c059877301c2 0x8260e587b90736 0x63c31788e31635 0x1dcc53988170412)) (q (w 0xe5c3f289dd0162 0x2cc03a81cb0f72 0x76c347848c80eb 0x1d60a98075100e) (w 0x243fb8b2b055d 0x10fa0a9c39b107a 0x1f3c19f83330546 0x16dc3ba8a2d06a6))) (q (q (w 0x135c44984dd1092 0x238c3168665102e 0x214435485150c5e 0x76e403882313d6) (w 0x315415c853d0519 0xa6444b42099026 0x3342bf806d0412 0x1c4c3a9832f1942)) (q (w 0x6cc0d487e50e6a 0x2c40ed81b5035e 0x54c3dc80751046 0x1072104c0b30ee6) (w 0xe0c67480bf017a 0x2f610781e3007a 0x135c42483831771 0x21443548515199e))))) (q (q (q (q (w 0x1d4c38981b313d6 0x2bec4c640bf9412 0x151428580bb19d2 0x315415c82e50ace) (w 0x33405f80bd1026 0x824504875303b2 0x2c440b80751046 0x1dcc40381530f72)) (q (w 0x2ec63d40bd8166 0x32841bf8041076e 0x33400280bd041a 0x208c504875303b2) (w 0x1ee4058881700ea 0x2cc3b9880702a6 0x333c16683ba817b 0x218435485db0a2a))) (q (q (w 0x23ac317885107d2 0x174a05fc9eb11ce 0x169401f847f0e02 0x5fc06080c30146) (w 0x1c4c149806b0312 0x56c40980bf0366 0x2f417e832b064a 0x334423882f03b2)) (q (w 0x208c1048a090ea6 0x1ee4058881700ea 0x2cc3b9880702a6 0x21ec0da80be817b) (w 0x211c3dc882f0fca 0x6bc18680be82b7 0x211c0ad80bd0e6a 0x205c41788070412)))) (q (q (q (w 0x208c05987730162 0x2f60a987b900ea 0x333c16683ef0775 0x1aa42ed85dd0a2a) (w 0x2754317885110c2 0xcfc3e740bf831e 0xeec15185b505a6 0x17742d583ef0b4a)) (q (w 0x18bc33288610bb6 0x20bc00480050c5a 0x137442380bd08b6 0x2c440b80751046) (w 0x56c3ec819082b7 0x2fc06f87350812 0x205c03a8823108e 0x2cc3b9882f0162))) (q (q (w 0x56e05e81530f72 0x102434684190805 0x3a402487350c0e 0x63c0c884c701be) (w 0x1acc35486350d3a 0x205c3cb80a50a2a 0x1d441180b30ee6 0x1022024c0290162)) (q (w 0xe540ec8167085e 0xc341c185fd0e6a 0x13740ad884910f6 0x2402484d71126) (w 0x208c05980b1102e 0x211c05e87b900ea 0x271c41e404982a6 0x1cd405e845b01e6)))))) (q (q (q (q (q (w 0x208c0598773035e 0x1f92024c04900ea 0x1dd41a9838310aa 0x145466784d71092) (w 0x267442887530d52 0x56e0d780df031e 0x1240ad84a50e69 0x205c0a987b9017a)) (q (w 0x208c05987730162 0x116c47d404980ea 0x54e0148604817b 0x23ca0adc0290789) (w 0xa434341d98052 0x97e01485fe8413 0x2c0a09bc029026d 0xa45a2428d8052))) (q (q (w 0xb46014833a857b 0x4d2125c0290495 0xa432941358052 0x2a601480a885a7) (w 0x2ba014c0291109 0x62c3da432f866e 0xcee0c588cc866b 0x462056c0090159)) (q (w 0x62c0924119866a 0xcd642589c6824b 0x180219fc2811225 0x2a8c69f43b580ae) (w 0x1d4c35e87128777 0x27aa1e2c7e50f9e 0x2f121efc0eb11ca 0x10ac43644038342)))) (q (q (q (w 0x180426980590ad2 0x32f21dac3b50826 0xed40ff83b51896 0x97c0ec44138842) (w 0xaae17885af0556 0x10761df849f0e75 0x6cc38c806d1439 0x10865e987791052)) (q (w 0x108e3f5829f1091 0xf446988131141 0x108c21080a3010a 0x6d43f5806d0342) (w 0x1c640d7873b17a6 0x1de420e88290366 0xefc204873a8147 0x1740cf40a38146))) (q (q (w 0x15d44fd87ca877f 0x10861838a34883b 0xc9c3f581c70755 0x2e6c34d87a50cf6) (w 0x207462b8b1f05fa 0x21b4157847b0e76 0x186c4148a830afe 0x5bc1ea89bd0516)) (q (w 0x343c29c442387b6 0x21244848a190846 0x10be11c873a8847 0x6b441186c50e69) (w 0x1dcc4ee8a9b036a 0x242c057443f8fca 0xd7c61b85f288a7 0x4c26d80a888b7))))) (q (q (q (q (w 0x454088851507e2 0x11c32e86250d5e 0x6bc59982f113aa 0x4ec014404781be) (w 0x63c45385150026 0x189430786af022a 0x2732009c0df035e 0x93c09d84db0b26)) (q (w 0x1874327825f02b6 0x2ac23880cb0c32 0x45408883f3002a 0xb4a00ac2cd035e) (w 0x6426d83ef0556 0x63c45385150276 0x188431388510d66 0x177417982cd002a))) (q (q (w 0x4c372865d12aa 0x560d780df008e 0x2f9c00cc4110825 0x82c46a85d48053) (w 0x3641868c470dc2 0x25143bc877700ca 0x15dc44f8bb716fe 0x31d458089bd003e)) (q (w 0xa7c2c58c310036 0x1dcc288839714d2 0x157c5568c170232 0xe6400fc10f0342) (w 0x1f8a023c513035e 0x11c0e287e50046 0x7c0e3810f0342 0x3102011c513035e)))) (q (q (q (w 0x6bc00f80230732 0x1dca00fc513021e 0x16a2011c7130366 0x12ec17280bb185a) (w 0x2b401289a304da 0xdec06a83250082 0x2ffa012cc170342 0x2dfa023c3250656)) (q (w 0x305c19283b11456 0x1bc0bf40a98732 0x95c33e8c630176 0x2eec06a8041015a) (w 0x68405483b7052a 0xe645db8c17072a 0x1784367841a80df 0x95c06a8c630153))) (q (q (w 0xc1db82951776 0x167c1d88a2a8007 0x6845db806f0006 0xe1cc8395182e) (w 0x2884568878b0001 0x2e94376851b0dee 0x15bc1db83530bde 0xcac1968779128a)) (q (w 0xa6c2a58b8b1376 0x1dc43b082a90006 0xe5c00d81a1155a 0xe1cc8c17072a) (w 0x2ffa037cbfd0e21 0x2a2055c37f06f6 0x2c4429982df158a 0x278c01240a98b0a)))))))) (q (q (q (q (q (q (w 0x161c2ba855d0afe 0x354054802f1166 0x6841db829517fe 0x960558c17072e) (w 0x941d88a2b008d 0xc0d9871100de 0xe641ca8c170046 0xa0c19e40038a26)) (q (w 0xc1cc88d88047 0x1f940e487128007 0xe7c1b040258006 0x24d42c64047873a) (w 0x1be2198533140e 0x24cc0c189350a45 0x1bc29f854705b6 0x29fa020c2250082))) (q (q (w 0x318c016816f123a 0x8341618257018e 0x235c0238041041e 0x3bc0a180cd033e) (w 0xb61ce839f001e 0x144c00188830ad5 0x31745208b248153 0x2a4537802c8157)) (q (w 0x7c23681a10e22 0x144c00181bf0ad6 0x1004055402d804a 0x10ec636812d0fb6) (w 0x22c135819f1066 0x102054c7c10342 0x50c066819f0f0e 0x147c28d80a903fe)))) (q (q (q (w 0x15ac0d089a10036 0x15ac46e839d037e 0x4ac11f8bfa8153 0x3340cf804100de) (w 0x6842b581bf0286 0x23e4527404187ca 0x2a41f280410f0a 0x6fc2b581a111ba)) (q (w 0x1be04483be8083 0x1e140a18047033d 0x34340d083e500de 0x6fc2b5804111ba) (w 0x3bc44187848083 0x7243f1804101ea 0x11b42b58025005a 0x9600f85130006))) (q (q (w 0x1a12016c51f0e6d 0x2cc020cce5188e 0xc5c42b4047804a 0x142407781d1025a) (w 0x7c2368ce51a52 0xf544ad8a6f0a26 0x31b404384370802 0x1be012889b07c2)) (q (w 0x2092054c0ef0399 0x32ac25e88d317ae 0x81c0ff84a917c2 0x2a43c2820b0f1e) (w 0x31b403788fd073a 0x226c4ad83d507c2 0xe7c0238ce514de 0x11b401281a1010e))))) (q (q (q (q (w 0x1dca023c513003e 0x6d43b0406f8212 0x6d43f540ab8f82 0xe1c0c440bb8ef2) (w 0x20ec29740c780d6 0x36626e86968197 0x1752077cb890f71 0x275207ac4d70bfa)) (q (w 0x426154830d01be 0x43e4b688ad074d 0x4463e987090e49 0x4561c28701042d) (w 0x50e18d83211931 0x56e3ed813d0f81 0x1d820d7c0f306b1 0x28ac39a422598d6))) (q (q (w 0xdec224424f8526 0x1cd41968721064e 0x155a127cc17049e 0x26c22484a10042) (w 0x93c107832706f6 0x26e289801f0376 0x1c8414c8bbf0e69 0x144c00f8c170136)) (q (w 0x125c2c087348137 0x7c2898c170136 0x93e13487328137 0x112439a426d872e) (w 0x9b600f826c852b 0x4f415484dd12ad 0xdbc1c187250e76 0x144c14a429b86a6)))) (q (q (q (w 0x6c0dd871d0536 0x16b437041bb872e 0xa7c580873b09ba 0x6ec17e8c170e6a) (w 0x1cb404d873904da 0xe6400f851304de 0x6ee082872e8137 0x2c82136c81908ad)) (q (w 0x223c2c583e11a1e 0x9be1cb88231042 0xa561db8ca11995 0xa6e085809b04dd) (w 0xa6c14f810b1045 0x323c246409b8136 0x4640f48c8d053e 0x26e1cc81a10136))) (q (q (w 0x26c60b881f1389 0x26c60b85190732 0x127c04dc1a10732 0x3f405682068233) (w 0x5ec0bc811a83d3 0x23bc0f4812b02e2 0xa640f1803d0656 0x2b0208dc1a10136)) (q (w 0x2e6405a812310ca 0x17f43c08277018e 0x1f5445d83b7064a 0x135c1d187c709ba) (w 0x200409180a082e3 0x31c0064123876e 0xf640b740c7819a 0x31c093880082f3)))))) (q (q (q (q (q (w 0x31e1c183b7064a 0x614192806b0f49 0xdfc3d2417b876e 0x15c05141e986f6) (w 0x1ac05a812284ef 0x5ec19287a504ee 0x46c06381e9076e 0x48a063c1a10136)) (q (w 0x6140b380b500ae 0xc9464c805780d6 0x15a091cca7076e 0xa5419285c506fe) (w 0x464063812309ba 0x135c08d81a10136 0x1ac093818880af 0x48e5d68188818f))) (q (q (w 0x48c093c06d0811 0x26c0d084d7076e 0xc2c12d85268247 0xcf42ed85ef0602) (w 0x1bdc30886dd0dda 0x2f8438a894d0dae 0x59e22084a50552 0x175c2a1853b1059)) (q (w 0x21842528be10e2a 0x1344096896d0cce 0x139c13881ef02ce 0x1e04003883f0b8a) (w 0x41c40981e91076 0xd4c1c1837b06fe 0x6c26b80570246 0x46c08c809b072e)))) (q (q (q (w 0x184401182f4800f 0x255c37a818d0cbe 0x6c154802395d2 0x8c5f04057872e) (w 0x1e0413882a9094a 0xdfc5db81e91076 0x26c1a9838306f6 0x1c08d83970036)) (q (w 0x46c41d8a208047 0x68401183b7064a 0x158c06341078136 0xedc04d8107068a) (w 0x103a011c1a10046 0x26c1db84090252 0x13f42f840c78342 0x1a7430886ed12da))) (q (q (w 0x4f441d8d130d4a 0x15c2d341078f02 0x11042528a5f17c2 0x20ec3c085c5020e) (w 0x204c6538afd03d2 0xe0c1bd837f176e 0x1c01180c706a6 0x46404d83970036)) (q (w 0x276a003c3950236 0x47c05a402381fa 0x15e47780950132 0x82c032888902fd) (w 0xc9406a802300ae 0x1c0d0809b17e6 0x8c1bd8bf28047 0x6a42e24007800e))))) (q (q (q (q (w 0x9ba011cc5316fe 0x78c01181a90526 0x15e04d8119000e 0xa4c02b8a2b0ea5) (w 0x1c04d81e30046 0x28ac3b940578232 0x78c01180570526 0x8e00381190136)) (q (w 0x184c2cb4057875a 0x12943bb894515d2 0x2ab415485650a36 0x9d45e9822509d2) (w 0x6c1c0836d04ce 0x8c1a9809b072e 0x1c39e81190ed6 0x22042aa82268133))) (q (q (w 0xe5c23e888f0b12 0x1024488803d0532 0xa641ca8391094a 0x264011800716fe) (w 0x148202bc09b00ae 0x15a04cccab1936 0x15e08c80070346 0x15c14f86df0045)) (q (w 0xe444888408816b 0x15c14f8395016a 0x8e003809b0046 0x12942c6888b0ab1) (w 0x8c04d829f041e 0x1dcc0d487528047 0x46400380231046 0xac41758596800f)))) (q (q (q (w 0x46427988208047 0x1e00380030136 0x20a438c81b30ef1 0x1314520894c80af) (w 0x1e1cc80068137 0x2d617b8c2f0581 0x1f8c38881c91041 0x1c140db8744818f)) (q (w 0x33b441041079a0e 0x2ae05587c88233 0x68401c80850139 0x15ac62f840900da) (w 0x46e135849f000e 0x3464091c10b0361 0x46c0b3c55f0253 0x133a08dc26b000e))) (q (q (w 0x1be20bdc4590296 0x317c08d817b16ba 0x13e4204417b800e 0x317c2af817b030b) (w 0xb64051417b800e 0x317c00484590296 0x2ec41440a3800e 0x636678816e8177)) (q (w 0x3ec02d840d01ae 0x2ec37c84fb00ca 0x157c08d81a10146 0x5ec003856b18be) (w 0x147 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14362787926),(1,106112536551457),(3,14429986849),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,1932112966128984096),(9,8701401337294232373236341236031513),(10,164713282907300581937537245383196120678425),(11,53337808857393428150824410414122745871),(12,14765744262),(13,1490998),(14,130868802688602808906743815),(15,6509830169),(16,136904701288562),(17,503669413082284390307142681505897665364002),(18,9664471073),(19,986393881107906624),(20,1802459),(21,1135012671697158205),(22,8523341620242357043314),(23,1044962122311057576),(24,136904768463029),(25,12766061198457352970266),(26,15503908978),(29,8301755495431609131150),(32,131956898676881),(34,990912328303599773),(35,1040437077709955105),(36,131951261270042),(38,124807925784691),(39,1013431425616298014),(40,9335047902377999753249),(41,12802558351145194414111),(42,7822311287950268309643),(43,9298167906337228292129),(46,15167873163),(48,127008694288498),(51,13758505099),(52,507612241893141447603477659787),(55,1080969474289180705),(56,1139532211961094177),(58,16107970707),(59,12618653930182387884054),(65,9335169526508658229363),(76,76473450290565817512042611),(77,309521584070553929409513275418),(81,8265127751548377464865),(83,132506251894929),(84,5866771764703640297614),(85,8265006138415519318049),(86,106113476518027),(87,14362820694),(88,16107921555),(89,16107430035),(90,3772978850558844670281758849253512),(91,127007821758663),(92,29318849468124207614500886),(93,9298167925029865488417),(94,64986330538815023928729714),(95,164715609117155299605379274700283334311958),(98,1121530462801936498),(99,1035951072483606561),(100,299610809168213914324107051039),(101,111062755410088),(103,64987621918987124745617555),(104,8117409665079062012051),(105,8892317050056381546610),(108,37783175050993312379174934),(109,2398346963154150572049),(119,1080966177365057587),(122,71334888480496226650529822),(123,126457461489798),(128,968374535333167168),(129,9298127374490807648380),(130,123709487775768),(131,7084252369418885275673),(132,299616248301339463385859964953),(133,123709487816849),(134,132506319429812),(135,299616248522722925113529073690),(136,5030498141343689653481935330533408),(137,37783396492986988307603485),(138,1139543210299138205),(139,1139547061341569176),(140,1035951072483721249),(141,14429511713),(142,6826056503580221866120),(143,1810574),(144,139103321710745),(145,68010010318052586595483681),(146,100615783194655),(147,968360241816281229),(148,8302003212652903596065),(152,9335137995815588126835),(153,15100805262),(154,14351832620417824284678),(155,14942272545964605792262),(156,136904298963101),(160,27505829673574941681926150),(161,9187460435143231373402),(162,716158662482206859),(169,1823976541990764550),(171,1080951331542392966),(173,8043645209524696244251),(174,11585573202866460909618),(175,66499000662538279307149450),(176,8080624211638605840415),(177,3383607),(179,968379483605368865),(181,4243165518152532705302),(182,284753715308059931281048412182),(183,14228750536),(184,19915112083744537878584850992942052852826351837242),(185,57123921881760154756759566),(186,139104395567159),(187,1008889883777048600),(188,118211728736455),(189,8265127751551330533409),(190,127006881923186),(194,995415928601813145),(195,127008291373170),(198,64080595431817482507239564),(203,19647110820264355939172366),(204,11806997150253881720864),(215,8265109703064537874528),(216,864778000075456545),(220,1396146124410241031),(221,118207701319704),(223,1008911880117420065),(224,1441187618577653777),(226,1008911880117485601),(229,1080987615492988983),(230,5866771763054372855950),(232,716157013416132753),(233,131956496113688),(235,1139543211641405584),(236,1747451636638908488),(237,41377089701773414897772006680289337370),(238,103371201321342812893478934),(243,1035951072483704865),(245,1080982120351064202),(246,8301899611169641209886),(249,1342104577746755594),(250,203417369329699),(251,1013397887357427847),(252,91819019944070),(253,554663031141132079786990239770),(254,98416089710726),(255,124804368777350),(257,1139547610090487922),(258,14905419600110310195234),(259,92918531571846),(260,1837523629186318408),(261,99515601338502),(264,16711606407),(266,9335137991967364071457),(267,9335137989766931775669),(268,2900067),(273,14698078355),(274,6862900449929494741025),(277,614076294640189571752417296415),(278,131956496613490),(279,8043645194137707954209),(282,125732122414916735919767560),(283,986406526230118547),(284,15100780697),(286,103371201177208933120139334),(288,777520040665260331767880409137),(289,9150449853955188408377),(290,131956025999456),(291,72846488039983529633185824),(293,14351814606019314769930),(294,136904298463389),(295,968373985644265496),(297,1085470326144606353),(298,139103657795805),(299,102266125508746),(302,16980517033),(303,1751918947952836614),(305,72541378996559126928293914),(306,139104396001466),(308,127008022904946),(310,1040451375119589511),(313,5111711971772808855189187672096916),(316,1085495068377850032),(317,9150593953747551846433),(326,34760196396652087761715232),(331,1080963976328306711),(334,1013393482733314071),(336,1139540461520126109),(342,7121289988699447361689),(343,15503818866),(345,120410952908914),(347,102816485367922),(348,99517816004722),(349,34759975013187610843996182),(350,15089702383366206349318),(351,9150666024530426986527),(352,837769598330101906),(354,819754100241612915),(356,71946777681972486200700469567958466566),(357,4612208495364301086752),(360,1823976542863245327),(362,1080983769818849307),(366,1008911871862104089),(368,127008022716561),(380,127007821750471),(385,37781108803955435071840278),(388,4612122917622981582865),(392,124258908258418),(396,2129900615736198756450881027457048),(398,139104932995265),(399,8892371075658583056529),(404,37781108803954885181751310),(406,1121528811319795827),(407,14362001467),(408,309519768837001462063827255318),(409,1540278906819895327),(410,8523377664980147126387),(412,9335137998565105172637),(413,981886983817388059),(415,19647258443762039141908495),(420,136905372647629),(421,106115086336030),(437,2515266397298923014271456770277404),(443,1139535512979595432),(446,1139535513248047272),(453,9150287701274698194977),(454,2398324453952106733582),(455,34760011924705551143452694),(457,139103389319341),(467,11806461178467179749408),(471,2398324455051618361358),(473,1139543211641413789),(474,1794187),(476,15503990999),(477,160950341171253588104686288910),(478,1040451924003102874),(481,129757540262060),(482,594269254159215470281847201806),(484,76170628652427497673293969),(485,1117025214175879373),(487,69521277971243006419009567),(488,69521278119894779873943584),(489,139103322218696),(491,1139543212379529330),(494,13490184327),(495,26297162157928485549760538),(497,105563720744993),(508,43222492662000807533862934),(510,37783396492984790827851801),(511,15168282794),(513,123709756252193),(514,127008291610829),(516,14430077081),(521,120960977551494),(525,66800678634040638034854036),(526,16174915770),(528,931024605758256125914135322646),(529,9298280536464113500247),(534,13023964301730452537376),(535,1135030811692597272),(536,8458391237142673787398800298926106),(542,284755831075917288663582760974),(543,131954281529377),(546,1139531664151781490),(549,1139543212379414577),(550,284753715308100461477128036381),(551,9298280541960195244146),(552,56826413324833400894414988),(553,127006076420182),(554,117112149532786),(557,114859537981668596111482906),(561,8080637785666051260531),(562,981902926334189683),(563,139103053766856),(564,1302582),(565,139103321661555),(566,1008911879848075288),(569,16980435058),(570,6862900447730471485473),(571,124259109585010),(572,132506722214088),(576,8154420248466060157078),(577,14430027929),(582,15101255884),(583,16711950540),(584,8043492068447883051041),(586,15101165721),(595,968379483605401633),(596,9187564043223227007144),(602,26297162157928485549760526),(603,1044962122311057585),(606,74960116241692341310070841),(608,963870386419859479),(614,544759813427198308464242081834),(624,76170591763467142023053466),(625,7342448203914019069977),(629,123709890977992),(631,284755831075917288663650066470),(633,15503909017),(634,66196547657538609962229900),(643,2535600816705977789725482202652727),(644,58034195383254618657792033),(646,12618090910408098897945),(648,1035951070201970721),(651,19647110851789553330733070),(654,136355079839911),(655,15504007282),(656,15436898419),(658,16711868620),(659,4021732510230617849890),(660,25233924197),(661,1067473522573025395),(662,37783396492990286842298397),(663,124258371403944),(664,9298276029017134923869),(666,37782326473739374294351901),(667,1080969476168712253),(672,16980517068),(679,37783396492986990186659862),(687,1008911880251703329),(689,121510733349021),(691,139104664068210),(693,1008911880251637793),(696,74959267578856266007511130),(702,856729468851143229779579912251),(703,16711778457),(705,1135039063399170220),(718,134705409581170),(720,16624574865262352122691598),(729,76170813002772444426264598),(730,842271545871089778),(732,136905641074802),(733,1139547061341233185),(736,1139540463198052466),(738,1008905284121591904),(739,75264672184530761504170136),(742,1139547058120007795),(743,1135030266030686301),(746,9298167939323516395550),(748,554663031953063580395096195127),(753,8486367051905931640854),(754,1117025214578606280),(755,9187564043223428407410),(769,14315123789751604543522),(772,139104395993248),(773,127558852591730),(774,3481903),(775,3514655),(776,3547451),(778,26297162157928486757777430),(779,3318025),(781,136905372786913),(783,124259646742642),(793,9150593972441799458873),(794,3547423),(795,292766963208470545),(797,37783396492972694656450592),(798,3187043),(799,1139531116610953331),(800,120960977199243),(803,3383599),(805,1558357077607989274),(806,1139547610426032242),(811,36573585126059736060846112),(813,986399381619105906),(815,3547447),(817,3383611),(818,3416379),(820,9298276025712023183453),(822,1711498158918041660),(823,864778000343892001),(829,3547457),(832,126453636219014),(833,1013430327044579443),(834,131951194357894),(836,1008927827197239452),(837,124258371453066),(840,7084369466306188484638),(841,3383639),(843,34760196396652087761698838),(844,3514711),(846,3383643),(847,27506087995559712257204238),(849,3514715),(855,3514721),(856,1116972981198831736),(858,98968060395688),(859,123708816752797),(865,3357699279667662995482),(868,11806461178466844016657),(869,11806208973589243494429),(870,11179118752074287013902),(871,1237127),(872,3416435),(873,13557293201),(876,123709890978007),(881,9335174030106943537182),(884,8265123215508995792923),(885,9335169526511208923336),(887,3416445),(888,1950094376806252576),(891,3383667),(892,67706930159792552986853409),(894,1135039055613829235),(895,27808651527870649867649038),(903,864777999537676319),(909,1139547610761625714),(913,1116998272919207993),(920,67706930159792553322397729),(927,13651113095329869389874),(932,127008761372854),(938,14832722120),(951,1121528813870039154),(958,10551947455322220896270),(960,837768498281513018),(962,864771402066083904),(964,129757540417736),(965,7505105637502890508614596360028190),(967,981864992377716826),(968,1008886590141939808),(972,1950089428668399638),(974,86441553801710807428620317),(982,98967590625448),(989,1121520564311597170),(994,11806208971388609568783),(1000,8338910223695174844530),(1008,136905372786841),(1011,986399382491603098),(1019,16107987058),(1023,8043600154838469697559),(1025,9150422813657874776121),(1028,9335169526510940274803),(1042,9150670508343744839794),(1046,126455918198952),(1049,986390582506086515),(1051,9335169526510873321587),(1053,124806650757288),(1062,1121520566325100658),(1064,3383583),(1067,127003996086386),(1068,10551947470165694996502),(1069,770202407363797126),(1070,990912328907702387),(1072,3449209),(1073,3088705),(1075,9150593972440189042721),(1076,8264979067335235330075),(1077,123709756268701),(1078,1794252),(1079,9150449851754554531870),(1080,123709756219537),(1081,4464634536726974890016),(1082,1035947773545144347),(1083,2892063),(1084,3088695),(1085,1117024661869609017),(1087,1693422187489157176),(1088,15503909066),(1089,1302667),(1091,2629943),(1094,1679502),(1095,14429593735),(1098,86441553801713007995387935),(1100,639561180704817178),(1101,13288857745),(1102,10551947470165694996494),(1105,11437526296992653131814),(1106,11806479192865622130736),(1108,71635385522569407101362208),(1109,139104596893867),(1111,37783396492990289057120288),(1112,8154325639884241059904),(1113,16980517096),(1114,123709823656089),(1116,19647258394216945615552526),(1119,96718677800160054364004384),(1121,3449143),(1123,96723400707105666021908512),(1124,309521584070549411513952895005),(1125,136905372786903),(1128,37783211917454912755327005),(1131,16175128690),(1133,1445686270402805782),(1135,1292563883072208918),(1137,3449175),(1140,909829391189893258),(1141,26296202859679909463449626),(1143,64986551913254707258335368),(1147,3579082717203525926944),(1149,64987511238522682488291475),(1150,8892109854235006476430),(1152,2804242887868810346502),(1153,3416411),(1157,15503909006),(1158,14430052494),(1161,19647258443765338347929626),(1162,1035947768780873811),(1163,1134992872366907451),(1165,19647110820264355939139598),(1169,1062960575418941578),(1170,139102986518701),(1172,16174096433),(1174,287236849089221411937397956634),(1179,37783211994006760236449824),(1180,37783211921949166198521888),(1183,139104059367485),(1186,9298275992726473170974),(1187,3088755),(1188,16175169585),(1189,3579078222949680152605),(1190,13651153631026661179442),(1191,8265127720761850642528),(1192,1116976274834137143),(1193,19647073926779507122053142),(1194,1693419988129865753),(1197,1794190),(1199,136905372278929),(1200,139104396001450),(1202,139104597450972),(1205,139104060407989),(1206,11585073225236054728730),(1207,26297162157915291007500302),(1208,15503794318),(1209,132506990731465),(1210,9150296712868308394014),(1212,14698561690),(1213,1040455769877454919),(1214,131951059542065),(1227,8043645190834743615543),(1228,1040455772025569414),(1230,436899193714614294),(1231,13909362977973501091862),(1235,1794246),(1236,118211594494102),(1237,157786428899360),(1238,132506319282349),(1240,27808651491856696322809878),(1242,16926990841650492131688462),(1246,136905372786864),(1248,10589516532344294735897),(1249,8043618185727237677083),(1251,127008023134358),(1252,12765709902292852490266),(1255,127008022642771),(1256,16980394189),(1258,16926990841650492131721238),(1259,3210102781589172961294),(1260,1085494518957400233),(1262,1080950782457028641),(1266,4612122917623384465439),(1267,15101296673),(1268,126458535788744),(1272,66196141802114400741752854),(1273,1121523315976364201),(1275,119861130453138),(1276,127008761110663),(1277,1933451),(1278,16980222122),(1279,15436792013),(1283,16174891181),(1286,15101239456),(1289,1540340481685938263),(1291,37783211921946417352228890),(1292,136905372827879),(1293,123709823361169),(1295,8892393559564879331360),(1296,15168397498),(1297,127008425828557),(1298,34760011924705548257411097),(1305,1540278906819895321),(1308,10552235715936553009183),(1310,139104395952309),(1315,3579082717203525926941),(1316,1693551380105429064),(1318,9298140884736309698590),(1330,1666526483470770226),(1332,132506721984657),(1334,1135039057962213437),(1341,4612208489316584226848),(1345,136905372786861),(1347,3579082717203458818077),(1348,1414162721943117850),(1349,16980517065),(1351,11437499272096353927190),(1352,9335137935332045422624),(1355,139104932995303),(1356,132506990420113),(1357,1080969474289565729),(1360,16175087821),(1361,10588723865274370228250),(1363,136904701657289),(1365,11806479192865622130720),(1366,10604134430),(1367,11806479192865622065184),(1368,34760011924705550136696863),(1369,916113412467674390415538610231),(1370,1139543211641249949),(1371,139102986281117),(1374,616566985867709920896671506464),(1377,1135033560404074557),(1378,1679558),(1379,614471),(1380,1860049874197373015),(1381,968361341193633816),(1382,4612095881731566207007),(1384,127558852821207),(1385,15436792010),(1386,15436832982),(1387,132504775688363),(1389,8265123232005697019962),(1391,15503941847),(1393,1851531),(1394,1139547061341651158),(1395,15503802569),(1396,14020088512500852293692),(1397,10551929453568162258958),(1405,136354475983053),(1408,16980517040),(1410,9150296712871999447073),(1412,127558852468871),(1414,127008022683795),(1416,129757540204716),(1417,226507516444776),(1419,127008761372838),(1420,1121530463137489065),(1421,1540294300586926102),(1424,1040455773166420102),(1425,36574286205931623916429337),(1426,12765664862997775466522),(1427,27808651550416138681237526),(1429,124258572779658),(1435,1035930179346604093),(1438,15503908939),(1440,215421213946507966182341214239),(1444,14315123796898967068706),(1447,14905419607257672720418),(1450,11409399883),(1452,11437499272096421175334),(1453,1117024664487215319),(1460,9335137963375833579550),(1461,1040432129505370247),(1463,1049465171377447046),(1464,126458200121478),(1465,136905372827849),(1467,1585335794820972573),(1471,810742502202261534),(1472,864790096045736000),(1477,1139543212379472041),(1478,1008893188419747873),(1480,127006881923171),(1481,225331384312115152915699851293),(1483,1139547610761617589),(1486,139104597450940),(1489,108863530737809),(1491,6235720156976579199116),(1495,136902889349273),(1497,127008761233590),(1498,231455318769768),(1502,127004197142558),(1504,139102986543292),(1506,123709756276893),(1507,58035302359057819451506838),(1508,7084369463005371957271),(1511,123709823377553),(1512,1581110),(1515,37783396492986990186774584),(1518,9150666051474771034250),(1519,37783396492986988307562525),(1520,1116991675178483832),(1523,1794183),(1532,132506721984681),(1534,132506654875817),(1536,11437499272096421175318),(1538,3039519),(1545,7896044219949998620695),(1550,11437373169657520111647),(1553,5111707018198229858482824394784800),(1556,11585046203638290464813),(1560,132506654679185),(1562,1035914785914888225),(1567,123617129618052973334986786),(1568,1008911879848984609),(1569,1794063),(1571,15503335559),(1575,1693419987324641335),(1579,1121530463808970936),(1582,111829881506892948957519927),(1583,1008911880251736097),(1585,16174915754),(1586,226507516444728),(1587,132505849667754),(1590,14362001441),(1595,623996740063539188497021026335),(1601,12765583798204147130397),(1602,708177872841491411418101317646),(1611,14697521179),(1612,981883686357368922),(1613,1139543212379611305),(1615,8265123235304366096417),(1617,12765664863547799822362),(1619,8043649714780571410522),(1622,34759975013187609233186838),(1623,61356379956211997005307926),(1626,86446239720610821031845910),(1628,2398324453952576544793),(1631,9150598488137263218840),(1632,9298140883638609731611),(1633,8043492068451037167649),(1639,1585335794821455904),(1641,1035947771532107803),(1643,1085491218207735953),(1645,14697603155),(1649,1135039062661095571),(1650,1187979),(1652,55616380669045303061651592),(1654,1035933478015475745),(1658,309521584070576447956265164832),(1659,132506990493897),(1665,1085497266125881482),(1667,702645114417717281),(1669,14698160287),(1674,27808651527885493341773846),(1676,864778000343957537),(1679,8892312527214696603738),(1681,15200680130468276559932),(1683,9335169526511208825020),(1685,96723215973969593341706272),(1690,502641438239300500158173913110),(1693,132506252083360),(1695,10551803340134145040398),(1696,963857191877664907)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16c20684f50319 0x317c2af81a100ca 0x9ca07dc0070ad6 0x23ec0c2818305ae) (w 0x3ec37c80cd08b2 0x317c2af811b0342 0x1be207dc5e9000e 0x28c07d814f0296)) (q (w 0x46c0038c5f02f6 0x1c091849f0147 0x21c433740fb8146 0x3ec00381239a32) (w 0x55411b40a38146 0x1b645e740fb81fe 0x52e24f8d0701ff 0x4140db80ff0e09))) (q (q (w 0x1c0a58745093e 0x2b2c0e840ff90d6 0x7240e3800f08da 0x46c00387910f0a) (w 0xed405180ff01f6 0x51c284894e801f 0x3ec07f800f02b2 0x3e08d80070146)) (q (w 0x26a424c888d02dd 0x1c0e280f90336 0x74400781650186 0x1c0e280f9037e) (w 0x67c02f8436801f 0x3e40df800f00fe 0x3e00381a1038a 0x11b202fc2e11041)))) (q (q (q (w 0x17c00380f9003e 0xb840e6868080bf 0x46c043805f028a 0x8fc021400f801e) (w 0x31a021c09d013e 0x3c0038c4109e6 0x41435b8106801f 0x3c00381a1093e)) (q (w 0x10a02fc00f091a 0x68424d848d0852 0x127c04386d30236 0x1a12007c05f001e) (w 0x1bc41140438396 0x1be24f856a80bf 0x46203fc0070362 0x276007849f000e))) (q (q (w 0x2742af810b1a31 0x1fe007800700fe 0x5ba04ecb050fd1 0x27e03f84991446) (w 0x27c0368b0d0301 0x12640d084a302de 0x1c03780cd00fe 0x3c00384a7001e)) (q (w 0x27e3aa888080df 0x127c08d806f0e61 0x1fc4858007001e 0x3e003800f02ce) (w 0x16d40a480cd0179 0x157c007811b0df2 0x18a037c00718be 0x534004811b0e62))))) (q (q (q (q (w 0x317c0378065001e 0x5fa031c0070ad6 0x2a03fc0d506e2 0x1fc1288059174e) (w 0x1bc0a6856b00ca 0x3c003855f18be 0x5e402a40598342 0xdd40bf806901ae)) (q (w 0x18c02d8ba70016 0x534032807f00b2 0x157c00781a100de 0x2e003856b18be) (w 0x9441cd82c506a1 0xdd422886f9029a 0x46c0d0821300d6 0x15ac62f855f001e))) (q (q (w 0x15aa005c00b000e 0x23ba02ac00719ca 0x1fc006803d023a 0x68402a86f90292) (w 0x317c2af800f0236 0x49c00580070ad6 0x1c2af8c5f0ad6 0x1c094849f0017)) (q (w 0x1e007839d0016 0x206a005c5ad10e5 0x8ac3b1400d9636 0x10b4667400f8fba) (w 0x2fc4308528807b 0x15642c813d0c5e 0x121a02cc4dd0519 0x218446188e30842)))) (q (q (q (w 0x1f1c06c87d480b7 0x111c26e8d1480c7 0x1a62e38c5680cb 0x203a035c0630f91) (w 0x16c006406f90d2 0x3647181dd11c6 0x19dc45f88c71039 0x32b4006881b0fb6)) (q (w 0x2dfa051c32f01d6 0x21e45ac40bd947a 0x2a3a05fc5430bba 0x2c434240c381d6) (w 0x29ec1ad878281ab 0x32b206bc5ad00b2 0x16b449640f981d6 0x3fe2ec87a681f7))) (q (q (w 0x2e72082c9ab1129 0xce2083c567070a 0x112c5f0410b8ae6 0xd4c1c283870752) (w 0x25ac41d411b8216 0xd6c4b6411d956a 0x49e3f487bd109e 0x8bc0d682390e59)) (q (w 0x43a094c7db0316 0x8e43a2414586b6 0xd4057414b8e4e 0x4a464f414f81d6) (w 0x20dc2a041298316 0x4c4545809e82ab 0xa2c37886d6813f 0x16ac1a98b8b0b2a)))))) (q (q (q (q (q (w 0x25942fe8131823a 0x1f2414684d715b6 0x146c2b9877f0f82 0x2a8a0b2c0af088e) (w 0x4f444e86ff127e 0x5e604f8ae482cf 0x10044718a130869 0x111c44e869f0c5e)) (q (w 0x20c2998ba282f7 0x182440488b31602 0x22620bcc17902ff 0x4f40c1c17b00e6) (w 0x10642934185888e 0xd8c40183130812 0x137453d826110e6 0x1dfc1dc87c90596))) (q (q (w 0x1643e4418d8fa6 0x153a0cfc0af0efe 0x67c11c88031826 0x2bc22388d10e86) (w 0x1f4c2d6818b031a 0x6360bc87c10faa 0x67e3f48acd109d 0x1cc39d89c11909)) (q (w 0x2b3456284390812 0x271a0d1c3e10316 0x1c142208ce50202 0x1f743f5830903f6) (w 0x4061dc813d0346 0x4040c2c185015d 0x4060bc818d033e 0x227444a807308a5)))) (q (q (q (w 0x1ef4093866b0c1e 0x120c39d4127827a 0x5142418726833f 0xf8400d8109033e) (w 0x63409e8127030a 0x40646b81790202 0x1c9a093c1f9162d 0x3c4240414581c2)) (q (w 0x28f4396816f012e 0xbf418a8ac50872 0x14cc68f8c470f1e 0x20c6728973143e) (w 0x206c3ed88b31602 0x40440481798ae6 0x218c2eb418587ae 0x161c1458543155e))) (q (q (w 0x2ed20c6c5ad0b16 0x17bc29c86f30a86 0x68e2d6856f0aba 0x218455789290bad) (w 0x17bc37a86f30cf6 0x16b41ad818d0ade 0x20743e3881b031b 0x4043ed818511ae)) (q (w 0x1f1c04f80a2830b 0x28e08081850f5e 0x2c5c568821b017d 0x28c31d881c817f) (w 0x6143d783070f8e 0x235c08087db1036 0x15cc08e88088147 0x18246188101842a))))) (q (q (q (q (w 0x1c3c092811d8342 0x1c920c2c0a30316 0x10d20d4c0ab0472 0x163428e81a38346) (w 0x60406082fb0b16 0x2540488afb0836 0x24606680f10256 0x1b7421a869d0c95)) (q (w 0xbf45eb85db07aa 0x339437c88990122 0x31b42238c470342 0x2ec2d6855f000e) (w 0x24605d835b10ce 0xd6c1ed81a312e5 0x8e404e873b197e 0x6140d4813d0122))) (q (q (w 0x4a400381a1035a 0x28c092818b0e1e 0x175c22d83188123 0x1bb415386110bb6) (w 0x2b2404d86a50dba 0xb743ee84dd1946 0x1e0c0038c6d088e 0x289204ac5ad0fbe)) (q (w 0x8e428c872709ae 0x1fa408e87eb012a 0x684048815b0f82 0x1c3c094800718da) (w 0x28c09282e70316 0x111455a85c48123 0x6843048c31042a 0x24604888d6812b)))) (q (q (q (w 0x8542228ab51701 0x26e0d086091862 0x30c410a8a3d0b89 0x1c3c0d085bb0c12) (w 0x27605181b50316 0x2ec037835b01f5 0x31b40c580ab10ce 0x2ac2060c1b5000e)) (q (w 0x29c28c872509ae 0x6840d6809d0182 0x1c3c094800718da 0x28c048801b0316) (w 0x1cc1ea896e813b 0x2c942008437086a 0x111c04e815b00a6 0x24400d80eb0252))) (q (q (w 0x14e051800718da 0x187c23b82b904e5 0x1a2c42b80cd05f2 0x147c67288251332) (w 0x6842af809d988e 0x2440da83e3012a 0x62c387805300c2 0x26c04e40958146)) (q (w 0xf8c030855f012a 0x684387809100a6 0x1f3c029c18b0146 0x102442d89fc8123) (w 0x5ec057409584da 0x26c04a890a8137 0x98c03c83150e6a 0x25609e818b0e26))))))) (q (q (q (q (q (q (w 0x240c2208b3d0991 0x7ac31683e10926 0x1cc040889d0136 0xc4c11a409d827a) (w 0x8141f683eb1206 0xd5c1aa8b250d86 0x24040a9825f03b2 0x136426d80e71226)) (q (w 0xa14143807b00fa 0x111c1468cad0502 0x27448580af0136 0x1e5c4178849012a) (w 0x211c566813d1046 0x14c40b809100a6 0xc540e983c480f7 0x1c4c131897d00f2))) (q (q (w 0x104423813d0316 0x14c03d809100ea 0xafa020c053102e 0x2ba020c04100a6) (w 0x62c21f407581f2 0x10a020c04100a6 0x1cd401d81f70102 0xee0d08a9b13ba)) (q (w 0x1f92021c3b900e9 0x1a12020c0530082 0x12428f89f915c6 0x1d6020805305aa) (w 0x1ee443d814f00a9 0x1d402988471046 0x205c048804100c2 0x14c3f2405580a6)))) (q (q (q (w 0x1ee0338b2a80eb 0x10402980611045 0x10603a8055036a 0x340a029c1530c89) (w 0x1561da84110ae6 0x158c17d82a318ed 0x1ac41ed804d0446 0x10445b584350052)) (q (w 0x1361da8a2100aa 0x256c23180050119 0x62c38b80db025a 0x1ce203ac3b50822) (w 0x1344ad843509c6 0x2bc413841100ea 0x154427835b15be 0x158c3ab404d8fa6))) (q (q (w 0xa403983db1a7e 0x19cc428895b086a 0x213c02682fd1556 0x13620887d300aa) (w 0x135c2b1802b115d 0x158c01440758052 0x26ac14081908103 0x57c09784d7150e)) (q (w 0x1d43ea80810eb2 0x2b9c1da818b00aa 0xa141dd40918822 0x57c09784d7142e) (w 0x1f241ad818b0e9a 0x24441480810b5a 0x10440268ae700aa 0x352026c041076a))))) (q (q (q (q (w 0x134048c3b517ce 0x2043ab404d8082 0xaa405780eb0172 0x1f4c3de882715be) (w 0x1042088ae7009a 0x27c43178a38812b 0x2b7c05780eb00b6 0xa202dc4110f4e)) (q (w 0x4b4475409b88ce 0x1efc3f382a9060e 0x1efa04ec35b0056 0x27604e88af0cae) (w 0x274051c4d70051 0x16c56f809b015e 0x1042088ae7009a 0x3ac198405b812a))) (q (q (w 0x2b7c04d80af1052 0x16c3e487b10c66 0x134020841115ce 0x1faa026c041030e) (w 0x1044573805500ea 0x1043ee87e90fca 0x9c21b405b809a 0x104026841100b6)) (q (w 0x1ce411c8756804f 0x16e57384ea809b 0x9c04ac4110052 0x2b9c04040278082) (w 0x158c42e409d8822 0x1c020841115ce 0x61c0c5802718be 0x100c09140b98082)))) (q (q (q (w 0x9c0c580410172 0x6c18380be804f 0x9c29088088083 0x4d440886028173) (w 0x9c41e40bf827a 0x4433540b98172 0x30601387cc8023 0xf3c05c80271085)) (q (w 0x148451080c1004e 0xed434240b9804e 0x1cca066cce317ce 0x1252073c7510472) (w 0x9c3f140fb8aea 0x208205cc0b9023b 0x24340b7412381ce 0x4ae54585e4824b))) (q (q (w 0x1792097c41d0a81 0x15cc459843907ee 0x4ae2b9812a826b 0x1d0a051c0a30a29) (w 0x2d3c1d4414f8472 0x21443548cce82b7 0x5ee67b809a82bf 0x606013812b1079)) (q (w 0x170445983fb0dd5 0x60442141858ae6 0x15cc0bd4181804e 0x9c1e7417b8822) (w 0x27c20d1c1810182 0x161a0d4c18f025a 0x2dbc26b858d1152 0x2f9c21a802901a6)))))) (q (q (q (q (q (w 0x60406080270822 0x2e60c580b90346 0x20f2060c6af0145 0x2e608e80270172) (w 0x2e4013818b0231 0x6b40d380e6823b 0x62c053870e81cf 0x131c5aa85f28303)) (q (w 0x9c073811c8347 0x2e601387e30172 0x5ba073c59d178d 0xa8429b411d8b86) (w 0xaf410441b786a6 0x2dcc454858c837f 0x71626b85630aa2 0x49a05fc35f017d))) (q (q (w 0x21dc0d4412783fe 0x275c66d85148353 0xd0c64b859a8393 0x30c51082830a36) (w 0x18bc33286d11186 0x13520e5caeb0c5a 0x165c220851b02ba 0x72a0aec4110b32)) (q (w 0x2bc5e88c430552 0x6a405141cb830e 0x1a0c43641a98822 0x3ac0d487c9039b) (w 0x61c05783970f4e 0xd0a0d4cadf0396 0x87c1f4841f037e 0x30c24485150506)))) (q (q (q (w 0x199446188e30d52 0x18b431788510886 0xaa40758aeb13ae 0xd7c61485ee837f) (w 0x18b461f86650dde 0x29920e5c193136a 0x72c31686bb0da2 0x1ee20e5c2a90326)) (q (w 0x3e440b41d1872e 0x1cd20e8c0af03a2 0xb5442381090906 0x3f409341d387c2) (w 0x74c00d40f381e6 0x1f3c0d4839703a2 0x49e4fb802c81fb 0xaba024c2d50092))) (q (q (w 0xe5c02441d195f6 0x2d6a024c0fd0352 0x12607e80490a3e 0x1ebc4e184470305) (w 0x60e05783970f4e 0x1a6421c83d50479 0x1cc14382f50cba 0x3e43c68811037e)) (q (w 0xe5c15480eb0316 0x6fe05781a90306 0x10e43c083db042d 0x275c26b807317fa) (w 0x111c34b838302ea 0x6fc3e380ff00c6 0xe5c057818301d6 0x12428981a90316))))) (q (q (q (q (w 0x10d42ae8a9881ff 0x11940048b21011a 0xf841cb890b066a 0xc344cf89548307) (w 0x1cb440e81bf8b5a 0xc340cf41d39036 0x26c44ea866909ba 0x3cc20081d3027a)) (q (w 0x60c06e80ad1102 0xaa404f83e10316 0x1240d483970036 0x2b407941d381fe) (w 0x1f542d684dd0222 0x1240c5809f0306 0x1f4c1cb80ff0036 0x3fe0d481d30f8e))) (q (q (w 0x12607f88d70091 0xd0a07fc39704d1 0x7840994111850a 0xc0c0e5874b00e6) (w 0x206c40e880f0b5a 0x3e4154878d1022 0x301465a40f981d6 0x2c042d5829f0b2e)) (q (w 0x202428d837d0bf2 0x3ac07c85731936 0x12407e8bd10552 0x2b40d740f98352) (w 0x1bc41381090e5e 0x3e405781830772 0x12407e8bd10316 0x29c61140f98352)))) (q (q (q (w 0x1f541fe87250472 0x28f2084c7c7088e 0x15cc3c0897307a6 0x2ff4057810902ea) (w 0x3e43e987c90772 0x6a40c580fd17a2 0x235c12240f98092 0x12602481a901f2)) (q (w 0x28840588be703fd 0x10c442440f9876a 0x111c032862d1a2a 0x149207ec0eb112a) (w 0x2bc084c3e1158a 0xb5440b87cf01fa 0xe5c07c88230f72 0x10c3e740fd8092))) (q (q (w 0x3e41cb87b9102e 0xd24436404381fa 0x1943df40fd95be 0xcf20d4c7b10f5e) (w 0x20742d88343017e 0x7c4141821f043a 0xaa40618c5d0b2e 0x199436888c30352)) (q (w 0x130465a862d0c5e 0xe5c05783490afe 0x2fe534831d0316 0x15fc3e484c100c5) (w 0x232c0578349017e 0x186c07e802f0a36 0x151c18e818b072e 0x10e0248043065a)))))))) (q (q (q (q (q (q (q (w 0x76a05fc7f71441 0x8b407f87b905aa 0x12402180bf072e 0x10c1cb876e81ff) (w 0x732021c04901fe 0x2144194049800e 0x2c441186850006 0x3fe02183b50092)) (q (w 0x3ac4b782870c29 0xa1c32f80c28353 0x146c62e843d0dae 0x111c0d483d51766) (w 0x1f3c07782d5102e 0x10c00d800718da 0x14d207fc0ff072e 0x212422381af89ca))) (q (q (w 0x1c920e5c8170ea6 0x1c0c0d581a5029e 0x29a429989a6829f 0x1e414185a0834b) (w 0x1c342d684cd025a 0x9ec02b85630fce 0x3f40d28b8d004a 0x10445108ae70136)) (q (w 0x1c63680eb0316 0x10c1cb801b0552 0x4440ca405781fe 0x197432c860f0cca) (w 0xa1c0b983b68137 0x300406182fd0506 0xab424841118136 0x4f40378c99194e)))) (q (q (q (w 0x4420b9c1a10316 0x1c63680eb0342 0x4461cb801b0552 0x15dc08881730675) (w 0x3fc618829f0b16 0x2e42088c0570086 0x30c21e83d50436 0x111c04d80790352)) (q (w 0x94407806f0e1a 0xaa40038c6d01d6 0x15c02183970036 0x16b458940578222) (w 0x1f1c3e987d51592 0x26f458081710a86 0xa7c6188a69013a 0x89423a81b30e06))) (q (q (w 0x6840c580570f92 0x3fc021800718da 0x1be09e816a80af 0x330c19482390e95) (w 0x47c039806f103a 0x34ec28c829f09ae 0x3ac0d0818b0c12 0x6c154800718da)) (q (w 0x3fc0218049072e 0x335c0a7404980ae 0x15c024806f8342 0x2fc024c04301fe) (w 0xc03d82ae80af 0x12402187f7048a 0x12446b404380ae 0x223409240438086))))) (q (q (q (q (w 0x15e021883c8093 0x1ee2908a2110e9 0x2bc55084090e65 0x15c29080eb01be) (w 0x199454440bf8086 0x63c04d862d05ea 0x10c154807b017e 0x26e2ae85e480f7)) (q (w 0x2bc20e8409049d 0x2fe1cb80eb01be 0x4b402182b310e9 0x21d40b089788187) (w 0x10c09680c3015e 0x62c06940c380f6 0x20540af818e81a7 0x1ec05f80c301a6))) (q (q (w 0x210a03dc04300ae 0x10c20e807b0a82 0xecc421407b80ae 0x135c26f84dd0ea2) (w 0x2bc4368815020a 0x15c021841d00f6 0x208402183970f6e 0xfdc4f4407b8086)) (q (w 0xc5348875134e 0x10c02b807b000e 0xfdc01c83e6817f 0xa7c53484390142) (w 0x1c0d085110e22 0x240c01988148143 0x2dbc31689a7086a 0x1cc0428843032a)))) (q (q (q (w 0xa7c53480a11602 0x62c0d980bf0006 0x31b407580570086 0xe5c03d801b000e) (w 0x1f32001c0431042 0xe00180338086 0xc01484ed10d9 0x2b4c26b8cae80f7)) (q (w 0xa740f08519102a 0x2b4c69a88428143 0x28440a87510a82 0x1254019829d091a) (w 0x1ec0018043083a 0x10c1cb87b700ae 0x10041fc8cc28067 0x125414f84d7023e))) (q (q (w 0x34ec037851915a6 0x62c56a8057083a 0x3ac0d080030086 0xcc00d800718da) (w 0xce3b98003872e 0x1dc2021c39902f6 0x1bdc0ae40578006 0x28c35986a90c22)) (q (w 0xaa402b80fd128a 0x2ab400180330ec2 0x10c001876b0006 0x15cc1e140438732) (w 0x2bc07a828c80df 0x148464d809f06fa 0x1da43b5875b00de 0x5d455680030ae6)))))) (q (q (q (q (q (w 0x1c72037c0030066 0x37405681bf01e6 0x164057407b8306 0x1da43b0875b00f6) (w 0xa34057407b8006 0x1dc403d87771196 0x1dcc3bc87690eb6 0x1bc2ea8aad0006)) (q (w 0x10e001876b0086 0x334c1a082490345 0x1be40a87cd166e 0xe5c1a583990085) (w 0x105c23140438006 0x119a03dc00902b2 0xca050c41315ce 0x143440e40338732))) (q (q (w 0xe6402b40ad8e76 0x2fe0038c6c80af 0x2dfa061c1a51441 0x15cc04c821512d6) (w 0x2ef402185cd0ee6 0x175a04cc00300ae 0x30c2a1878b128e 0x2514012877314d2)) (q (w 0x2fc3bb80990ef2 0x1d84154876b0086 0x2660018057177a 0x943b9854714d1) (w 0x1dac02b80430132 0x147a021c3990006 0xd2a04cc51b18ba 0x10e02183970006)))) (q (q (q (w 0x5540214095812a 0x12bc38e40c38066 0x428c8b23009e 0xe5c04a83b90ed2) (w 0x1da2069c0430006 0x78439e8113012a 0x1de44a2805701a6 0x1ddc3b080430186)) (q (w 0x2ef402b40958006 0x2561cc8003012a 0xcc04a861b00ad 0xe5c001834b0086) (w 0x24e428380be8007 0x1de41ad87690baa 0xc05c87708067 0x15e045895a8087))) (q (q (w 0x2a4204ac0030fc5 0x20f404a80c3860e 0x21c09a40d39082 0x34c0218003018e) (w 0x3042e740c7907a 0x245c36586570cf2 0x2052060c3070eb2 0xf440a40d3999e)) (q (w 0x22fc33c86af0146 0xc1c06388430f9a 0x11da079c821012a 0xe40b780b50136) (w 0x137428383dd0d9e 0x10dc054881501ee 0x79c043888d12b6 0x210c3e6835b004a))))) (q (q (q (q (w 0x5dc05f81a1018e 0x20f40798095038e 0x208400182e70086 0x2f3c0eb40399082) (w 0xe40018255107a 0x19b450f409b8086 0x2a60e7851909ae 0x28341e5886d0a1d)) (q (w 0x139403740b58a32 0x1d4405a8d0b102a 0x198c34e86ef0152 0xd6c45f86730cea) (w 0x1f343f18843060e 0xe4001809b107a 0x70c388406f8086 0x4cc0b480870246))) (q (q (w 0x10c2898095016a 0x20f404d806f0342 0x149201cc8410072 0x15fc399406f93a2) (w 0x26e2bf8734812b 0x1cca054c0030741 0x279a05ac001094a 0x73c12640c78272)) (q (w 0x3ac06f80b481e7 0x3de5668816816b 0xf8a01ec3050079 0x27442a040c7818e) (w 0x4162ae843681ff 0x1963ee80650fb5 0x1aa088c57f0e59 0xb9c000872501c6)))) (q (q (q (w 0xc14071879880d7 0x2b6056873b0d36 0x4419e827d11ed 0xaa41ad801189ba) (w 0x1f8c4108843102a 0x148407f8a210f9a 0x138208fc83d0006 0xa44ad81c50336)) (q (w 0x1cca09ac5410822 0x4d440a857f007a 0xe843e687e31042 0x47c20e8541089e) (w 0xe441e82e70006 0x47e0018118807b 0x27fc47e8baf1059 0x21c3f181e702ee))) (q (q (w 0x684012801f12be 0xc41e8039023e 0x7e410803d000e 0x210c012c3d10fc5) (w 0x1074247403d8f9a 0x7e01c883d003e 0xcc201cc3531739 0x104a08fc30501c6)) (q (w 0x2514019405b80b6 0x2a443bc40338eee 0xb9c3bb86910c76 0x7c01387630ec2) (w 0x85405e41358006 0x38c15d40bd82ea 0x22c2071c42f103a 0x2f245c08a3d0576))))))) (q (q (q (q (q (q (w 0x4e60ba85e905ce 0x4f63ac81bd0e31 0x2f720a7c0030fc9 0x2cc1f084390112) (w 0xc00f80270ee6 0x313c10d897a8113 0x218445184850132 0x19dc0b186930dee)) (q (w 0x9fc27741598ce6 0xd545a4863d0432 0x111c0ac83a70756 0x1a120acc3070552) (w 0x56440b807b00ae 0x20bc05980890002 0x9c3b982e70f2e 0x53c3e78003003e))) (q (q (w 0x11c4114057908e 0x7c01387730113 0x14620aec0570006 0x1c60d0846b00e2) (w 0x22920afc41108c5 0x19ec32f86110482 0x146c510416186b6 0x1cfc2cb881702d7)) (q (w 0x212437e81610dae 0x5743e782a900e2 0x53c02b80bf060e 0x28f45c04057908e) (w 0x8a038c17504ba 0x1acc354865f0dee 0x29ec667835d06be 0x2b7c3f587db0b5a)))) (q (q (q (w 0xaa43ef8783013e 0xa3426b80708047 0xc3c1817b0fb6 0x10440a383bc80e3) (w 0x14b43ed874502bb 0x403887eb01ae 0x15c17387dd0046 0x9c3b187e90f82)) (q (w 0x4e2011c003003e 0xb9c090825d0e46 0xee40e640718a26 0x486591814a81af) (w 0x16b406b87db17be 0xee400080710fd6 0x1fa43b182a90046 0x7c01382e70f82))) (q (q (w 0x1f1a011c0570006 0x99404f817b02ca 0xa43e340718006 0x16b443984d709ba) (w 0x90c3e480710faa 0xcf2014c0030fa6 0x165c14185ab0072 0x58c33186f71146)) (q (w 0xe615488c70ce6 0x19ec351811b0af9 0x111c62e86d70daa 0x27c0bd80011036) (w 0x8c132851b0072 0xb9c00f80570052 0x166c08189ce80e3 0x1b2433986f71106))))) (q (q (q (q (w 0x40c44d87188207 0xf84020851b0c76 0x10618382a905ce 0x3040ac815d1039) (w 0x441487a31072 0xc1c020863b05ce 0x206a020c135003e 0x461ad8adf0022)) (q (w 0x20ca060c1470fcd 0x23a413c41038116 0x269c270853318ce 0x30408184130ae2) (w 0xed42088a2115ce 0x14c414640c1897e 0x4400080c11036 0x1043cf8827109e))) (q (q (w 0xa41548071026a 0x8c02b801f05ce 0x18240ea80828023 0x91c07d87248053) (w 0xa43ea85ad07fa 0x35c00087c7088e 0x9c17387610772 0x15c0088003003e)) (q (w 0xe2020c023060e 0x43a01cc2650a36 0xc071802b1982 0x35c000818d060e) (w 0xb9c02080390772 0x440118057003e 0x47c0d7804c8057 0x440d884f088e)))) (q (q (q (w 0xaa41dc80d70052 0x4401587d30eee 0x7c01382e70046 0x1f22008c0570006) (w 0x8e00180ab008e 0x1f72015c0ed0371 0x2f201cc763008e 0x1ba2020c56b1862)) (q (w 0xe941a183530216 0xaa4277827f0506 0x1844319817b101e 0x203c04c86d70cf6) (w 0xe4020804702f6 0x8c05f82650a36 0xc01380570022 0xca020c2e7003e))) (q (q (w 0x203a019cc5f013a 0x1b5c559859702d6 0x11c41485ad02c2 0xaa405f83070066) (w 0x4401180410072 0x8e001801f004e 0x8c3bb8047104d 0x44001801f004e)) (q (w 0xce56486dc8047 0x135c2d680398bb6 0xa428c87c70faa 0x1f4c121876101ae) (w 0xc00f802705ce 0x8c00880bf0342 0x1b5c3c5402980ae 0x1d8c3bc816101ae)))))) (q (q (q (q (q (w 0x10615482e70d22 0x16b43ed81130241 0x4f2023c7eb01ae 0x68409980e3010e) (w 0x176a026c307017e 0x1342d681610dce 0x104023830701ae 0x2292020c155017e)) (q (w 0xe2c33982390e46 0xa2c26b80871592 0x34ec28c81331036 0x1fa43bb884f01ae) (w 0x8c01481550082 0x15c00881a1017e 0xc00f802705ce 0x4401a81d08023))) (q (q (w 0x61c0304023803e 0x46008801f0046 0xb9c05440238a4a 0x17f43208922804f) (w 0xa62bc84f70816 0x1ec05981030d09 0x8e01380290046 0x15fc39a829702d9)) (q (w 0x2c442bc87cf102e 0xb9c000814f0022 0x153408e88aa8053 0x14bc0178565084a) (w 0x84c106857b0726 0x7c173806f0052 0xcd2014c0230022 0x7c059890b033a)))) (q (q (q (w 0x27f44fd82568083 0x28cc39a857f0af2 0x111c62e86d50d32 0x428d87cf102e) (w 0x8c01480110082 0x502023c2e7004e 0x135c65184c3027e 0xac6418753156e)) (q (w 0x1b5c36a865f0d46 0x3bc40b844718ba 0x402387970f9e 0x8c014851b0082) (w 0x2a5c411802705ce 0x15fa011c01f0022 0x15341e940298c7e 0x123c2bc8b108057))) (q (q (w 0xe4c015802e8083 0x123a015c041041a 0x123a017c96b0af2 0xbe41d802f0a02) (w 0x106008848f0045 0x2f041c480f3004d 0xbc0208501041e 0xb9c00f80110056)) (q (w 0x2492013c0230006 0x9c0208501080e 0x95c2b440238046 0x14aa013c3b50822) (w 0x21b400f8027080a 0x205c5668772804f 0x1f3c015c7e51092 0x106011802f8006))))) (q (q (q (q (w 0x4485808b02ad 0x2cc424881700b2 0xb9c41180410f2e 0x17a020c023003e) (w 0xc02080890006 0x11e0138041803e 0x9c011857f00d5 0x4402388cb0692)) (q (w 0x2b43f5404d803e 0x1f6c5e480d880af 0x1c7c02c406b8fba 0x47c396806f8e5e) (w 0xaa42bf805700d6 0x232c1a4804d0002 0x9c01182e70006 0x9e00f8011008e))) (q (q (w 0x21c25b81051431 0x15fc2af8c410b1a 0x9c00385470692 0x7c1738003008e) (w 0x3e402040278022 0x9c00f80111506 0x1274341848e804f 0x8c001802a8083)) (q (w 0x1f3c00880270082 0xac07981ca8057 0x401187cf0552 0x440138041093a) (w 0xc21f402b85ce 0x1d4c0de8712808f 0x11c3f280f30792 0x8c001802b0342)))) (q (q (q (w 0x186c00880270082 0x8e0138011003e 0x2122013c4551099 0x3343e7814f01ee) (w 0xb9c008851f0c9a 0xae00f8023177a 0x33401a80b3024d 0x7c008851f0c9a)) (q (w 0xae015802305ce 0x240138b2b02dd 0xf342c18b108013 0x1f4416084610426) (w 0x3345538009005a 0xac003851f0c9a 0x8c173801f0022 0x8408682ae804f))) (q (q (w 0x44011851f004e 0x2e44a24011803e 0x4545c0401f8006 0x8e008801a8043) (w 0x10c1cf80110f6d 0x1de45268cf4804f 0xae5de809f15be 0x3d439e813112c9)) (q (w 0x111c146894b09ae 0x15cc02a851b02f2 0x1dac01580af04ca 0x1d6c3af8bbd0ee6) (w 0x1ddc3b087630022 0xb600180b9004e 0x22bc3b484d70031 0xb43bc835b00b2))))))))) (q (q (q (q (q (q (q (w 0x1dcc3b5802b015e 0x1d843ad8763177a 0xc05c80270eee 0x9c0bf8bbc8033) (w 0x1de2015c0030172 0x2ef43b9802b031a 0x9c3bb87610ec6 0x2932020c0030172)) (q (w 0xd6c457854900ea 0xb400c87791612 0x2ef43b980410ed6 0x1d8c3b08777004e) (w 0xc05c80110ebe 0xc0808c5e8033 0xd6c5648d22805b 0xb43bc8a4d003e))) (q (q (w 0x1dac18f809d0ed2 0x1d7c2af8c5f0ad6 0x2fc3b187610022 0x1dcc0138bbd0032) (w 0x2ba200fc0030172 0x135c1ad8ac90dda 0x35c28c87790ed2 0x2ef43b9801f0056)) (q (w 0x1d8c3b08777004e 0x2fc0d080030172 0x66011839f0032 0x32b200fc4110141) (w 0x59a011c73501c2 0x15e412481b7067e 0x8c259857f13fa 0x1dcc40b82d5088e)))) (q (q (q (w 0x424057814f0f9e 0x2a41088003003e 0x35200fc83d0032 0x640548211076a) (w 0x21244f288168047 0x53c011801f1046 0x1f42011c7730f9e 0x101c20a852503fa)) (q (w 0x2a9c3dd80090a5e 0x8c28f818713e6 0x640548211107a 0x844208805a8013) (w 0xba011c0190152 0x2441e8023003e 0x2441e802300c2 0x2dc4562816e8013))) (q (q (w 0x3c467484ab007e 0x1c1088ce50df2 0x157c191856b18be 0x53c0da8822803f) (w 0x2406387730012 0x210a004c0190006 0x94290800901fe 0x14840018a210f9a)) (q (w 0x961a485408047 0x6400480fd0045 0x1f246098062804f 0x514032402b815e) (w 0x108c057402d8fd6 0x25c2017c0191196 0x50c45c806900e6 0x1634541828b1a3e))))) (q (q (q (q (w 0x1cb407086370e16 0xb40178acd06b6 0x151c3f083490056 0x8c54b88cb015e) (w 0xc00c80a90012 0x4bc0044027804e 0x1074436803c8057 0xae01580090006)) (q (w 0x24015802711ad 0x1752016c771004f 0x2a5c3bc8abd01fa 0x9c3b0802d0ec6) (w 0x9e00480190006 0x9c00c861b0045 0x350407340238012 0xc841108b19011a))) (q (q (w 0x12a428c809713b2 0x11e42478427086e 0x28644de85e70962 0x151c4658a83095a) (w 0x84400180230056 0x2401380190152 0x1b401881888047 0x11e42bf84a905c6)) (q (w 0x151c54184b318ae 0x15ac191895f003e 0x2a4001855f18be 0x8c0d080190012) (w 0x640018023018e 0x1faa001c01108d2 0xa004c7dd16ee 0xe540014011866e)))) (q (q (q (w 0x7e15a80028033 0xa011c2b70005 0xdc4001402786e6 0xb62da80028057) (w 0xa017c1510005 0x5240014031829a 0xfe1a88002807b 0x7ca020c3790005)) (q (w 0xe6c00140438022 0x1361ce8002808f 0xa02ac34d0005 0xd1c0014057869e) (w 0x18e32d800280b7 0xa032c0d10005 0x441b54069972e 0x1c6129800280db))) (q (q (w 0xa03ac3770005 0x114001407b935a 0x20e00882c8808b 0x52001c07f0005) (w 0xf410540118022 0x1e743ed40158062 0x3ac00640318f52 0xbba03fc0010f52)) (q (w 0x1eb2043c2a505fe 0x148403d896104ba 0x257c3884089907a 0x37c46f81928117) (w 0x1ae409b8814811b 0x165c220821912f2 0x19cc17686f7129a 0x9fc1d5891b032e)))))) (q (q (q (q (q (w 0xc1c2d68793043e 0x2661838c64812f 0x137430183651271 0x4ec06f81230496) (w 0x6440c9877d010e 0x2a8404b886d102a 0x58c42883070a42 0x20ac42185ad0132)) (q (w 0x33c34040878f26 0x1ccc672888f024a 0x1c44151800101ba 0x228c60e82f31972) (w 0xa1c14080a180f2 0x2640b1808700e6 0x20b42d683070452 0x2a8442088430fc6))) (q (q (w 0x20f4290807b0112 0x2263db87710032 0x252045c0790115 0x154c5fc87e3075e) (w 0x2fe43f140a98116 0x2d405482e91236 0x2a6045855304fe 0xd4c1448249007d)) (q (w 0x643f185e30522 0x230c30682f50546 0x2d40c9862f0c62 0x22c4af87110152) (w 0x224086807b105a 0x1edc3b88521107a 0x69c0d681228113 0x64054c7e319da)))) (q (q (q (w 0x252044c7710112 0x1f8c3b88287071a 0x204ac5211542 0x1b3414440ab8a4a) (w 0x100426e838e815b 0x10e421b882107aa 0x256c3888815014e 0x3ac056807300f2)) (q (w 0x210c65c87330156 0x1dc404a85211542 0x25600c883d0fc6 0x15fc39983050119) (w 0x148413f82811542 0x1f8c3b8883d012a 0xa0c65c408d8032 0xffc2bf873304fa))) (q (q (w 0x1dc4290808d0492 0x1a2046c0190fc6 0x20f4044808d0ae6 0x191c04b828880d3) (w 0x23618383ab0ce6 0x1dc403982870141 0xc1c1d5867302c6 0x12c0298042812b)) (q (w 0x23410080e501d2 0x2540438193032e 0xeac3398aa110a2 0x1dc43c9883d0a42) (w 0x1f8c0348841060e 0x21a021c8430032 0x20f4021828f0502 0x210400c87e30ee2))))) (q (q (q (q (w 0x16ac123404380d2 0x10c0138573173a 0x1f8c0348841060e 0x1edc00c883d0112) (w 0x6405487708087 0x34c09140438086 0x36c2d98367005e 0x210c096808f0382)) (q (w 0x214435486730fc6 0xe3413f82f28097 0x262029c0df060a 0x15fc42080698b5a) (w 0x214446180530e66 0x1f8c42181910c5e 0x10c0968aa10032 0x24541ef40878a42))) (q (q (w 0xb4400b815a8113 0x5405287511586 0x224000888f0d02 0x256c21c881507aa) (w 0x21c03980790e22 0x1e4c290805d058e 0x643f188431056 0x1c4200ac043025a)) (q (w 0x210405a895f0096 0x210c0c8885100d2 0x48a00bc12d0fc6 0xa044e480df1192) (w 0x1a7440a8401031e 0x1a44ad843710a2 0x5c039808b1082 0x210c3f18015105a)))) (q (q (q (w 0x4b4290807b0032 0x20f43db87710086 0x148402b8960802b 0x5600a8043107a) (w 0x15cc00c8a1f0ec5 0x5d43718b6910de 0x42a00bc7730032 0x643f240438082)) (q (w 0x15e08480250097 0x14c39a802900ed 0x2bac31788c311c6 0x26a014c00101d6) (w 0x223414382811972 0x9402b802900e6 0xa600b80150212 0xa400c8483001d))) (q (q (w 0xafc00a83e10772 0xa400b8015013e 0x25cc010874480a7 0x18bc38280311862) (w 0x111c4eb800d00f2 0x5d42b9817b0fb6 0xa400a80190096 0x5c029800101d6)) (q (w 0x5c01482be8043 0x2b1c5c940318042 0x46c2238757096a 0x214433988c71036) (w 0x221c695404b95d6 0x2544143828105e6 0x9c2e48b9c80af 0x30c44b98be102de))))))) (q (q (q (q (q (q (w 0x9e2b98717111a 0x9c18388db118d 0x12c0398079050e 0x84018817502f6) (w 0xa4029800101d6 0x5e00d8015002e 0x8645a84af009d 0x29b421d80850331)) (q (w 0x57c0ff802f07ca 0x10441da80cd0162 0x2144471867300ee 0x40758aeb0c5e) (w 0x9e3f282bf0212 0xa6039890b0029 0x32e415f888d0135 0x1cc14382810fca))) (q (q (w 0x6400a8017004e 0x37c4ce8010804f 0x2074414884f060a 0x1e8c41c819f0fd6) (w 0x1ce426e800a8023 0x145c06f87ff0376 0x2b14204800f12a2 0xee41f088cb0022)) (q (w 0x5400b802715be 0x145c2bf89968017 0xd2407e8b1b0fb6 0x2bac31788e301d6) (w 0x260048744801f 0x2428b81c90c65 0x104406b8ae70102 0x2bac42886a901d6)))) (q (q (q (w 0x3c0068001001e 0x40758aeb0c5e 0x5400b80270016 0x2e2bf806a8013) (w 0x32e4088857f00dd 0xd2407e84230016 0x213a005c0010c36 0x363f588290192)) (q (w 0x1e0c3ed80590fb9 0x203c064881a801f 0x10041ea8b268023 0xbe03984370872) (w 0xbc29883071681 0x340078011088e 0x77c3a2400d81d6 0x1f6c38284471726))) (q (q (w 0x1c2c22686fa801f 0x3c02b81e50472 0x3421b81330802 0x4075800b1886) (w 0x1e414382810052 0x5c013800900e6 0x1dcc004c019002a 0x1b041e08a488017)) (q (w 0xda41198c3f0a4e 0x21cc2f685d7059e 0x13a43778861115e 0x28c39e86ab0d5a) (w 0x1dac4a287770102 0x104406b80fd15ce 0x5c3bc876d0eb6 0x360058009002a))))) (q (q (q (q (w 0x25143bb886f10e5 0x232c00c876b0baa 0x2400b80150772 0xa32007c00d0016) (w 0x5c3ad876b0baa 0x343b4800f0ece 0xd9c49b40118012 0x1d8c43782470ade)) (q (w 0x8e439e80210eee 0x25143bb8b230e3a 0x3c3b380110c36 0x1de4005800d0ed2) (w 0x6c0048015002e 0x27462f4009808e 0x17c004400b8012 0x6b401d400d8032))) (q (q (w 0x34004801b0fca 0x82a006c019008e 0x12a4033842b00ca 0x257c50c8a830afe) (w 0xfc401b400f988e 0x87c00e8c1d0462 0x86435c861702a6 0x197c36881f50b2a)) (q (w 0x111c245869b0d2a 0x2b5a008c5ad01d6 0xc00f803f0126 0x1c461885c50056) (w 0xe21a8439007a 0x137403f86a10985 0x10d42008003036a 0x4a422380070342)))) (q (q (q (w 0x4ec0084003817e 0x86435c82d1032a 0x18d436881f50b2a 0xf54245869b0d2a) (w 0x10c05d85ad0006 0x3ac67286f9014a 0x311c16e808f0036 0x317c2af800f10ce)) (q (w 0x4a422381a10e1e 0x2405f800d0016 0xe00480a9008e 0x238c19980470035) (w 0x111c20084c30d42 0x13c41fa8129086a 0x146468c8cbf09ae 0x6840018181018e))) (q (q (w 0x3400480bf000e 0x1e3b980038032 0x10c4a285d50071 0x1ddc437800b0ed2) (w 0x15ac62f855f001e 0x2405f81a1000e 0xc3b880470006 0x1ddc4ba887e800f)) (q (w 0x135c02887790066 0x8e43b481b11436 0x1c0f68bc5049a 0x2405f81a10ec6) (w 0xe02680190006 0xf8c2788045055d 0x1d2003c00300c2 0xc239400984ba)))))) (q (q (q (q (q (w 0x318a006c83d0017 0x15cc292871b00b6 0x3e005812b0006 0x340078025022d) (w 0x3e0018034801b 0xc006851f0199 0x145c33c87c4801b 0x1e5c40b83050026)) (q (w 0x1ee41228735105e 0x342608bbd0fca 0x360018047001e 0x36006800311ad) (w 0x2f9c10582070195 0xed42088a0700c6 0x343f1400f8006 0xc1403985168023))) (q (q (w 0x1edc399804901be 0xc0238497155a 0x254a009c011001a 0x5628b8281050e) (w 0x13045568733060a 0x4c3db8003008e 0x46023800d0022 0x1f8c00188d70fc9)) (q (w 0x266423b80b68027 0x5e0018047005a 0x5f4011823b0d69 0x141f287d10c16) (w 0x37c00a4005802e 0x4c39187b70e66 0x360238011001a 0x34008c0031559)))) (q (q (q (w 0x34003855e801b 0x30d2009c7e3000f 0x134009800d000e 0x3c04840078032) (w 0x3e2528006801b 0xc4422084b50f71 0x10d402a807307aa 0x5bc21383ff086e)) (q (w 0x3c0008aa70f12 0x2ef428f80c50b72 0x1f92009c83d0006 0x2ef4009c013057e) (w 0x56023883d0006 0xc10180090e35 0x2c3f140098ae6 0x12f412c806c8037))) (q (q (w 0x97447b8313061e 0x1042fe84d7143e 0x17a40018741020e 0x1ecc3bd80090ae6) (w 0x349c34485fc803b 0x5a426f8a4706a6 0x1ec40058573003a 0x30c4a480090f5e)) (q (w 0x2c2b9801b1082 0x2600a8009001a 0x1c00783490afd 0x2b8c002400b802a) (w 0x147c03d87491542 0x1600a800d0006 0x10241e385750bc9 0x2c0028015000e))))) (q (q (q (w 0x1f41438082801f 0xc1c66785170d66 0x210441088151086 0x1f8c3db800301d6) (w 0x34002800f0002 0x11c008800b0012 0x1840c2883c800b 0x29c2d940098006)) (q (w 0x407580130472 0x2c0038009001e 0x14001800d00c2 0xc00680610f6e) (w 0x11c0018aad000a 0x5a002c05f0003 0x146728aa1188e 0x42b580030a3e))) (w 0x1a001c0010232 0x41f180030472 0x19009a 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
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
  have u87 := (R u23 Z1129 23)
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
  have u56 := (R u63 (R u55 (R u23 Z2815 23) 55) 63)
  have u51 := (R u63 (R u55 (R u23 Z2824 23) 55) 63)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4116,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z890 18),Z1852,Z3318⟩,⟨(R u103 Z330 103),(R u55 (R u23 Z1139 23) 55),(R u98 Z2161 98),Z3633⟩,⟨Z554,Z1398,Z2369,Z3901⟩,⟨Z719,Z1541,Z2795,Z3986⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4135 u51 51),(R u65 Z116 65),(R u65 Z116 65)⟩,Z952,(R u40 (R u34 Z1917 34) 40),Z3432⟩,⟨(R Z404 u104 104),(R Z1229 u87 87),(R u108 Z2257 108),Z3737⟩,⟨Z599,Z1429,(R Z2538 u97 97),Z3921⟩,⟨Z777,(R u95 (R Z1600 u87 87) 95),(R (R Z2959 u123 123) u125 125),Z4014⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4156 u51 51),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1009 82),Z2064,Z3496⟩,⟨(R u65 Z449 65),Z1282,Z2283,Z3800⟩,⟨Z638,(R (R Z1471 u31 31) u61 61),(R (R Z2646 u119 119) u123 123),Z3944⟩,⟨Z793,(R u34 Z1719 34),Z3001,Z4050⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1094 18),(R Z2112 u97 97),Z3582⟩,⟨Z519,(R u82 Z1332 82),Z2335,Z3860⟩,⟨Z667,Z1510,(R u117 Z2736 117),Z3965⟩,⟨Z819,(R u103 Z1789 103),Z3112,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4121,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z902 82),(R u103 Z1882 103),Z3328⟩,⟨(R u103 Z341 103),(R (R u23 Z1150 23) u31 31),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3644⟩,⟨Z560,Z1402,Z2375,Z3907⟩,⟨Z723,Z1547,(R (R Z2907 u119 119) u128 128),Z3995⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4140,(R u65 Z127 65),(R u65 Z127 65)⟩,Z970,(R u98 Z1938 98),Z3452⟩,⟨(R u1 Z411 1),Z1248,(R u108 Z2262 108),Z3758⟩,⟨(R u108 Z611 108),Z1436,(R u34 (R u18 Z2561 18) 34),Z3926⟩,⟨Z781,(R (R Z1630 u31 31) u64 64),(R (R Z2964 u123 123) u125 125),Z4035⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4164 u56 56),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1023,Z2083,Z3539⟩,⟨Z459,(R u18 Z1290 18),(R (R Z2302 u47 47) u61 61),Z3817⟩,⟨Z650,(R u95 Z1476 95),Z2679,Z3950⟩,⟨Z797,(R u98 Z1736 98),Z3010,Z4056⟩⟩,⟨⟨Z282,(R u82 Z1108 82),(R u34 Z2122 34),Z3594⟩,⟨Z529,Z1343,Z2345,Z3866⟩,⟨Z671,Z1520,(R (R (R u117 Z2750 117) u119 119) u125 125),Z3971⟩,⟨Z823,(R u40 (R u34 Z1800 34) 40),Z3177,Z4077⟩⟩⟩,⟨⟨⟨⟨Z88,Z4125,Z88,Z88⟩,(R u82 Z909 82),(R u117 (R u103 Z1892 103) 117),Z3339⟩,⟨Z380,(R u23 Z1190 23),Z2211,Z3703⟩,⟨(R Z588 u44 44),Z1411,Z2381,(R Z3912 u51 51)⟩,⟨(R (R Z748 u31 31) u47 47),Z1551,Z2912,Z4000⟩⟩,⟨⟨⟨Z139,(R Z4146 u56 56),Z139,Z139⟩,(R u18 Z984 18),(R Z1955 u104 104),Z3464⟩,⟨(R u1 Z421 1),Z1260,(R u108 Z2268 108),Z3763⟩,⟨Z622,Z1440,(R u98 (R u82 Z2587 82) 98),Z3933⟩,⟨Z785,(R u95 Z1637 95),Z2972,Z4041⟩⟩,⟨⟨(R u65 Z225 65),Z1057,Z2096,Z3559⟩,⟨Z491,(R u18 Z1303 18),(R (R Z2325 u111 111) u125 125),Z3835⟩,⟨Z654,(R Z1498 u125 125),Z2690,(R Z3955 u51 51)⟩,⟨Z808,(R u98 Z1742 98),Z3016,Z4062⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1115 82),(R u34 Z2137 34),Z3613⟩,⟨Z541,(R (R Z1364 u31 31) u59 59),Z2359,Z3875⟩,⟨Z703,Z1532,(R (R Z2776 u53 53) u56 56),(R Z3975 u51 51)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u40 (R u34 Z1812 34) 40),(R (R Z3200 u61 61) u64 64),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4130,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 (R Z916 u66 66) 82),Z1905,Z3412⟩,⟨Z391,Z1225,(R u108 Z2253 108),Z3722⟩,⟨Z593,Z1415,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3917⟩,⟨Z761,(R u127 (R u95 Z1589 95) 127),(R (R Z2935 u59 59) u61 61),(R Z4010 u56 56)⟩⟩,⟨⟨⟨Z172,Z4151,Z172,Z172⟩,(R u82 Z998 82),(R (R (R (R u103 Z2009 103) u104 104) u111 111) u119 119),Z3489⟩,⟨(R u65 Z441 65),Z1271,(R u108 Z2272 108),Z3773⟩,⟨Z632,Z1452,(R (R Z2641 u119 119) u123 123),Z3938⟩,⟨Z789,(R u34 (R u1 Z1663 1) 34),Z2994,(R Z4046 u56 56)⟩⟩,⟨⟨(R u65 Z232 65),Z1076,Z2103,Z3574⟩,⟨Z504,(R u82 Z1323 82),Z2330,Z3848⟩,⟨Z659,Z1503,Z2697,Z3960⟩,⟨Z815,(R u103 Z1777 103),(R (R Z3093 u59 59) u64 64),Z4068⟩⟩,⟨⟨(R u23 Z308 23),Z1126,(R u108 (R u98 Z2154 98) 108),Z3618⟩,⟨Z545,(R u95 Z1378 95),Z2364,Z3895⟩,⟨Z714,Z1536,(R u117 Z2787 117),Z3980⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1829 98),(R (R Z3225 u125 125) u128 128),Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4117,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z891 18),(R (R Z1875 u39 39) u53 53),Z3323⟩,⟨Z331,(R u55 (R u23 Z1142 23) 55),Z2170,Z3637⟩,⟨Z556,Z1399,Z2370,Z3902⟩,⟨Z720,Z1542,Z2805,Z3987⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4137 u56 56),(R u65 Z118 65),(R u65 Z118 65)⟩,Z963,(R u34 Z1924 34),Z3434⟩,⟨(R Z405 u104 104),Z1235,(R u108 Z2258 108),Z3739⟩,⟨Z605,Z1430,(R u34 (R u18 Z2551 18) 34),Z3923⟩,⟨Z778,Z1606,(R (R Z2960 u123 123) u125 125),Z4015⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4157 u51 51),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1011 82),Z2067,Z3509⟩,⟨(R u65 Z450 65),Z1283,(R (R Z2297 u47 47) u61 61),Z3810⟩,⟨Z645,(R (R Z1473 u31 31) u61 61),Z2647,Z3945⟩,⟨Z794,(R u34 Z1720 34),Z3003,Z4051⟩⟩,⟨⟨Z244,(R u18 Z1095 18),(R Z2114 u97 97),Z3589⟩,⟨Z522,(R u82 Z1334 82),Z2337,Z3861⟩,⟨Z668,Z1513,(R (R (R u117 Z2747 117) u119 119) u125 125),Z3966⟩,⟨Z820,(R u103 Z1790 103),(R u108 Z3113 108),(R Z4073 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4122,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z903 82),(R u117 Z1886 117),Z3333⟩,⟨(R u103 Z344 103),Z1182,(R (R Z2196 u47 47) u59 59),Z3651⟩,⟨Z562,Z1403,Z2376,Z3908⟩,⟨Z724,Z1548,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3996⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4141 u51 51),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z971 18),(R u98 Z1948 98),Z3460⟩,⟨(R u1 Z414 1),Z1251,(R u108 Z2265 108),Z3759⟩,⟨Z612,Z1437,(R u98 (R u82 Z2577 82) 98),Z3929⟩,⟨Z782,(R (R Z1631 u31 31) u64 64),Z2965,Z4036⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4165,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u23 Z1025 23),Z2088,Z3540⟩,⟨(R Z484 u2 2),(R u18 Z1293 18),Z2307,Z3823⟩,⟨Z651,Z1478,Z2680,Z3951⟩,⟨Z804,(R u98 Z1737 98),Z3012,Z4058⟩⟩,⟨⟨Z287,(R u82 Z1109 82),(R u34 Z2125 34),Z3595⟩,⟨Z531,Z1349,Z2356,Z3868⟩,⟨Z694,Z1525,(R (R u117 Z2751 117) u125 125),Z3972⟩,⟨Z827,(R u34 Z1802 34),Z3196,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4126,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z910 82),(R u103 Z1893 103),Z3341⟩,⟨Z382,Z1222,(R (R Z2222 u111 111) u123 123),Z3716⟩,⟨(R Z589 u44 44),Z1412,Z2435,(R Z3914 u56 56)⟩,⟨(R (R Z749 u31 31) u47 47),Z1552,Z2922,(R Z4005 u51 51)⟩⟩,⟨⟨⟨Z158,Z4147,Z158,Z158⟩,(R u18 Z985 18),(R u103 Z1997 103),Z3465⟩,⟨(R u1 Z423 1),Z1265,(R u108 Z2269 108),Z3764⟩,⟨Z628,Z1441,Z2623,(R Z3934 u51 51)⟩,⟨Z786,(R u95 Z1640 95),Z2978,Z4042⟩⟩,⟨⟨(R u65 Z226 65),(R u117 Z1058 117),Z2097,Z3560⟩,⟨Z492,(R u18 Z1306 18),(R (R Z2326 u111 111) u125 125),Z3837⟩,⟨Z656,Z1500,Z2691,(R Z3957 u56 56)⟩,⟨Z810,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3017,Z4063⟩⟩,⟨⟨Z300,(R u82 Z1119 82),(R u108 (R u98 Z2145 98) 108),Z3614⟩,⟨Z542,(R (R Z1366 u31 31) u59 59),Z2361,Z3876⟩,⟨Z704,Z1533,(R u117 Z2781 117),(R Z3977 u56 56)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1815 34),(R (R Z3201 u61 61) u64 64),(R Z4091 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4131,(R u1 Z103 1),(R u1 Z103 1)⟩,Z917,(R u40 (R u34 Z1906 34) 40),Z3415⟩,⟨Z400,Z1226,(R u108 Z2254 108),Z3724⟩,⟨Z594,Z1424,Z2488,Z3918⟩,⟨(R u95 Z764 95),(R u127 (R u95 Z1592 95) 127),(R (R Z2938 u59 59) u61 61),Z4011⟩⟩,⟨⟨⟨Z175,Z4152,Z175,Z175⟩,(R u82 Z1000 82),(R (R (R u103 Z2010 103) u111 111) u119 119),Z3491⟩,⟨(R u65 Z443 65),Z1273,(R u108 Z2273 108),Z3774⟩,⟨Z633,Z1455,(R (R Z2642 u119 119) u123 123),Z3939⟩,⟨Z790,(R u34 (R u1 Z1666 1) 34),Z2995,Z4047⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1083 18),Z2106,Z3575⟩,⟨(R Z510 u66 66),(R u82 Z1325 82),Z2331,Z3854⟩,⟨Z663,Z1504,Z2699,Z3961⟩,⟨Z816,(R u103 Z1778 103),(R (R (R Z3094 u44 44) u59 59) u64 64),Z4069⟩⟩,⟨⟨(R u23 Z314 23),(R u23 Z1130 23),(R u108 (R u98 Z2157 98) 108),Z3619⟩,⟨Z546,(R Z1391 u123 123),Z2365,Z3896⟩,⟨Z716,Z1538,(R u117 Z2788 117),Z3983⟩,⟨(R u82 (R u65 Z862 65) 82),(R u108 (R u98 Z1839 98) 108),(R (R Z3226 u125 125) u128 128),Z4101⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4118 u51 51),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 (R Z900 u2 2) 18),(R u103 Z1880 103),Z3325⟩,⟨(R u103 Z333 103),(R u55 (R u23 Z1145 23) 55),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3639⟩,⟨Z558,Z1400,Z2371,Z3903⟩,⟨Z721,Z1545,Z2898,Z3988⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4138,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z964 u87 87),(R u98 Z1936 98),Z3437⟩,⟨Z406,Z1239,(R u108 Z2259 108),Z3741⟩,⟨(R u108 Z606 108),Z1432,(R u34 (R u18 Z2557 18) 34),Z3924⟩,⟨Z779,(R (R Z1628 u31 31) u64 64),(R (R Z2961 u123 123) u125 125),Z4016⟩⟩,⟨⟨⟨Z194,(R Z4162 u56 56),Z194,Z194⟩,(R u82 Z1012 82),Z2070,Z3524⟩,⟨(R u65 Z452 65),Z1285,(R (R Z2299 u47 47) u61 61),Z3813⟩,⟨Z646,(R u95 Z1474 95),(R (R Z2670 u51 51) u56 56),Z3946⟩,⟨Z795,(R u34 (R Z1729 u2 2) 34),Z3004,Z4054⟩⟩,⟨⟨Z275,(R u82 Z1103 82),(R Z2115 u97 97),Z3591⟩,⟨Z524,Z1337,Z2339,Z3863⟩,⟨Z669,Z1515,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3967⟩,⟨Z821,(R u103 Z1791 103),(R u108 Z3117 108),(R Z4075 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4123,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z906 82),Z1887,Z3335⟩,⟨(R Z347 u87 87),(R u23 Z1184 23),(R u108 Z2200 108),Z3670⟩,⟨Z564,Z1404,Z2377,Z3909⟩,⟨Z725,Z1549,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3997⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4142 u51 51),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z981 18),(R u98 Z1949 98),Z3462⟩,⟨(R u1 Z417 1),Z1256,(R u108 Z2266 108),Z3760⟩,⟨Z618,Z1438,(R u98 (R u82 Z2583 82) 98),Z3930⟩,⟨Z783,(R u95 Z1633 95),Z2966,Z4039⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4166,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u23 Z1037 23),Z2089,Z3543⟩,⟨Z486,(R u18 Z1297 18),(R (R Z2323 u111 111) u125 125),Z3830⟩,⟨Z652,(R u95 Z1484 95),Z2681,Z3952⟩,⟨Z805,(R u98 Z1739 98),Z3013,(R Z4059 u51 51)⟩⟩,⟨⟨Z288,(R u82 Z1113 82),(R u34 Z2134 34),Z3596⟩,⟨Z532,Z1355,Z2357,Z3873⟩,⟨Z695,Z1528,(R (R (R u117 Z2752 117) u119 119) u125 125),Z3973⟩,⟨Z828,(R u34 Z1803 34),(R (R Z3198 u61 61) u64 64),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4127 u51 51),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z912 82),(R u117 (R u103 Z1894 103) 117),Z3349⟩,⟨Z385,Z1223,(R u108 Z2250 108),Z3718⟩,⟨(R Z590 u44 44),Z1413,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3915⟩,⟨(R (R Z750 u31 31) u47 47),(R u127 (R u95 Z1583 95) 127),(R (R Z2933 u59 59) u61 61),(R Z4006 u51 51)⟩⟩,⟨⟨⟨Z161,Z4148,Z161,Z161⟩,Z995,(R (R (R (R u103 Z2005 103) u104 104) u111 111) u119 119),Z3467⟩,⟨(R u65 Z437 65),Z1267,(R u108 Z2270 108),Z3765⟩,⟨Z630,Z1442,Z2630,(R Z3936 u56 56)⟩,⟨Z787,Z1643,Z2990,Z4043⟩⟩,⟨⟨(R u65 Z227 65),(R u117 Z1059 117),Z2100,Z3561⟩,⟨Z497,(R u82 Z1316 82),(R (R Z2328 u111 111) u125 125),Z3840⟩,⟨Z657,Z1501,Z2694,Z3958⟩,⟨Z812,Z1746,Z3071,Z4064⟩⟩,⟨⟨Z302,(R u82 Z1120 82),(R u98 Z2148 98),Z3615⟩,⟨Z543,(R (R Z1367 u31 31) u59 59),Z2362,Z3879⟩,⟨Z705,Z1534,(R u117 Z2782 117),Z3978⟩,⟨(R u18 (R u1 Z838 1) 18),(R u108 (R u98 Z1827 98) 108),Z3221,(R Z4095 u56 56)⟩⟩⟩,⟨⟨⟨⟨Z113,Z4132,Z113,Z113⟩,(R u23 Z922 23),(R u34 Z1911 34),Z3417⟩,⟨(R Z401 u104 104),Z1227,(R u108 Z2255 108),Z3733⟩,⟨(R u108 Z595 108),Z1427,(R (R Z2511 u51 51) u53 53),Z3919⟩,⟨(R u95 Z767 95),(R u127 (R u95 Z1595 95) 127),Z2947,Z4012⟩⟩,⟨⟨⟨Z184,(R (R Z4154 u51 51) u56 56),Z184,Z184⟩,(R u82 Z1007 82),(R u40 Z2026 40),Z3493⟩,⟨(R u65 Z446 65),Z1277,(R u108 Z2274 108),Z3794⟩,⟨Z634,(R (R Z1469 u31 31) u61 61),(R Z2643 u119 119),Z3940⟩,⟨Z791,(R u34 (R u1 Z1668 1) 34),Z2997,Z4048⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1087 18),Z2109,Z3578⟩,⟨Z512,(R u82 Z1329 82),Z2332,Z3858⟩,⟨Z664,Z1507,(R u117 Z2732 117),Z3962⟩,⟨Z817,(R u103 Z1779 103),(R (R (R Z3096 u44 44) u59 59) u64 64),Z4070⟩⟩,⟨⟨(R u23 Z317 23),(R u55 (R u23 Z1133 23) 55),(R u108 (R u98 Z2158 98) 108),Z3620⟩,⟨Z547,Z1394,Z2367,Z3897⟩,⟨Z717,Z1539,Z2793,Z3984⟩,⟨(R u82 (R u65 Z864 65) 82),(R u108 (R u98 Z1840 98) 108),(R (R Z3227 u125 125) u128 128),Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4120 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z901 82),(R u117 (R u103 Z1881 103) 117),Z3327⟩,⟨(R u103 Z335 103),(R u55 (R u23 Z1148 23) 55),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3641⟩,⟨Z559,Z1401,Z2374,Z3904⟩,⟨Z722,Z1546,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3991⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4139,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z969 u87 87),(R u98 Z1937 98),Z3439⟩,⟨(R u1 Z408 1),Z1242,(R u108 Z2261 108),Z3756⟩,⟨(R u108 Z607 108),Z1433,(R u34 (R u18 Z2560 18) 34),Z3925⟩,⟨Z780,(R (R Z1629 u31 31) u64 64),(R Z2963 u125 125),Z4034⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4163 u56 56),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1021,Z2076,Z3536⟩,⟨Z455,Z1288,(R (R Z2300 u47 47) u61 61),Z3816⟩,⟨Z648,(R u95 Z1475 95),Z2678,Z3947⟩,⟨Z796,(R u98 Z1735 98),Z3007,Z4055⟩⟩,⟨⟨Z277,(R u82 Z1107 82),(R Z2116 u97 97),Z3593⟩,⟨Z525,Z1341,Z2343,Z3864⟩,⟨Z670,Z1516,(R (R u117 Z2749 117) u119 119),Z3970⟩,⟨Z822,(R Z1796 u97 97),(R (R Z3119 u123 123) u128 128),Z4076⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4124,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z907 82),(R u117 Z1888 117),Z3337⟩,⟨Z353,(R u23 Z1187 23),(R u108 Z2205 108),Z3697⟩,⟨Z565,Z1407,Z2380,Z3911⟩,⟨(R (R Z747 u31 31) u47 47),Z1550,(R (R Z2911 u104 104) u128 128),Z3998⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4145 u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z983 18),(R u98 Z1950 98),Z3463⟩,⟨(R u1 Z420 1),Z1259,(R u108 Z2267 108),Z3762⟩,⟨Z621,Z1439,(R u98 (R u82 Z2586 82) 98),Z3931⟩,⟨Z784,(R u95 Z1634 95),Z2968,Z4040⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4167,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1048 u53 53),Z2094,Z3553⟩,⟨Z489,(R u18 Z1299 18),(R Z2324 u111 111),Z3833⟩,⟨Z653,(R u95 Z1487 95),Z2682,Z3954⟩,⟨Z807,(R u98 Z1740 98),Z3015,(R Z4061 u56 56)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1114 82),(R u34 Z2135 34),Z3602⟩,⟨Z539,(R (R Z1363 u31 31) u59 59),Z2358,Z3874⟩,⟨Z702,Z1529,Z2753,Z3974⟩,⟨Z830,(R u40 (R u34 Z1811 34) 40),(R (R Z3199 u61 61) u64 64),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4129 u56 56),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z914 82),(R u117 Z1898 117),Z3357⟩,⟨Z387,Z1224,(R u108 Z2252 108),Z3719⟩,⟨(R Z591 u44 44),Z1414,(R u108 Z2474 108),Z3916⟩,⟨(R u95 Z758 95),(R u127 (R u95 Z1586 95) 127),(R (R Z2934 u59 59) u61 61),(R Z4009 u56 56)⟩⟩,⟨⟨⟨(R Z167 u2 2),Z4150,(R Z167 u2 2),(R Z167 u2 2)⟩,(R u82 Z997 82),(R (R (R (R u103 Z2008 103) u104 104) u111 111) u119 119),Z3488⟩,⟨(R u65 Z440 65),Z1268,(R u108 Z2271 108),Z3771⟩,⟨Z631,Z1447,Z2636,Z3937⟩,⟨Z788,(R Z1658 u128 128),Z2992,(R Z4044 u51 51)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1070 u87 87),Z2102,Z3572⟩,⟨Z498,(R u82 Z1319 82),Z2329,Z3841⟩,⟨Z658,Z1502,Z2696,Z3959⟩,⟨Z814,(R (R Z1769 u39 39) u51 51),(R (R (R Z3092 u44 44) u59 59) u64 64),Z4065⟩⟩,⟨⟨Z305,(R u82 Z1121 82),(R u98 Z2151 98),Z3616⟩,⟨Z544,(R u95 Z1368 95),Z2363,Z3881⟩,⟨Z706,Z1535,(R u117 Z2783 117),Z3979⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1828 98),(R (R Z3224 u125 125) u128 128),Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4134,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u23 Z934 23),(R u40 (R u34 Z1916 34) 40),Z3420⟩,⟨(R Z403 u104 104),Z1228,(R u108 Z2256 108),Z3735⟩,⟨(R u108 Z598 108),Z1428,(R u117 Z2525 117),Z3920⟩,⟨(R Z772 u111 111),(R u127 (R u95 Z1598 95) 127),Z2958,Z4013⟩⟩,⟨⟨⟨Z185,(R Z4155 u51 51),Z185,Z185⟩,(R u82 Z1008 82),(R u40 Z2029 40),Z3495⟩,⟨(R u65 Z447 65),Z1280,Z2276,Z3799⟩,⟨Z637,(R (R Z1470 u31 31) u61 61),(R (R Z2645 u119 119) u123 123),Z3942⟩,⟨Z792,(R u34 (R u1 Z1669 1) 34),Z2998,Z4049⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1089 18),(R Z2111 u97 97),Z3579⟩,⟨Z518,(R u82 Z1331 82),Z2333,Z3859⟩,⟨Z665,Z1509,(R u117 Z2733 117),Z3964⟩,⟨Z818,Z1780,(R u108 Z3111 108),Z4071⟩⟩,⟨⟨Z328,(R u55 (R u23 Z1136 23) 55),(R u98 Z2160 98),Z3632⟩,⟨Z551,Z1395,Z2368,Z3899⟩,⟨Z718,Z1540,Z2794,Z3985⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1841 98),Z3317,Z4115⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
