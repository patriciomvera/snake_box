import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2577892 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 15033172054) (lf 548871) (lf 548871)) (lf 102816082649227) (lf 114912858316945) (lf 3309875)) (node (lf 113811198713999) (lf 92487031301390908245950482) (lf 990912328639266970) (lf 3506547)) (node (lf 10330573028832560988168) (lf 68723570860061) (lf 127558517047462) (lf 123155772080156)) (node (lf 10537345169) (lf 5973286983) (lf 7852466233) (lf 12885426230))) (node (node (node (lf 1543626759) (lf 15033253984) (lf 1543626759) (lf 1543626759)) (lf 15906218125) (lf 63227757748243) (lf 3522881)) (node (lf 14027202705) (lf 12685090997) (lf 68725987057693) (lf 3506557)) (node (lf 50029859659787) (lf 139101174472877) (lf 68726792233005) (lf 119857371365406)) (node (lf 417827) (lf 50033081294923) (lf 139104597278908) (lf 113262180548666))) (node (node (node (lf 9740205152083120300038) (lf 16912449650) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1450033) (lf 16443449557) (lf 3342675)) (node (lf 14161436819) (lf 4362543159) (lf 139103322218653) (lf 9664610320)) (node (lf 120409073901723) (lf 1597507) (lf 7584194641) (lf 1597603)) (node (lf 1876149) (lf 14832738507) (lf 3383707) (lf 12885729344))) (node (node (lf 13624369291) (lf 106114751783057) (lf 123709622493337) (lf 3514795)) (node (lf 30238650327059) (lf 103916399648939) (lf 15101272273) (lf 10201415704)) (node (lf 157232243326990) (lf 1745097) (lf 1666395641519685682) (lf 11677384750)) (node (lf 7046897705) (lf 114363102478534) (lf 3522847) (lf 16107044931)))) (node (node (node (node (lf 1335431) (lf 16107044950) (lf 1335431) (lf 1335431)) (lf 3288703019) (lf 132506252353743) (lf 3506487)) (node (lf 96217938911367) (lf 98968060313746) (lf 1810525) (lf 3375481)) (node (lf 7969822186296669536392) (lf 106115557187765) (lf 16175145129) (lf 10469916700)) (node (lf 15100780689) (lf 5436416009) (lf 206715166064696) (lf 704566))) (node (node (node (lf 4764917767) (lf 868453) (lf 4764917767) (lf 4764917767)) (lf 3288719375) (lf 119860928987282) (lf 3227973)) (node (lf 3422724115) (lf 9002857885867424759956) (lf 123709890977997) (lf 85771570872336)) (node (lf 87421711769739) (lf 7084401006900703232156) (lf 1135039063399366860) (lf 10604068894)) (node (lf 1466531) (lf 58829979607051) (lf 3162371) (lf 12483076154))) (node (node (lf 1006739467) (lf 62125695688721) (lf 1540279456911474710) (lf 3490135)) (node (lf 46731190542357) (lf 4362543157) (lf 9298154428528259072156) (lf 10939990040)) (node (lf 8043492070650799079562) (lf 811075) (lf 132507057856721) (lf 1335382)) (node (lf 30239724199943) (lf 15906611405) (lf 3277077) (lf 12885835840))) (node (node (lf 1171471) (lf 106114751733905) (lf 119311240331416) (lf 3342691)) (node (lf 47830836371463) (lf 103366643826858) (lf 827491) (lf 86871887822876)) (node (lf 87421577519247) (lf 1876181) (lf 7852679253) (lf 13087653934)) (node (lf 15637749927) (lf 113813011087502) (lf 3260709) (lf 16912449603)))) (node (node (node (node (lf 1597579) (lf 14630559834) (lf 1597579) (lf 1597579)) (lf 7315267629) (lf 132506252353737) (lf 3440955)) (node (lf 6420178585566483398790) (lf 7852171315) (lf 53332555816989) (lf 3506553)) (node (lf 32437673631771) (lf 103916399665309) (lf 7315742763) (lf 95668115193886)) (node (lf 15101075609) (lf 14564270279) (lf 1711436585663037500) (lf 1876022))) (node (node (node (lf 11208351879) (lf 933989) (lf 11208351879) (lf 11208351879)) (lf 97318524510351) (lf 5704933397) (lf 3162439)) (node (lf 5570453523) (lf 1396146674501828630) (lf 121510733455517) (lf 102264245534736)) (node (lf 120407060603027) (lf 175926223011896) (lf 925775) (lf 11677319203)) (node (lf 1384611) (lf 927853687049044106) (lf 3260675) (lf 12483182650))) (node (node (lf 5033287691) (lf 62126769446953) (lf 53332287348821) (lf 3490139)) (node (lf 99516071190675) (lf 106115288604825) (lf 1585320401323098192) (lf 105563317338136)) (node (lf 10478164998020038606868) (lf 1859779) (lf 132506990739664) (lf 15033720928)) (node (lf 783718705347707014) (lf 5436465167) (lf 3522841) (lf 704579))) (node (node (lf 43432789811215) (lf 8855234388183685070992) (lf 1558296054712647754) (lf 3342697)) (node (lf 87421443301511) (lf 102816283967642) (lf 1876195) (lf 10469425180)) (node (lf 12953313437) (lf 12027628456416746422278) (lf 8389566549) (lf 123156980039726)) (node (lf 15637881001) (lf 53331750412305) (lf 3260711) (lf 123159127523406)))) (node (node (node (node (lf 1105927) (lf 14630666330) (lf 1105927) (lf 1105927)) (lf 15906218155) (lf 1728595) (lf 3375425)) (node (lf 44533509398541) (lf 12416622771) (lf 68725987057749) (lf 3375485)) (node (lf 50031738724379) (lf 139100906021021) (lf 1941613) (lf 10603749406)) (node (lf 1008911880251736208) (lf 15638077641) (lf 139104664395965) (lf 16912449590))) (node (node (node (lf 13356032135) (lf 933994) (lf 13356032135) (lf 13356032135)) (lf 792729753094504590) (lf 14564368595) (lf 3342667)) (node (lf 12013723795) (lf 35737953558581) (lf 139103322218709) (lf 119856431841296)) (node (lf 102815008776339) (lf 12953559225) (lf 647215) (lf 12482723875)) (node (lf 1482921) (lf 7315529805) (lf 3350935) (lf 113262583201856))) (node (node (lf 10403045515) (lf 97318524526737) (lf 5973401673) (lf 3375457)) (node (lf 17044108140563) (lf 1414163272303001642) (lf 193520556769360) (lf 10201251864)) (node (lf 8117414155484147122316) (lf 1646787) (lf 132506722107568) (lf 16107462768)) (node (lf 7046766631) (lf 114912858300615) (lf 3359007) (lf 15033983072))) (node (node (lf 81605370723237347941498886) (lf 32439284424723) (lf 121510733439179) (lf 3309935)) (node (lf 86871553228934) (lf 35738222026781) (lf 1908935) (lf 13087506460)) (node (lf 15100797081) (lf 13893165191) (lf 138554908639444) (lf 131953073193006)) (node (lf 32438747488267) (lf 62128917192721) (lf 3326251) (lf 131955220676686))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 827478) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 837765199746654370) (lf 123709085573321) (lf 3359031)) (node (lf 96217938911371) (lf 92487031319405306755432466) (lf 120960977617050) (lf 3539315)) (node (lf 10268893321) (lf 68723839311925) (lf 1908841) (lf 15369207836)) (node (lf 12953297049) (lf 7047028807) (lf 206715971502168) (lf 548918))) (node (node (node (lf 2617368583) (lf 131956428636256) (lf 2617368583) (lf 2617368583)) (lf 1433647) (lf 102158438020455122562727954) (lf 3547567)) (node (lf 1204243) (lf 16443187381) (lf 68725718491165) (lf 3539325)) (node (lf 50031738740763) (lf 139101174472861) (lf 110016382146554406048989228) (lf 123155906297886)) (node (lf 811043) (lf 58829979623499) (lf 139104060407996) (lf 12482953274))) (node (node (lf 756688309946753158) (lf 35737416622121) (lf 16443482325) (lf 3359063)) (node (lf 7748434236364146507923) (lf 3825655849) (lf 139103053717661) (lf 138548129792016)) (node (lf 120409073868947) (lf 581699) (lf 7584161873) (lf 13825064995)) (node (lf 1026919682631073954) (lf 15906480331) (lf 3211529) (lf 15369502784))) (node (node (lf 13624500363) (lf 132504104607919) (lf 123709622395033) (lf 3539297)) (node (lf 47830836371475) (lf 103916399583387) (lf 123709823844560) (lf 131951596797976)) (node (lf 10671579287) (lf 1876169) (lf 1666395090623021106) (lf 102266258800686)) (node (lf 7046766601) (lf 936862535504150670) (lf 3178789) (lf 16107724912)))) (node (node (node (node (lf 1597575) (lf 933974) (lf 1597575) (lf 1597575)) (lf 3020251149) (lf 123709085573265) (lf 3522871)) (node (lf 113810124955783) (lf 1482805) (lf 53332555817045) (lf 3408249)) (node (lf 1269787) (lf 106115557187757) (lf 1080992018976014504) (lf 138548935098396)) (node (lf 15101075613) (lf 7047159881) (lf 2072701) (lf 14630469686))) (node (node (node (lf 4765048839) (lf 1876074) (lf 4765048839) (lf 4765048839)) (lf 3154468903) (lf 1744981) (lf 3260741)) (node (lf 1812127763) (lf 31339772796951) (lf 139103322218715) (lf 86871082516496)) (node (lf 102815008792731) (lf 9298023808193998979228) (lf 1080994217999302828) (lf 131951999451166)) (node (lf 1859747) (lf 99740291179273090748661770) (lf 3187075) (lf 15369453626))) (node (node (lf 2885787659) (lf 35737416605713) (lf 1540279456911376406) (lf 3539287)) (node (lf 10182981059645284720658) (lf 4362543145) (lf 9298167940976408625308) (lf 95667712540696)) (node (lf 1286173) (lf 1630403) (lf 132507057856689) (lf 14630469667)) (node (lf 10846892702916925472774) (lf 1695823) (lf 3375385) (lf 138551351017536))) (node (node (lf 17043571204107) (lf 132504104607913) (lf 123159866572952) (lf 3178857)) (node (lf 47832447049751) (lf 103366643826842) (lf 860261) (lf 10469269532)) (node (lf 87421510402190) (lf 1026937276964864194) (lf 7852679221) (lf 113261375242286)) (node (lf 12416589993) (lf 1712209) (lf 3309861) (lf 16913031292)))) (node (node (node (node (lf 1335443) (lf 15369715802) (lf 1335443) (lf 1335443)) (lf 11879686315) (lf 132505178546321) (lf 3506491)) (node (lf 7600770206283894702214) (lf 7852204085) (lf 51133398294557) (lf 3539321)) (node (lf 50029859676187) (lf 139100906021045) (lf 7181459531) (lf 10603642910)) (node (lf 15101075601) (lf 15638012103) (lf 1711436585662906428) (lf 868406))) (node (node (node (lf 13355835527) (lf 1876082) (lf 13355835527) (lf 13355835527)) (lf 97318524477583) (lf 7852499029) (lf 3211591)) (node (lf 10134659219) (lf 1396146674501730326) (lf 139103053766861) (lf 105562780467216)) (node (lf 102814874558603) (lf 175926223011888) (lf 925743) (lf 11678277678)) (node (lf 1417379) (lf 981896882577490058) (lf 3285391) (lf 138550948364346))) (node (node (lf 2885902347) (lf 62126769446929) (lf 53332287348809) (lf 3539291)) (node (lf 117110136283283) (lf 105565532881064) (lf 1585320401323098192) (lf 10201096216)) (node (lf 10478164998020038606860) (lf 598083) (lf 132506990739632) (lf 868387)) (node (lf 1384489) (lf 5302214727) (lf 3244315) (lf 1597526))) (node (node (lf 43433863553039) (lf 8855301943827363070096) (lf 1558296054712647706) (lf 3244397)) (node (lf 86871620378770) (lf 1548349) (lf 1908965) (lf 102265050841116)) (node (lf 15100797085) (lf 13893181639) (lf 8389566517) (lf 11677769774)) (node (lf 1400875) (lf 62127843434513) (lf 3309863) (lf 13825253454)))) (node (node (node (node (lf 1006706695) (lf 138553095848026) (lf 1006706695) (lf 1006706695)) (lf 12685025453) (lf 63227757764691) (lf 3408193)) (node (lf 44533509398537) (lf 12685058227) (lf 53332555767837) (lf 3391869)) (node (lf 32437673615379) (lf 106115557138589) (lf 68727060930667) (lf 13087522846)) (node (lf 1008911880117485712) (lf 15638143177) (lf 139104127525053) (lf 105565599039546))) (node (node (node (lf 13745036271623) (lf 16912449642) (lf 13745036271623) (lf 13745036271623)) (lf 96768768688270) (lf 14832804051) (lf 3211601)) (node (lf 14161207443) (lf 3825655861) (lf 123709890928797) (lf 123154966773776)) (node (lf 120407194820755) (lf 12953559217) (lf 1648379043382935598) (lf 12483584058)) (node (lf 1876137) (lf 5436448781) (lf 3449251) (lf 12885606464))) (node (node (lf 11476787339) (lf 132503030849709) (lf 5973401625) (lf 3408225)) (node (lf 30238650343447) (lf 1414163272303001626) (lf 1585320401323098192) (lf 119856968712216)) (node (lf 1302559) (lf 1679555) (lf 64329148424243) (lf 933923)) (node (lf 3825606697) (lf 114912858300559) (lf 3408159) (lf 1876163))) (node (node (lf 113809185431691) (lf 63225878470707) (lf 121510733373595) (lf 3359091)) (node (lf 1253401) (lf 68723839311931) (lf 1908903) (lf 113260167282716)) (node (lf 12953313425) (lf 927851487757353094) (lf 138554908639412) (lf 11677876270)) (node (lf 58827831861259) (lf 101553901283135817486237712) (lf 3244337) (lf 13825359950))))) (node (node (node (node (node (lf 1138823) (lf 1876054) (lf 1138823) (lf 1138823)) (lf 783720904639398026) (lf 132505178595529) (lf 3408183)) (node (lf 113810124955787) (lf 102816485367955) (lf 120960977551514) (lf 3309941)) (node (lf 14563877015) (lf 68723839311917) (lf 13282160193960214593576) (lf 10469851164)) (node (lf 15100780697) (lf 5973352521) (lf 206715971502136) (lf 1597494))) (node (node (node (lf 4764852231) (lf 15033319520) (lf 4764852231) (lf 4764852231)) (lf 26941189349415) (lf 120410819158163) (lf 3178821)) (node (lf 1543675923) (lf 12685058197) (lf 105181121517887267174711324) (lf 3383707)) (node (lf 85232590957988797898440714) (lf 139100905971869) (lf 139104396091597) (lf 10604027934)) (node (lf 1368227) (lf 58829979639883) (lf 1139544861982818492) (lf 119859250413626))) (node (node (lf 900812294115631238) (lf 35737416622097) (lf 9003002018649834406036) (lf 3408215)) (node (lf 1220629) (lf 3825655833) (lf 139103053652125) (lf 85772107743256)) (node (lf 120409073868939) (lf 614467) (lf 7584161841) (lf 13825761358)) (node (lf 1368103) (lf 14832771277) (lf 3244303) (lf 12885770304))) (node (node (lf 42333143965709) (lf 132503030849681) (lf 123159866671304) (lf 3162467)) (node (lf 47832446984211) (lf 102816351084699) (lf 13060772240729089523746) (lf 10201481240)) (node (lf 10671579279) (lf 1745101) (lf 2007157) (lf 105564793733166)) (node (lf 11879653543) (lf 114363102478478) (lf 3195173) (lf 933955)))) (node (node (node (node (lf 1204363) (lf 16912449622) (lf 1204363) (lf 1204363)) (lf 4094042157) (lf 132505178595473) (lf 3359035)) (node (lf 113811198697607) (lf 3825639475) (lf 53332555817037) (lf 3424633)) (node (lf 17044376608787) (lf 106115557187741) (lf 7315742819) (lf 10603487262)) (node (lf 12953264273) (lf 7047028745) (lf 68727329235005) (lf 15033172022))) (node (node (node (lf 11208302727) (lf 16107044965) (lf 11208302727) (lf 11208302727)) (lf 3154436111) (lf 5973385299) (lf 3293509)) (node (lf 3422773267) (lf 11437233557518980268054) (lf 123709890977949) (lf 95667175669776)) (node (lf 120407194837147) (lf 1581121) (lf 1135037413527748780) (lf 10604134430)) (node (lf 368681) (lf 120410416455883) (lf 3195139) (lf 12483117114))) (node (node (lf 1812062219) (lf 62126769446957) (lf 1540278906820018198) (lf 3359067)) (node (lf 10182981059645553156114) (lf 4362543129) (lf 1843297) (lf 10200989720)) (node (lf 51129237069845) (lf 1663171) (lf 132507057660081) (lf 14631067738)) (node (lf 11745435815) (lf 5436465227) (lf 3424537) (lf 13825065027))) (node (node (lf 17043571204103) (lf 132504104607889) (lf 1794139) (lf 3211625)) (node (lf 47832446984199) (lf 103366643761306) (lf 893029) (lf 10940022812)) (node (lf 10671595673) (lf 1630279) (lf 68727329415253) (lf 11677646894)) (node (lf 11879653513) (lf 53331750412361) (lf 3326245) (lf 13825130574)))) (node (node (node (node (lf 1597587) (lf 14630600794) (lf 1597587) (lf 1597587)) (lf 12684992683) (lf 8265082710607389065360) (lf 3522875)) (node (lf 1187857) (lf 4094074901) (lf 51133398229021) (lf 3187075)) (node (lf 32437539397643) (lf 103916399599773) (lf 7181459499) (lf 102265185058846)) (node (lf 864778000343957648) (lf 13490512009) (lf 1711436585126035516) (lf 16107044918))) (node (node (node (lf 11208417415) (lf 16913309820) (lf 11208417415) (lf 11208417415)) (lf 96218744414351) (lf 6241820693) (lf 3342663)) (node (lf 10403094675) (lf 1396146124410372118) (lf 121510733389981) (lf 113259361976336)) (node (lf 120407060603019) (lf 175926222979120) (lf 876623) (lf 442403)) (node (lf 1482915) (lf 5436448843) (lf 3293443) (lf 12885450816))) (node (node (lf 5033385995) (lf 91882494582086001678942224) (lf 6510288983) (lf 3244381)) (node (lf 117110136316053) (lf 101716906541208) (lf 193520556802136) (lf 13087473688)) (node (lf 14832345243) (lf 630857) (lf 1085497268139327664) (lf 1335402)) (node (lf 3288670247) (lf 5302214671) (lf 3391773) (lf 14631329882))) (node (node (lf 25840603750407) (lf 1466419) (lf 1558296054712582170) (lf 3342701)) (node (lf 83573018345606) (lf 35738222026805) (lf 1941733) (lf 105563585773596)) (node (lf 10671562897) (lf 113812943986823) (lf 112434676543674628493180980) (lf 15369355310)) (node (lf 32438747504683) (lf 53331750395921) (lf 3244331) (lf 15369617486)))) (node (node (node (node (lf 2617319431) (lf 15033213024) (lf 2617319431) (lf 2617319431)) (lf 15906250925) (lf 63228026200147) (lf 3440961)) (node (lf 11879456911) (lf 12148170901) (lf 68725987057741) (lf 3416479)) (node (lf 50029859659795) (lf 139101174472885) (lf 68726792478797) (lf 113260301500446)) (node (lf 319523) (lf 8560262142083443769480) (lf 139104597410012) (lf 12482797626))) (node (node (node (lf 22541666230281) (lf 16107061360) (lf 22541666230281) (lf 22541666230281)) (lf 96768768655502) (lf 16443416787) (lf 3162451)) (node (lf 12013756563) (lf 35737953558569) (lf 139103322218701) (lf 9664544784)) (node (lf 102815008776331) (lf 12953526449) (lf 1974385) (lf 12885426211)) (node (lf 1482925) (lf 7315628109) (lf 3514795) (lf 119859653066816))) (node (node (lf 13624270987) (lf 106114751783081) (lf 6510288969) (lf 3440993)) (node (lf 47830836387863) (lf 1414163272302936090) (lf 15101305049) (lf 123155503644696)) (node (lf 157232243359766) (lf 1745091) (lf 1666395641519816786) (lf 1335410)) (node (lf 3288670217) (lf 114912858267791) (lf 3440927) (lf 868419))) (node (node (lf 96216999387271) (lf 63225610002451) (lf 120410684874907) (lf 3391859)) (node (lf 48932092846103) (lf 33539064438813) (lf 15637995687) (lf 10469687324)) (node (lf 15100797073) (lf 1646665) (lf 134705476960436) (lf 138550143057966)) (node (lf 90068884478223274941366282) (lf 123709085573325) (lf 3162419) (lf 138552290541646))))) (node (node (node (node (node (lf 1204359) (lf 868438) (lf 1204359) (lf 1204359)) (lf 837764100167843978) (lf 114912858284177) (lf 3424567)) (node (lf 113811198697611) (lf 102266662445218) (lf 120410617757850) (lf 3252619)) (node (lf 14564139161) (lf 68723839311901) (lf 16175145161) (lf 131951865233436)) (node (lf 12953297041) (lf 7047094345) (lf 206715971371064) (lf 13825065014))) (node (node (node (lf 2617434119) (lf 138553498501216) (lf 2617434119) (lf 2617434119)) (lf 3288719399) (lf 116562394103954) (lf 3195205)) (node (lf 1812111379) (lf 16443220149) (lf 123709890978005) (lf 83572547584016)) (node (lf 87421711769747) (lf 139100905906333) (lf 139104396091565) (lf 15369224222)) (node (lf 1400995) (lf 50033081278475) (lf 1139544861982818492) (lf 123157785346106))) (node (node (lf 1138699) (lf 62126769446959) (lf 1540279456911474758) (lf 3424599)) (node (lf 15944596496403) (lf 35737953542169) (lf 8265136760400524181660) (lf 86871619387416)) (node (lf 6862900449933387776138) (lf 680003) (lf 7583965233) (lf 704547)) (node (lf 30239724216359) (lf 15906513101) (lf 3178773) (lf 131954281152576))) (node (node (lf 918828891648401546) (lf 132504104607917) (lf 123159866671256) (lf 3228003)) (node (lf 30238650327047) (lf 846779546229620890) (lf 125359560868002) (lf 138548666662936)) (node (lf 10671546511) (lf 1876173) (lf 8389566579) (lf 11677491246)) (node (lf 12416524455) (lf 114363102445710) (lf 3227941) (lf 1597554)))) (node (node (node (node (lf 1335435) (lf 123159932829786) (lf 1335435) (lf 1335435)) (lf 3288702989) (lf 132506252353741) (lf 3391803)) (node (lf 113811198828687) (lf 3557187605) (lf 68725987057755) (lf 3449251)) (node (lf 17044376608779) (lf 139101174472891) (lf 7315742795) (lf 10940039198)) (node (lf 15100747921) (lf 14027399367) (lf 1711436585663037532) (lf 827446))) (node (node (node (lf 10134610055) (lf 16108003440) (lf 10134610055) (lf 10134610055)) (lf 97318524510375) (lf 6241820755) (lf 3342661)) (node (lf 5570256915) (lf 1396146674501828646) (lf 139103053766869) (lf 9664118800)) (node (lf 102814874558611) (lf 1441187618913452080) (lf 925803) (lf 138549069316126)) (node (lf 10773348927599370633250) (lf 120410416439435) (lf 3227907) (lf 131953878499386))) (node (node (lf 2885804043) (lf 35737416572945) (lf 1777753) (lf 3391835)) (node (lf 86321931657363) (lf 106115288703129) (lf 53332555800657) (lf 102264782405656)) (node (lf 51131384569877) (lf 1728707) (lf 132506789224625) (lf 15033172003)) (node (lf 11745419399) (lf 5436465223) (lf 3490073) (lf 13826023502))) (node (node (lf 25840603766799) (lf 7084346957107568115856) (lf 51133398212635) (lf 3309929)) (node (lf 87421443301523) (lf 846779546229620890) (lf 958565) (lf 95667980976156)) (node (lf 10671595665) (lf 47834058006599) (lf 68727329415221) (lf 119858445107246)) (node (lf 15637815465) (lf 62128917192783) (lf 3162407) (lf 119860592590926)))) (node (node (node (node (lf 873787397950750854) (lf 131956025983066) (lf 873787397950750854) (lf 873787397950750854)) (lf 11611234445) (lf 8855446076609772716176) (lf 3350935)) (node (lf 44533509398543) (lf 7852236853) (lf 68725718605853) (lf 3219847)) (node (lf 50029725442059) (lf 139100906021037) (lf 7181262891) (lf 105563719991326)) (node (lf 1008893188419813520) (lf 14564335817) (lf 139104664527037) (lf 933942))) (node (node (node (lf 13355901063) (lf 16107044970) (lf 13355901063) (lf 13355901063)) (lf 96768768688294) (lf 7852433429) (lf 3162443)) (node (lf 10403111059) (lf 1515577) (lf 139103053766813) (lf 9664380944)) (node (lf 120409073885339) (lf 1441187618913452080) (lf 876591) (lf 1335350)) (node (lf 1417385) (lf 6241787981) (lf 3326211) (lf 13087801408))) (node (node (lf 5033517067) (lf 106114751783085) (lf 53332287348761) (lf 3318163)) (node (lf 1237015) (lf 1531963) (lf 193520556802128) (lf 113259898847256)) (node (lf 14832607389) (lf 11953940565911115726914) (lf 132506990543024) (lf 16107044899)) (node (lf 3825541159) (lf 5302181903) (lf 3490077) (lf 15033172035))) (node (node (lf 43433863667727) (lf 32439284441139) (lf 1558295504352788506) (lf 3285391)) (node (lf 86871620378758) (lf 35738222026797) (lf 2007269) (lf 10469531676)) (node (lf 12953313433) (lf 13490512007) (lf 139104664330421) (lf 11677810734)) (node (lf 58827831877675) (lf 53331750363153) (lf 3309867) (lf 13825294414)))) (node (node (node (node (lf 4764803079) (lf 15369764960) (lf 4764803079) (lf 4764803079)) (lf 15906349229) (lf 63228026216531) (lf 3506497)) (node (lf 14026940559) (lf 16443154611) (lf 53332555702301) (lf 3441021)) (node (lf 32437673615371) (lf 106115557073053) (lf 68726792478765) (lf 10603905054)) (node (lf 352291) (lf 1663051) (lf 139104597409980) (lf 13087752250))) (node (node (node (lf 40133852274697) (lf 138554572243056) (lf 40133852274697) (lf 40133852274697)) (lf 96218677297294) (lf 14832836821) (lf 3277139)) (node (lf 14161240211) (lf 35737953558553) (lf 123709890863261) (lf 131951059927056)) (node (lf 120407194820747) (lf 106115490054320) (lf 7584194665) (lf 12886237248)) (node (lf 1876141) (lf 14027432139) (lf 3547567) (lf 123158187999296))) (node (node (lf 11476885643) (lf 132503030849705) (lf 6510288921) (lf 3490145)) (node (lf 47832447000599) (lf 1414162721943142426) (lf 15101305041) (lf 15369175064)) (node (lf 157232243359758) (lf 1679561) (lf 1666395641519816754) (lf 16912769148)) (node (lf 7046832169) (lf 113813078204559) (lf 3490079) (lf 1597546))) (node (node (lf 96217938927759) (lf 92484965266054652776169490) (lf 120960977617098) (lf 3424627)) (node (lf 10330573028832560988180) (lf 68723570860077) (lf 1630375) (lf 119857237147676)) (node (lf 15101075615) (lf 5436416071) (lf 1135041811574325428) (lf 12482723894)) (node (lf 102816082665643) (lf 132505178595533) (lf 3277107) (lf 14630469718))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x92612482530ec9 0x92435682470d65 0x210e1cb836a8493 0x21161f4838f07c9) (w 0x1864423c6a50bb1 0x1862425c15d1093 0x117c371484d8d4a 0x572428c823109f)) (q (w 0x2dc17548538246 0x18862df862090ab 0x177c19a85bd0c3d 0x2166347868c90af) (w 0x21762c2885b8c3a 0x48c3d3485f866a 0x218e347865c90c3 0x161c26c868d8d1a))) (q (q (w 0x219e423865890cb 0x1962434c6a50d11 0x219c26c486b8d4a 0x1836352860c90db) (w 0x6bc31686570bd5 0x21b40ae486f86ae 0x21a6434860290e3 0x21ce1f383bf1085)) (q (w 0x1006200840706d5 0x1704203c65909b1 0x178243ac64307d6 0x124438345e18b7e) (w 0x3ac4294877902e 0x21ee17c870690f3 0x136243ec36d07cd 0x48c0af487f87f2)))) (q (q (q (w 0x21ce43983e89103 0x17f2441c40b07cd 0xa042f185fd8d2a 0xb041574281835e) (w 0x221e17d832e910b 0x167a444c0db02c1 0x1862445c2150432 0x17740b0488d8c1a)) (q (w 0x1efc25587ca911f 0x62c36248918f7a 0xccc42481609127 0x225e16781c2912b) (w 0x22662e486770c55 0x226e34d869d0cb5 0x5a44ec31905d5 0x1e1a44fc7d30e92))) (q (q (w 0x5a450c761011e 0x1d7c3f5877d0106 0x22962e086989147 0x187c32fc6610cbd) (w 0x181a454c4d7114f 0x22ae15985bb8b76 0x135a2ecc8a50bb1 0x1a7430d48a590ce)) (q (w 0x22be19988ad8d36 0x22c60988135002d 0x1964326c6a50c99 0x22d62de86129167) (w 0x176c307c69d0c1d 0x22d645a8650916f 0x1e7c39d88b10f49 0x1f543a680169163))))) (q (q (q (q (w 0x4dc09781330e9b 0x193434c47d59162 0x22e645483329163 0x1fae3af87eb002d) (w 0x1cfe3db873f002d 0x1d463a887d9002d 0x1cee3cf873b002d 0x32e1ab88990195)) (q (w 0x2266254840306d5 0x22ee25e84b906d5 0x121244bc2d1112d 0xcca45ec4b3075a) (w 0xff41b548bf914e 0x4400a81469183 0xd341a7847e828f 0x231635286029187))) (q (q (w 0x1862463c85b0b0d 0x232e15988c9918a 0xacc466c5bd0c11 0x13dc2ce48cf8bbe) (w 0x1a3c32348d189ea 0x112c46ac5dd11a7 0x2366352864291af 0x16ec2ee48db8d12)) (q (w 0x237e05b80f891bb 0x1cde3c28737002d 0x23863dd82c10f11 0x1e22471c4b306d5) (w 0x1962472c78d08aa 0x23a622588e791b2 0x1a7434d48eb89ae 0x16f62de85de91db)))) (q (q (q (w 0x1efa2efc84d0c85 0x225a321c78d0582 0xc2c18788350ebe 0x23be047823a909b) (w 0x17a414185b30bfd 0x20143a481c28b67 0x23c631283568e93 0x23ce0d381a905d1)) (q (w 0x23d627a84f70b3d 0x70a44bc8f3112e 0x225c3afc8350ebe 0x1c72479c2cf05a2) (w 0x141247bc72b0a62 0x16e42f648f98a66 0x2ec24145b9835e 0x23ee18782ea8bdb))) (q (q (w 0x23f63b882010ea1 0x50409e81390e99 0x2406041816a91ff 0x23c0b54903827a) (w 0x241e131833e920b 0x193a484c60f0c09 0x2436322890b8d3a 0x22ea487c41f08e5)) (q (w 0x102420887cf0fea 0x181c347888e9223 0xf8402e80908c0f 0x235c0b0488f87ce) (w 0x2456388876d1227 0x1ca248bc3af08fd 0x246e39589198a5e 0x247638e85350e51)))))) (q (q (q (q (q (w 0x247e17d82f90e15 0x248638482f90f61 0x248e37783070ef9 0x249638283071075) (w 0x8da493c5390f71 0x102412d85570432 0x24ae42b81609253 0x1cce3998769002d)) (q (w 0x1d163e78745002d 0x24b63808113101d 0x21c497c2010475 0xe5c1cd85589263) (w 0x20dc29b8778872f 0x14cc29787769267 0x11543b649339266 0x24de29b8820926b))) (q (q (w 0x125c40749398ee2 0xe7249dc701104e 0x105a49ec4050a0e 0xf9a49fc36106ca) (w 0x6f416a494186f2 0x91419a4943836e 0x251e1ec8550928b 0x184433fc68f0cfd)) (q (w 0x252e2a988229293 0x14b2352c6a50cf5 0x7c42ac8553078e 0x6f4169494d8376) (w 0x22b419842d3836e 0x22b64568592929f 0xf9a4a8c68d09b5 0x13d4296495387d6)))) (q (q (q (w 0xa6415082ea92ab 0x2566476868a92af 0xb6a4adc6190661 0x1a542d4495d911a) (w 0x6bc00185e312bf 0x258e281858492c3 0x161a4b2c5690b0d 0x1a7433e496788be)) (q (w 0x202c2b3880c8cfb 0x170433d855e92d3 0x5dc16286dc8cf7 0x5dc36c496b8c86) (w 0x25be30c833292db 0x1cba4b8c2c10f89 0x16a400149738ace 0x3407a45a98b56))) (q (q (w 0x117c26d45ab800a 0x25d616282b289b7 0x25de2e086030561 0xf9a4bcc5ab02d5) (w 0x17b40b5497b806e 0x159c2b045ed8276 0xb6448482b492fb 0xacc434858892ff)) (q (w 0x180c2e0895a9303 0x84c10345c18566 0x260e11f823d12b7 0x260c0d281a7047d) (w 0x223644682dc9307 0x26163b082c10ec9 0xdaa4c3c1410905 0x16fc30a4989880a))))) (q (q (q (q (w 0x185616289668b7f 0x10524a8c45f12a2 0x259e2a985570732 0x16224c5c2c10669) (w 0x7cc11f498d8d1a 0xbcc2d0498f838a 0xb0438b49918aca 0x238e25788e29327)) (q (w 0x11042be499588fe 0xcc446482b0932f 0x266e04081969333 0x16824cec29f0b41) (w 0x2686244899f8aca 0xb624d1c1430905 0x1672484c9751212 0x8ea4d2c5a3054e))) (q (q (w 0x8ea4d3c219043a 0x8ea4d4c2150436 0x17c11f49ab83ca 0xb6a4d7c983135b) (w 0xb144b649b184f6 0x10f4213496d91c2 0x26d620283e69367 0x1ada4dbc54d0a55)) (q (w 0x14642a849b982ea 0x26f612085589377 0x121a4dfc4430b45 0x18f24e0c34d069e) (w 0x18da31ec6250d2a 0x64436346378d2a 0x27162b387fc9387 0x138a44cc4a71131)))) (q (q (q (w 0x23c39949c78812 0x140c2c449c98116 0x273628185009397 0x1afa4e7c30f0b41) (w 0x88c1238779048a 0x22c01a816a848f 0x274e23e816a93a3 0x1bd24eac4a906d5)) (q (w 0x23c1f249d78602 0x276e1e0848293b3 0x155a4eec1bd04e5 0x129c4ea49df8812) (w 0x278622d858693ab 0x15942c249e38ace 0x230620188c093cb 0xf824f3c08f07d1))) (q (q (w 0x1b2400b49e98812 0x257c31246c98daa 0xec312c3570006 0x40406480c7007e) (w 0x9e44b0403b81fe 0x6c400b40c784ee 0x6c6208836a8193 0x1bf213bc4410b39)) (q (w 0x135213cc7ff0232 0x12ac2d04411917e 0x1d8403786ae8dab 0x16ce2d981ae92bf) (w 0x13524f5c8d50891 0x27be0ae89ed90ce 0x5724edc9db090d 0x1a742ed49f181ba))))))) (q (q (q (q (q (q (w 0xe841d3862493e7 0x27d645b82dc874f 0x120c23f80610761 0x181e30382b093ef) (w 0xcc24fcc3070661 0xf2429648c7918e 0x27ee0a082ea8a5b 0x13624fec26b0aa5)) (q (w 0x280622589ff91ce 0x214c327c9f30c9d 0xdaa4f9c12308ea 0x1562231c46308c2) (w 0x28161208a038a06 0xb3419a8a078b12 0x6c620781b09413 0x15642a8821d0a59))) (q (q (w 0xa7c15382e8881f 0x2836436815e9417 0x572507c07107e2 0x123c23a4a118222) (w 0x26ae4d5823e9427 0x223e1f38031111d 0x2856030805907c9 0x11cc459c8b309a9)) (q (w 0x16dc30b8638942f 0xcc250cc0030756 0x192250dc765130a 0x237415848cd919a) (w 0x135250fc15d143b 0x582323c64710c6 0x2886224886391aa 0x3ac46bc8d702b9)))) (q (q (q (w 0x289622f84d49447 0x1a6c34e865b09a9 0x18be31783568d37 0x5aa301c86b0c05) (w 0xfac26b486b810a 0x28a644d858e944f 0x3d2324c6610c91 0x18844fc4a2b82f2)) (q (w 0x188c3054a2d8cc6 0xf9401983e08c17 0x28b651684d4945f 0x28c626b886702bd) (w 0x572519c2ed0ec5 0xf1c2714a3581d6 0x195c3424a378792 0x28e61ab85750c5a))) (q (q (w 0x197451dc8d30891 0x28fe298876a947b 0x11c2314c62906ad 0xfac20348b39166) (w 0xb140c886ca880f 0x11d2520c761130a 0x18b41ab4a438246 0x291634685828c5b)) (q (w 0x18f6211863d06ad 0x1942523c3330ec9 0x51424346518cc2 0x292e07582b09493) (w 0x1d82526c85b0661 0xbcc19f4a4f81d6 0x294e18682ea94a3 0x1de252ac5030b05))))) (q (q (q (q (w 0xfac26c4a3f947e 0x296616688c694af 0x74252dc07102bd 0x13dc2bc41d1834a) (w 0x15f627b857c8af3 0x139a2bfc4f70afd 0xd2c1bd41ab8356 0xa260d4828886f7)) (q (w 0x81a101c1a70405 0x69c1024207834e 0x109e1a78426840b 0x15ea214c34f0851) (w 0x6a414344e789ee 0xece1a683b2850f 0xec2295c4f50a55 0x13cc28543b1869a))) (q (q (w 0x14a627a85288a17 0x26ca2bdc0851391 0x13dc4cb49b3869e 0x256e0d3895a932f) (w 0x14120cfc19f03f9 0x13bc2ba41fd89d6 0xeae1a283aa8a0b 0x9fa141c1a10505)) (q (w 0x13b4291427f8342 0x108e1a3842289db 0xdc20e5c19d0395 0x68c27243718686) (w 0x139627588f88347 0x26da291c3731279 0x2134479457589ea 0xa060d08280909b)))) (q (q (q (w 0xe9a479c3451431 0x16d400143a7868a 0x16de2db80028b6b 0xa2d6c5ad0005) (w 0x16c400145af8b5e 0x16c62f181ae8007 0x6ba2f1c5e5035d 0x17a40d745e58bce)) (q (w 0x6be2f581ae8bcf 0xd5a2f4c62706ad 0x19e429d43578c56 0x175634e85d48a77) (w 0x173a2e6c68f0b99 0x19842eb45cf8cc2 0x174631185d08baf 0x18c22f5c6950cc9))) (q (q (w 0x1a542f746238d2a 0x16b634b85ac8bdf 0x17a22f1c6970bc5 0x1a1c33345e98d2e) (w 0x16be34385ae8c4f 0x18a22f2c6870bc9 0x19dc2f846298d0e 0xe33b80028be3)) (q (w 0xd5a2f3c6770bcd 0x195c2da43578cee 0x18ae32b862c8b6b 0x16da2fcc6170bf1) (w 0x69400b45b78c2e 0x6d60da8016834b 0x5a0d3c1a7002d 0x6cc00b41a98352)))))) (q (q (q (q (q (w 0x185e38780168367 0x5a316c75d002d 0x1bb400b46318eb2 0x5e3aa80168caf) (w 0x70a004c0090385 0x4c0e1400f801e 0x70e3a081c28027 0x68e27483490345)) (q (w 0x70a0d5c4f10355 0xf1c2ba41c38fb6 0x185e38d86168aeb 0x18c2316c7e70c59) (w 0x1be432b46318fc6 0x5e3ef80168caf 0xf82330c30f112d 0x183c16d466586da))) (q (q (w 0x3c00481a88ccf 0x19e617c83308cef 0xcd2343c2cd13f1 0x17c102468f859a) (w 0xbac02f81488d2b 0xbac10a82048d2f 0x3405f869d85e2 0x18062da86008ddb)) (q (w 0x1be62c388db0891 0x1c3e3b08a4101d6 0x28d2333c6670bb5 0x57c38847418226) (w 0xf8402e83b28eab 0x14d43bb475987ce 0x156410e89548ebb 0x193c23b47db8aa2)))) (q (q (q (w 0x168410f852a912f 0x24f609582ea91f3 0x28224dbc3050b71 0x16c10249c988b6) (w 0x16542ec815e9433 0xcd442d85888bb3 0x1544120850314bb 0x243994a5f8aae)) (q (w 0x27c2530c00f0026 0x62c36586ef0226 0x116c51d4a638322 0xc3c2d14a3b8bba) (w 0x294615b8a5094cb 0x11ca533c3ad07c9 0x24342244a699162 0x29ae22d80dd08e6))) (q (q (w 0x116c3874a6d883e 0x5fc0c887110d96 0x248c45689f88e1f 0x290420f870f0eca) (w 0x12ec37784890eda 0x1df42b384a70ede 0x1dd41b5877b0972 0x37c37c44a78ed2)) (q (w 0x193e32784728df3 0x1c44365811314d5 0x164a387c17f0322 0x29a6180811914d2) (w 0xcd2535c8490661 0xb3406e84490bbe 0x1d94365871108b6 0x62c0c281730492))))) (q (q (q (q (w 0x10f42d045df8312 0x29c613d8a1e94df 0x125c18388af0b25 0x1a1c36548af8ace) (w 0x924351818f0c42 0x125c18388af0b26 0x28ea343c5670eca 0x107c5318a3b81ba)) (q (w 0x644365817f0e22 0x1122539c76d14c7 0x1b2c22d8a7581be 0x23643a0871102f2) (w 0x290419a8619108e 0x28fc20582490ec2 0x1d9420f85df0dde 0x1db43bd877914e6))) (q (q (w 0x69251fc4a709c6 0xb1437c4a778062 0x1d8253cc7610df3 0x236453dc44901be) (w 0x168417983310c32 0x1a1c3b2877d059a 0x107c2ef86ef14e6 0x1184220876d0d96)) (q (w 0xdac3bc8a3f089e 0x1dec25387690eea 0x116c06e8a208bbf 0x29ce2b38a78947f) (w 0x113407480e3074d 0x242c469847707a6 0x44c0af85db0bba 0x1ab438886ef00e2)))) (q (q (q (w 0x1b2c0c78179030a 0x1cc43b9845b08b2 0x11dc1e98446874f 0x176c2ee890b11a6) (w 0x1bbc038811302be 0x5e40c286ad0e22 0x1122356c3a7031e 0x26442c34a7981ba)) (q (w 0x236431086890662 0x1df453d89918c96 0x1ab436582cd14e6 0x107c5318765074e) (w 0x10ac3b689c70ed6 0x1dd41b5877b094e 0x1c40b043a78ed2 0x178c33681fc8d5b))) (q (q (w 0x27e424b88ac94f7 0x1c4404283b2915b 0xdb406e89e907ce 0x1df44c884470892) (w 0xb343ae876b14e6 0x1b2c20f8a630eca 0x113c23084e10eda 0xdac23685df074e)) (q (w 0x1dec25387690eea 0x1386034887c874f 0x177e0af806907d1 0x11f450a8a2f0e65) (w 0xac42ad858690fb 0x29063b08a411323 0x1daa531c76913ed 0x24cc25389c70eba)))))))) (q (q (q (q (q (q (q (w 0x2164520844894e7 0x27c42ee85bb11a6 0x29060bf871101ba 0x211c42c86191411) (w 0x25043994a7d8bba 0x27c4388813b0af6 0x1024520876514fa 0x42c030893314c6)) (q (w 0x1db423f84830d96 0x29cc227843908c2 0x1dd41b583a70ede 0xe9e3bd84a70ed2) (w 0x1cca253c49714d1 0x231a399c13f0276 0x23e42ce4a4185f6 0x44c24b847291f3))) (q (q (w 0x92434786ca94c7 0x29a60c581850eca 0x29a2539c2a70af9 0x140c2a84a698312) (w 0x167453985a294fb 0x187c32f84d894e7 0x29863ba8a6094ff 0xdaa0f0c1e103f9)) (q (w 0x9da261c4c3098a 0x13165398277887e 0x26ea28dc51b0b1d 0x26ee2c1858f0a06) (w 0x1542540c1a30abd 0x154a1c9c393071e 0xcd2541c5570732 0x9b42ac4a858482)))) (q (q (q (w 0x16241498504950f 0x37438845058b06 0x2a260c181710d96 0x7862c181e10b0d) (w 0x782544ca891309 0x1292336c5e90cda 0x1d82252c6290caa 0x18a622485610556)) (q (w 0x135232ac69b0b25 0x146a34dc331114e 0x17cc0e5451b8ace 0x2a3618782ec9517) (w 0x1352547c2f90821 0xc3c50d4a918942 0xa6c1444a1b85e6 0x2a5617882ed1527))) (q (q (w 0xcd254bc8a502b9 0x4cc1764a998c32 0x121405f84269537 0x2a7e06e844a953b) (w 0x1f6a550c0c10dd9 0x26ea551c35f0a0e 0x29ca4ddc8ed10b2 0xec42424aa58a4a)) (q (w 0x109c00680bf154f 0x12c41b54aa993ee 0x27fc2244aab896a 0x10fc1e28842955b) (w 0x2a7654e847e9087 0xcca557c2fb0661 0xc4c2d04ab185f6 0xbb405e82889567))))) (q (q (q (q (w 0x3745004ab585d2 0x15fe153857e956f 0x2ae61b08365074d 0x2aee192832714c1) (w 0x164a55ec3eb0aad 0x2aec3774abf929e 0x2aee24484910b42 0x572560c21f0b41)) (q (w 0xf0c23f4ac381b6 0xf141b54ac58792 0x2b260a082ec958f 0xcfa565c5270b3d) (w 0xe7c3324acd8616 0x2364326844708e2 0x1a42bd87548ccb 0x2b461d68a9c959f))) (q (q (w 0x23cc31a835506e1 0xa402a80ab0b6e 0x1124223847108e6 0x42c399875480ab) (w 0x1a42238419090e 0xf841f28a2f06da 0x18d60ea886e86ab 0x18de47886370755)) (q (w 0x2b423aac45714e9 0xa41b84a2f86ca 0x163a53ac449088e 0x2b4e2b385830a7e) (w 0x197202ac41f00a9 0x13544ddc65b1376 0x2b5e02d83e495ab 0x1974476885915a5)))) (q (q (q (w 0xcd2569c4d10cb6 0x28a256cc5890a8a 0x159c56984d50a82 0x21f605f887c8a83) (w 0x164a44dc89b0b25 0x1a3426a4a298ace 0xc8418e8a608d1b 0x2b4e1b084c694c3)) (q (w 0x93612682510b71 0xac2128c1770e21 0xb143aa8adb8ab6 0x2364331860b01be) (w 0x3ac0b04add8cb2 0xaac1c188ea95bf 0x10ac2af866d0ec2 0x161c1b5850d0a3a))) (q (q (w 0xffc202858f0b06 0x1a94476885907d6 0x196432d865d1376 0x1d9c3b987750ed2) (w 0x159c29e875d0ed6 0x24cc3bb877d09aa 0x28ca28ec77b0eda 0x3ac0ae81110216)) (q (w 0x60c0bb86ef0e22 0x149c135820514c2 0xd542a88559075e 0x42c51a825086ab) (w 0xd5420288e30906 0x1dbc4ddc7750ed2 0x1b2c3148419083e 0x161c30a8503130a)))))) (q (q (q (q (q (w 0x17843ae876b0b06 0x216435288d90cc6 0x18a632c87610cba 0xaac47883830b11) (w 0xe8c1d485630b52 0x11c401480e50a26 0xa620f84470892 0x14244718a610b41)) (q (w 0x3963ba87690a0e 0x106422480eb04a1 0x1d844c280e51376 0xcd41aa876481cb) (w 0x1d743b585590482 0xaae28a856284a3 0x9ec4dd82d90832 0xcc43b2830f0ec6))) (q (q (w 0x101447185a105e6 0x3942c4850304a2 0x1d743b587750ed2 0xa43b787770ec2) (w 0x15942b48add0d96 0x1a9442c87610c52 0x17842df88d90c9a 0x198c32c865d0c42)) (q (w 0x1ddc39887670ee6 0x1dec28e84d51266 0xa63b889350eda 0x1542072c4b70b41) (w 0xffc4c442518786 0xd7c1b2846486ab 0x94612887da8747 0x27f228ec39f07d1)))) (q (q (q (w 0x1a342c447318a12 0x23643268054930b 0x9fa02ac4d50cb2 0x18ac342427f8bfe) (w 0x262622a84d88d0b 0xfac0348a670fb5 0x254a48aca01122a 0x136403489bb86da)) (q (w 0x236432f81610896 0x1a4c34486910bc2 0x140c1c189149467 0x1dcc519866d0b06) (w 0x56c3ae876b0ece 0xde41f449158a7a 0x160c1c3866c9467 0x19b632c868909b2))) (q (q (w 0x2452530c4250905 0x127424c8567149e 0x1dc4014848f0ede 0x1dec499877d0eda) (w 0x1d8a48ac771126a 0x1b2c37682cd1482 0x5c40b6857b0eca 0x158406b827502d6)) (q (w 0x19b446c86a50892 0x14f43b387730ace 0x120c20c876d1266 0x1dac3b78489025a) (w 0x1dec48a87110eba 0x126424e84a10dde 0x1dc43be8029091e 0x1362376c771126a))))) (q (q (q (q (w 0x188c53a4915948a 0xc8c5234a4191e2 0xd945524a4585e6 0x293e28489bc948f) (w 0x15942d08abb148a 0x192c46c86210cda 0x291c3ac836d088e 0x1bbc24487670ee6)) (q (w 0x122c499853d0922 0x1dbc20f8029091a 0x1dc4376876d0ef6 0x1622522c75d0ed6) (w 0x111c52083831512 0x197446c88590892 0x1dcc1f584d90cb2 0x12343ae8a450ece))) (q (q (w 0xa424886ef0916 0x1dec3b6841f0ee2 0x29163b889350ede 0x2b3c0af813b0e21) (w 0x1d8a533c0690216 0x16841798a1b05b6 0xedc33685650ab6 0x186432c84d90a5e)) (q (w 0x1dcc2ed88470c1e 0x106c3bb87710ece 0x120c085877b0eda 0x291401484890832) (w 0x267c3144a898dda 0x16fc16d893305e6 0x9ec1f584d90cc6 0x5041bc876307ce)))) (q (q (q (w 0x28d453387110e66 0x1db43b887611512 0x1064241810b0ef6 0x1d743b580290912) (w 0x2902399c6ed148a 0x1bbc1be849f0936 0x15ec212816d06d6 0x120c07586cb0e22)) (q (w 0x236453384490eaa 0x1dcc3ba8769108e 0x267e3b584890ece 0x1564520c1e503a1) (w 0x10941b585070a02 0x2b7c388857b0116 0x1dd43b48a670906 0xf841d683e700d2))) (q (q (w 0xaac16c457b8ec2 0xbcc50d876304f6 0x19ac0f042ab8ec2 0xdc42d086230aca) (w 0x111c15580ed06fe 0x183c33e88d30892 0x13642bd85db0bba 0x267c30c86590d12)) (q (w 0xeb43b089330a7a 0x12243b883e707c2 0x1dac3768a450052 0x1da40d5876d0eba) (w 0x15ee399877b0eee 0xaae2b282ab0b41 0x291c1b5842b0cda 0x1364499852f076e))))))) (q (q (q (q (q (q (w 0x18842df867d0cba 0x192c32288d311b2 0x15ec1b68373088e 0x1dc43b387730eea) (w 0x1dac37680290912 0x1ddc3b4876d0eba 0x18a22bdc7330ef6 0x16fc35289330556)) (q (w 0x136433186590c42 0x12243b8857b07d6 0x1ddc3b686ed0052 0x1dc449a87330ef6) (w 0xaae1b2852a8053 0x15ee19882970b09 0xeb445e887d08fd 0x19b620f84488c53))) (q (q (w 0x231a376c41f088d 0xe4423447338ace 0xa455c88c107ce 0x1d743b587690eea) (w 0x37420f8a208ee3 0x1dec227876d0ee7 0x1b2c3b7877100d2 0xeb41cb83a68ee3)) (q (w 0xcd424287790482 0x1d8c310813714d2 0x1ccc2c382fb0d26 0x138c22782cd0ace) (w 0x614365818b0eca 0x1da43ba8ab91182 0x61438887710ef6 0x2ae446084e302e6)))) (q (q (q (w 0x1dd43ae876b0052 0xf9a3b1c77d0ed2 0x1dac55c88c106e6 0xe9c3b487750eba) (w 0x107c51f47718052 0x1a4388876f0eda 0x61436587710ef6 0x1d8c25f84ad02e6)) (q (w 0x248c51447638052 0x1c3c33287650d32 0x2304227876d083e 0x1d743b580291572) (w 0x1dbc24b87690eea 0x19963b186ef0efa 0x107c38786870ef1 0x1bbc3be876f092e))) (q (q (w 0x1a1e3b180290eda 0x155c3b8c241115d 0x107c38787650d0e 0x138c2648a370eda) (w 0x23043b784970cca 0x1d743b580291572 0x1d8c37787690eea 0xe6c3ed44c98efa)) (q (w 0x1dd455c88c1074e 0x12a456846658ed2 0x2ae449986650d0f 0x13243ae876b0052) (w 0xe9c55189328ccb 0x132433284e30952 0x1dac0148ab91182 0x1dec3b487750eba))))) (q (q (q (q (w 0x12a62548a9c8993 0x1dd41d388bb148d 0x199601484c90ed2 0x19941af83910eb1) (w 0xa455c88c11266 0x1da43ba875d0ed6 0x12f41b987588ccb 0x230433284e31176)) (q (w 0x1dd43ae876b1572 0x199601484c90ed2 0xe6c0d5888f0a01 0xe5c1c883e7013a) (w 0x138c4998629074e 0x230426486650956 0x1dac3b487751572 0x1402377c0290eba))) (q (q (w 0x1bbc0bf826f03ca 0xe441cb83e7013a 0x29cc1d385270736 0x138c0d589330c52) (w 0x230426486650956 0xa43b487751572 0x181a014c75d0ed6 0xf242a8409d81b6)) (q (w 0x304213426f86d6 0x132625589c6874f 0x1952314c21d0b3d 0x2ec0d246558942) (w 0x14d43c34665806a 0x1c3e1d786ef8f26 0x28b23aec5390ec1 0x18fc21147638942)))) (q (q (q (w 0x1d9617c83328c7f 0x8ea3b4c3070f31 0x197c43f476b83e6 0x1dde29787928eeb) (w 0x1e223bcc5330ec1 0x14d43c9477b88ae 0x21f629b87608efb 0x223e22f82cd0d35)) (q (w 0x16da491c5370f25 0x164a49ac11b023e 0xa4e18183310526 0x267e17d888d1561) (w 0x12ee25f84bb06d5 0xcc250dc491151d 0xbc2163c2f5058e 0x29161768a2d8536))) (q (q (w 0x1dfc26c82f9117d 0x1cdc09881430de2 0x90411f81cf11ca 0xfac3c683af0476) (w 0x107c3ea48bf87ce 0x1bc43bf856105da 0xc1c558856704ea 0x9dc22087990552)) (q (w 0x35617980d50212 0x1e44009800f0e6d 0x1dfc54786f08fab 0x120c17684891556) (w 0x106420f878b117e 0x11406a80d70892 0xffc20286cd06d6 0xadc16682f307d2)))))) (q (q (q (q (q (w 0x14d419a83330f0e 0x1e4c31088d90d4a 0x153426c86630cb2 0x9043c8878507d6) (w 0x98c3c082650f12 0x79412d87d50f1a 0x1bc206ac23b047e 0x1da625f84bd0ed2)) (q (w 0x140245fc5670ab9 0x1d8443981ab0466 0x1e143c983970a6e 0xe441cd83610f22) (w 0x1e521cbc77d0f0e 0xe5e1cb839b8eee 0x1dde01882331481 0x14bc28087950ab2))) (q (q (w 0xf9c3c287930356 0x1df63c985350f0e 0x16840cc831d0fa9 0x159c3cc82770a4e) (w 0x57c2ee88590b06 0x1d64241810b0262 0xe8c21f84410872 0x1c4c034844f08ca)) (q (w 0xf8402e87371142 0x1e543be85090a06 0x23404083970a5e 0x1e1c29b876107ce) (w 0x21ce3cb87930a6a 0x155c37887710f01 0x6140c887990f16 0x11a452383ad0786)))) (q (q (q (w 0xe5c3c8878506d6 0x14d43c3852f0f2a 0x8da3b8c4dd0f2e 0x4c4103819504c6) (w 0x10e43ac84830286 0x13743b8836508c2 0x20445084fb1252 0x14dc3b0808d0e6e)) (q (w 0x1e1c1f383e100ba 0x14bc3ca877d0a6a 0x2b52230c8730f26 0x285a3b8c567091e) (w 0x243ea477d8922 0x24a627d823690e7 0x8f2520c3190b45 0x23cc23b4a6780fa))) (q (q (w 0x27ac4294a69883e 0x2a263bf89eb883e 0x1f54192831d0331 0x6ac28081cd039e) (w 0x9dc2d085490a4e 0x110429b87611086 0x1e441cb83ff06d6 0x1024206815b0f0a)) (q (w 0x1e5423085350f0e 0x8f23eac7930a5e 0x96c11d4a8f8a9e 0x163c286855c953b) (w 0x1e243cb8567083e 0x23b43ea8799091e 0x136432c865b0d4a 0x10243c683eb089e))))) (q (q (q (q (w 0x1e1c230852f0f2a 0x3d22c7c7930a6a 0x34030816b020a 0x22844f383b3000a) (w 0x1d84236858f0e26 0x14bc3ca83ff0a6e 0x11843c985350f0e 0x4ec077816a8b1f)) (q (w 0x2a3e27d8a8e8fab 0x8bc10389a70aa5 0x73c39b80d50286 0x6ac1ed8a8f0a02) (w 0x113c23f84830f2e 0x1e2c20485370ec2 0xffc1b584390b1e 0x1e541cb85350f0e))) (q (q (w 0x118442187930a5e 0xfa206ac7850f22 0x3541d78461810e 0x1d843c3858f0f16) (w 0x3563c985370a6a 0xffc1b58439122d 0x21c1f28843072e 0x163e1cd87850f22)) (q (w 0x8f248bc4ff047d 0x269e13b854d09fe 0x2a9646c86ed0f2d 0x1e6424784d10cb2) (w 0x3541b6844f134e 0x27fc37644d187d6 0x13443c449a78f2e 0x10243c6878b010e)))) (q (q (q (w 0x1e441cb83ff06d6 0x21c1f2839b0f0a 0x245c06a44d18b1e 0x134604384d100c6) (w 0x13442c7c9230ec1 0x1e2454f86cc89a3 0x113c3c8878508c6 0x13524ffc0d506da)) (q (w 0x12a41b54a9f891e 0x27fc46a89f08953 0x120c085813b0e26 0x118c21f84390d9a) (w 0xe5c3c8878506d6 0x3541bc87370f12 0xeb42544ab989a2 0x1e443c28ab906ca))) (q (q (w 0x14442c844a9872e 0x2aee27c87da9573 0x2b3e27e854b0471 0x156413182650331) (w 0x9dc2938207159e 0x120c09d81311576 0x14bc3ca85370ec2 0x13443c983790e6e)) (q (w 0x3541ec83df0952 0xe5c1d6836b0872 0x226a13bc7850f22 0x268c13b489b8ace) (w 0x1e141d6836b0872 0xde439b83970f22 0x11fa13bc4d101aa 0x1cdc13b8485017e))))))))) (q (q (q (q (q (q (q (q (w 0x2fe26880d506f2 0x12a405f843f08c9 0x1da44b740bf872e 0x44c0af8781108e) (w 0x1bc4034824104c6 0x119425f83e50aae 0xf241e089d90e26 0x1e1421f884306d6)) (q (w 0x14dc3b083970f22 0x1e2c3c9852f0f2a 0x13e42a84277817e 0xc1c24b85d888cb) (w 0x14941f2879900d2 0x44c23285190786 0x61438987810de2 0xe8c23481790322))) (q (q (w 0x14bc3ca839706ca 0x2fc3c580d50f26 0x188434489c88747 0x118c32588d90d9a) (w 0x1e543c8878513fe 0x276438987890a5e 0x1d8405f84d10766 0x1562232c7930a6e)) (q (w 0xccc120846989f2 0x3543c9852f0f2a 0x12a455286188953 0x3543c4836d089e) (w 0x11a2254c0bf0f16 0x11a43ca44bf84c6 0x11a606a87930a5e 0x11a412d85a112a9)))) (q (q (q (w 0xe5c1b5844104ee 0x14bc3ca87850f22 0x11a63c985370ec2 0x169c3cc87710f2d) (w 0x12a43c682f308d2 0x2fc3c5844f08ca 0xe5c1b5844104ee 0x12fc3c087850f22)) (q (w 0x14dc3b0852f0f2a 0x9de1d180d50f26 0xfac20489a70f19 0x14bc3ca836d089e) (w 0x1e2c06a87930f12 0x244a05fc277017e 0x99411e40d581ba 0xe5e17d873284ef))) (q (q (w 0x120a05fc0bf0ddd 0xf9a1d1c43f0872 0xefc1d94439811e 0x11dc486844688cb) (w 0x4f409c873688d3 0x119c1b0846a8953 0x11ae342850488cf 0x8f225fc79110e5)) (q (w 0xdc07a44d18102 0x169e0e682368a0b 0x17661858309097d 0x1a1617680bd05d1) (w 0xdaa3b4c21b0aad 0x21ce45e877186e6 0x120a486c43d0af9 0xc1c374491391c6))))) (q (q (q (q (w 0x269e13d855e92df 0xa224e4c40507c1 0x223419949ff853e 0x232e4658334954b) (w 0x2b1a55dc0b90351 0x2b1e24384850876 0x11941f34acf871e 0x1702568c9e708cb)) (q (w 0x16122e0c2f9057e 0x80454a4ad590b2 0x69c0d2823e95bb 0xd2c1a689e695c3) (w 0x2b96131819a95c7 0x1ada465c2bf1195 0x12dc37e4ae787f2 0xfa456783e495d3))) (q (q (w 0x2bae13d8560959f 0x2b32576c27b055d 0x16642bf4aef84ce 0x16662b385848aff) (w 0x2ec0b54af190b2 0x10ec2424af38276 0x66a524ca49084e 0x164257ac0950296)) (q (w 0x10ec213495992b2 0xdd61ba89b495ef 0xd842578a6f1225 0xfac5014a6f9382) (w 0x2be604589409407 0x1aaa57dc3731175 0x1ad2039c07300ee 0x1ce039871d00de)))) (q (q (q (w 0x1bea355c0eb0891 0x2bf63d0871d0222 0x1ebc39581110e0d 0x208c29887f095ff) (w 0x2c0e07586069603 0x20cc00780090c59 0x97412b8008960b 0x3c004873a960f)) (q (w 0x69411b473b8f56 0x70c0078009034e 0x8dc02c8a769613 0x107c50b4a778476) (w 0x1cee009873a9617 0x2c22586c68514ed 0x2c341764b098026 0x185a587c1ff161b))) (q (q (w 0x4c3938009001e 0x110c2be4b118e4e 0x2c562d1859f1627 0x1cfa4acc9590b09) (w 0x8040048b178026 0x2c5a58cc7c303fe 0x2c5e3e18009001e 0x154c2ac83c712a9)) (q (w 0x3bc09c816a878f 0x129e2b384a69637 0x1cfa346c68d0b0d 0x121a58ec139027a) (w 0xa841744b1f8182 0x7ac0f382369643 0x2c9618b8ab49647 0x8644dfc9bf0af9)))))) (q (q (q (q (q (w 0x2b042ce4b279116 0x7fc4d482ec9583 0x2c8614c8b209653 0x1fe2273c9bf09cd) (w 0x1c2a4dfc3f107f2 0x1562595c48f0922 0x12443794b2d8362 0x276c1d84b2f8f4e)) (q (w 0x2240b54b31890e 0x255c14482ea9667 0x1bfc250881a966b 0x27143fd481b9656) (w 0x191e323866c938b 0x14aa335c5ef0cd5 0x206c49d4b2b8792 0x167c59585a09277))) (q (q (w 0x2cde0e7823c9657 0x2ce601780350479 0x2cee12f825b1621 0xf1445d88e3098d) (w 0x10521e2c4430986 0x16c103441586ca 0x6dc5918b3d847a 0xcfa0f5c1eb03ce)) (q (w 0x6c45514b23861e 0x168a1acc36106b2 0x1c421e2c59f078a 0x101438e825b0a72) (w 0x1c72388c5271506 0x115448a4aa38a72 0x12bc2ce85650e3e 0x1c6c393835507d6)))) (q (q (q (w 0x154c28184090e46 0x11d428b8728967f 0x19642df864d05ba 0x124408c84d70cc6) (w 0x10243918b3f0e42 0x86c17983eb123a 0xc5c38a83270dd2 0x1c9c2938711078a)) (q (w 0x1a544ab47118e36 0x6c60d884e2967f 0x1c825a0c1370905 0x116c37c4b43891e) (w 0x155a5a2c6c70df3 0x116c36747118e22 0x2d2622d86cc968f 0x1b725a5c3990a15))) (q (q (w 0x1b625a6c45508b6 0x2d3e5a6880108be 0x2d4636b84570fd9 0x2d4e41084570dc1) (w 0x2d5637284571049 0x2d5e12b8321067d 0x2c425acc05b046d 0x8f25adc31f0636)) (q (w 0x7a411e4b5996b2 0xecc4224b5d83de 0x20c4974b5f86be 0x2d8614282ea925f) (w 0x2d8e0d28ae30e89 0xbac17682011575 0x18e62fc863896cb 0x22e25b3c57706d5))))) (q (q (q (q (w 0x3c439b48b985f2 0xd440d54b6981de 0xd4610e85748357 0x15fa2bac34f0cc9) (w 0x13d4296457f8886 0x199600986768a5b 0x2ada33bc8c313ed 0xd1431b49f788ae)) (q (w 0x18de4e08ac6868b 0x29ba439c34b10e5 0x230c5544a6f86d2 0x3cc00380f69553) (w 0x3de0e1866481e7 0x2b42332c00d15b9 0x8642954ab7811e 0x5ec0c680f2958f))) (q (q (w 0x16bc2e2807895a3 0x18423d83b280f3 0x1cee3d5873a8b8b 0x2c2a56ec307157d) (w 0xcfa585c4910232 0xfc43614b6b9286 0x86410346c38ffa 0x2db25b7c06316db)) (q (w 0x154a5b6c23716b2 0x1bd25b8c4f309ea 0xe7c2344b7382e6 0x29da234c3e506da) (w 0x159c32a4b7580be 0xdd25bcc30116ef 0xfcc3f84b7b8116 0x2344bd43f38d76)))) (q (q (q (w 0x2dfe0098ae096fb 0x9740e18b07001e 0xebc5674b0784ae 0x203c33688009703) (w 0xdb45004b83904a 0x2e1e0bf8824970b 0x164a388c5270e21 0x65a458ca631162)) (q (w 0xf9a5c4c40d0812 0x2c225c5c23d09fa 0xbaa5c6c30b0612 0x139c56546958d2a) (w 0x159c41a44e78a4e 0x159c58248359066 0x2400780130fd6 0x4c0d247eb906a))) (q (q (w 0x20d612b8acc834b 0x2b2e41f85671079 0x522566c5670f2d 0x2e3e34282ed00c2) (w 0xbaa5c8cb490f11 0x28ca58fc143163e 0x4342db4b93811a 0x99411d410f821e)) (q (w 0x2e5e05b82f0972b 0x19b25ccc4dd08cd 0xaac2be4b9b88b6 0x2192155cb2b162a) (w 0xa8c155457d87f2 0x27361b689cc973b 0x2c525cfc47b171d 0x2e6a10ec2ab043a))))))) (q (q (q (q (q (q (w 0x226c26a4ba191b2 0x2e8e12e85a69137 0x26025d2c14314ed 0x2606162845b01be) (w 0xbaa5d3c27b0561 0x23c5c54ba98626 0x3c00986c89757 0x2eb636f80090dbe)) (q (w 0x4c0078009002d 0x240d34baf9056 0x243a24bb18026 0x2ece3fa8013001e) (w 0x1f7a5dac3c50aad 0x44437f4bb78a6e 0x19fe33f85dc9773 0xba25dcc1231771))) (q (q (w 0xc3c2cf4bbb861e 0x7140f98236977b 0x19b447384d2977f 0x1e22269c0df08ae) (w 0x1b625e0c6d9013a 0x1d425e1c0eb01b6 0x2f1600780130012 0x1401882070475)) (q (w 0x46409186e8978f 0x2f2e08986f29793 0x2f0c36680dd0f11 0x2f1640f8bc4979b) (w 0x1562582c0131609 0x3ac1594bcf881a 0x2f4e0888ac297a3 0x67a5eac2bf0661)))) (q (q (q (w 0x2f5e16c82db00a6 0x2baa2bcc4410af1 0x9243e34aeb883e 0x14dc3fb4247848e) (w 0x125c45842498a72 0x1fc5ca48b1860e 0x1e245e68a7080ff 0x201c297880897b3)) (q (w 0xa25eec52717b7 0x1bc38f4bdf9356 0x2f8e24c862a97c3 0x26da290c5210b29) (w 0x87c58649b78606 0x127424c862e97cb 0x2f8e24e8be297cf 0x1ada5f4c8e10661))) (q (q (w 0x4bc5b04beb8302 0x2f5c0d681ca97db 0x2e9c13d8aed004e 0x72a0d6c60d118a) (w 0xaec2dc4bd7804e 0x14bc40345b98586 0x2fc6097889e97df 0x269e4058969134d)) (q (w 0x72a4a7c94f0b21 0x2fd62d88bf38bde 0x2344c14bf7804e 0x21c44f4bf9839e) (w 0x2ff629a87ec97f7 0x1ee03d83af07c9 0x1d225ffc11f0b51 0x2bb2600c25f04b6))))) (q (q (q (q (w 0x17dc0d64c038c16 0x6b602985b50be6 0x2412602c03907d1 0x2e9c16d80d70216) (w 0x301e13d88c50c1a 0xb6405580270359 0x18345d38aed05b6 0x9ec1988619118a)) (q (w 0x1f440d6c8e10157 0x1eec17d87890e8e 0x72c33581fc9813 0x7541c580270cd7) (w 0x16142c38ba715da 0x186c3458605110e 0x88c604880a910f 0xb6428a89a69813))) (q (q (w 0xb04443860f0cfa 0x14bc405896904f6 0x162c11187891812 0x221e3d187bb05f6) (w 0x2f32055c5350155 0x1bf24d3c8530306 0x6445e64c098316 0x1daa606c8531817)) (q (w 0x1dae0af82dd00d2 0x3022607c0690479 0x2f8c0d74c118222 0x17842df876a9827) (w 0xed428788f28ed7 0x38407383d500a2 0x220450984d70b2a 0x194432f869910a6)))) (q (q (q (w 0xb6c309860d0b7a 0xd12287c48f0246 0xf341da841d070a 0x135426b80570a2e) (w 0x196416f8a1308e6 0x176c423860f1216 0x143c18086fd134e 0x9ec3a38803091e)) (q (w 0x30321a2c1230f12 0x9ec16d86130b7a 0xd1440081230f12 0xc04604441d8f46) (w 0x1e8c1a28801083a 0x10761318bda868b 0x16ec16c8bbf12e9 0x143e2ed85dd0c1e))) (q (q (w 0x8f40f981c51211 0x143c44480690476 0x143e3c486d9179a 0x15bc1dc80a50195) (w 0x5440ae83850ada 0x135c26a85930b2a 0x198c35185d70b7a 0x128416d876b0c26)) (q (w 0x3ec0c186fd0222 0x9ec28788030fa2 0x302c0ae40cb8f12 0x304416d86130b7a) (w 0x9ec20e80cb1002 0x32e40587a30f12 0x25a45a782c510c9 0x1adc1fc81830db2)))))) (q (q (q (q (q (w 0x200413182611012 0x18c4a1820681f7 0x1a43f6823b159e 0x2f645e080710216) (w 0x60c0c382b70d6e 0x9ec3e98805067e 0xee63d187891016 0x1bf41dc818b01f5)) (q (w 0x1ffc06582f30602 0x202c2c587a3068a 0xd9434340cb8f12 0x32e065871e81f7) (w 0x8f40f981c512fd 0x32c44343458476 0x20045a7857c8197 0x5dc36c82c502fe))) (q (q (w 0x20242c5878912d2 0x98435b82630196 0x25a44a843b9910e 0x143e04787ed07e2) (w 0x16ec26a80fd15d9 0xb6430986110cbe 0x8f41a281f3038a 0x1284180850f0476)) (q (w 0x200435b86fd0db2 0x5fc0bd817102ee 0x1e8c405827b0b16 0xee406588870f12) (w 0x3f607385a88197 0x29401083850c49 0x164c1dd8049086e 0x57c0ae84d509ae)))) (q (q (q (w 0x197c34c815302a2 0x184c30685d70b7a 0xc0408884a105b6 0xa6c14c8906814b) (w 0xc94193874882a3 0xfe44548334868b 0x168c54184c2870b 0x7345b643b98a4e)) (q (w 0x143e54188e28777 0x6b228bc8c109c5 0x1eec3a387d10a5e 0x157a0d6c80b0f12) (w 0x16842b288070a2a 0x6b4404825f068a 0x186430686a505b2 0x9ec3dd82230666))) (q (q (w 0x6b612087891016 0xd1617985a11019 0x22145d381d917ed 0x1d1c40188e10b0a) (w 0xbdc3c4880b04f6 0x15b62b287bb05ea 0x18744628859068a 0x238419a43458c32)) (q (w 0x1eec1208223068a 0x2bb20d6c80d035a 0x7cc11b81c511c2 0x9ec462860d05b2) (w 0x2fa21a2c7891016 0x1e8c1a2856f8c32 0x15b42d043458f76 0x186430e88c510b2))))) (q (q (q (q (w 0x1e8c065880d0446 0x10142ac456d85e6 0x14d41b587ed0a0e 0x14943a488070aee) (w 0x15f63e988050776 0x19a434481a30cf5 0xcd42a2824d0b0a 0x1eec3a3880311c2)) (q (w 0x2f742be88090a5e 0x202c13d80cb101a 0x168c2b287a30f12 0x32c406856d0b42) (w 0x1eec1a282f505e6 0x7545fa43458f46 0x9ec4428ba7004e 0xd12013c2f505ee))) (q (q (w 0x6b606587a3035a 0x15ba1a2c5270e91 0x202c13d82db0c1a 0x1bf417c81110f12) (w 0x1c7c0d687a30f76 0x15b614d899c8a8b 0x1e243d1827b1015 0x4443338bd28adf)) (q (w 0x10b41da86248afb 0x38407380510b27 0x290c23984d509ae 0x194432f88531102) (w 0x48c16d86130b7a 0x13043ff837d1002 0x200c3e884b70986 0x1c7c3e98747100a)))) (q (q (q (w 0x4444ae46518912 0x39c02485a88ccf 0x444508815f01c2 0x16f40a9820f0b62) (w 0xae416d86130bae 0x1f441998331057a 0x1eec3c487471006 0x1bf433381110912)) (q (w 0x12638f87890ca2 0x384073804f0b25 0x290c23984d509ae 0x197c0ae815f05be) (w 0x187c423860d0c9a 0x290a107c1230c32 0x13c02882df116a 0x57c07080e70b52))) (q (q (w 0x2faa028c12302ba 0x1f4402885b1049e 0xfea028c7471006 0x18ec0cf824f074a) (w 0x17a42fb81af049a 0x10b41da862b0c5e 0x11cc26a84d700ae 0x242c32c82df1486)) (q (w 0x1442ed88470c1e 0x48c10788e1066a 0x13043ff837d1002 0xbd437e84b70986) (w 0x1f4402482f705f2 0x1f4c3a388051006 0x1c7c3dd82230f12 0x10b431a40498912)))))))) (q (q (q (q (q (q (q (w 0x11cc15684d505ee 0x2f541638335076a 0x2a5c48585bb0cb2 0x176c2ee8847041e) (w 0x2004091885313e6 0x130c26087ff06fa 0x201440187d1096e 0xafc24487d30e8e)) (q (w 0x1bf417c857c80a3 0x12436c8bcd00a2 0x1e243d1856f0a8a 0x1c7c3dd80cb101a) (w 0x186460387ec8093 0x1d1c3e883310156 0x1e24470880b0446 0x1bf417c80490f76))) (q (q (w 0x1eec3d181ad00a3 0x135c1fc89b880af 0xcc436c861f0cbe 0x2ae3dd88e1111e) (w 0x187c32f8b4f09a9 0x20042448241066a 0x202a073c16d0982 0x6b626a86631806)) (q (w 0x2a0c5b681c5169e 0x20143e984c30912 0xafc07384c11002 0x15c3c4816d0db2) (w 0x32c40687bb0092 0x9c19a40e78f46 0x198c40586210c16 0x200c0558b4f09aa)))) (q (q (q (w 0xafc40082230e8e 0x20243c487bb0db2 0x1e8c260816d01ce 0x122402480cb101a) (w 0x1eec3d1805100ae 0x186430689b0804f 0x1461e1852a8093 0x15e16281910db1)) (q (w 0x9a055cbd91015 0xa8c2d040e7883a 0x83c0f58748841f 0xc8c0c1833f1286) (w 0x93601380cb101a 0x83e18e820f067d 0xeec3318a270aad 0x1e8c08884910ed6))) (q (q (w 0xae61dd859c855b 0xefc1ed809f12cd 0x27f42ab847f16ba 0x1ffc15c8597121a) (w 0x1d241798801055a 0x2b9c26b42bd8642 0x73433187ed09a2 0x2f6a1dac76b0a62)) (q (w 0x93437e820f057a 0x32c406802701ce 0x2f6c0f58344849b 0x32c406820f0b46) (w 0x39c1268027067e 0x32c15c880c849b 0x165c55e88648573 0x25b45a782b90aca))))) (q (q (q (q (w 0xc843a4880102ee 0x32c4068027041e 0x1442ce42b98f12 0x9e42428483121a) (w 0x16fc4d840518216 0x21fc40582bd8cc6 0x5ec0bb86b7169e 0xbcc3c480511002)) (q (w 0xae440483210646 0x93438f820f0f46 0x9c065880d01ce 0x5dc0f582d480a3) (w 0x1c7c1078051067e 0x9c065880d049a 0x15c055405181ce 0x1bf408881910f12))) (q (q (w 0x1c7c02880270316 0x9c028817f0f46 0xab447187fe80a3 0x83e3e988051506) (w 0x202440081110769 0x166c3a486fd041e 0xbcc18e83210646 0x39c065880d0f46)) (q (w 0x9c40080510912 0x2f4c57487fe841f 0x135433185e110a6 0x1e2436c8bcd169e) (w 0x2ed2126c8010912 0x1f4c40285271506 0xb3c168874917b6 0x1e8c107833f049a)))) (q (q (q (w 0x39c01380cb101a 0x7140d6420f80a2 0x2f6c3d1855316da 0x197442c85890a06) (w 0x5dc4b68b4f09aa 0x1e24400820f0e3e 0x14424480e7004e 0x644055871e81cf)) (q (w 0x12ac13c805702fe 0x1e8c02880e70982 0x9c065880d0f12 0x14642c8962804f) (w 0xaba02bc26d179d 0x2ffa055c2c3038e 0x38407e40cb8236 0x7240e380c681c3))) (q (q (w 0x68a063c1f503f2 0x201a073c5b10bd6 0x9c07ec76d0a6e 0x6b65e6871e804f) (w 0x15620e3c44f09c5 0xa842cf41f58812 0x104c2ac41f98546 0xb04198420f8a0e)) (q (w 0x20e429a87fa849b 0x1ee429a87c484f3 0xab616086f08543 0x161a15cc6010505) (w 0xd1634483310b1a 0x15821dac1ff078d 0x80454d43fb883e 0x10762c684d48827)))))) (q (q (q (q (q (w 0x135223fc8dd17a1 0x14bc383454588aa 0x85419545618e0a 0x4922b7c2eb05e2) (w 0x1d8a092c5af0ba6 0x14bc411457d8582 0x8f22cbc8210b27 0x21240af45af811a)) (q (w 0xd0c1a3844c8ba7 0x17de11e80288bd7 0x2b60d080ad0571 0x205a15cc08d166d) (w 0x29dc01446018a5e 0x18ee11b80288c6b 0x1ca2328c24f0669 0x14dc01446678a6e))) (q (q (w 0x3ac50e8a348cf7 0x186407589768d0f 0x1dae29a87de8e8f 0xc1c37d476d8f9e) (w 0x221e59480289007 0x2802454c3d109b1 0xdbe1b7845307da 0x8fa1f6c52f0f8d)) (q (w 0x14bc41048b5811a 0x24260348ade91bb 0x1fe2486c9070051 0x1afa4a8c5350a5e) (w 0xfbe4df86b507de 0x27ba4aec41f14c5 0x123c32349638226 0x7fc12c823a92cf)))) (q (q (q (w 0x1fdc298883684b3 0xb0416686cc92db 0xb0416286d092ef 0x1b5c29a86e092ff) (w 0x26162478984933b 0x269e5e680df0d8d 0x2ec24dcc535002d 0x27b24dfc1c3001e)) (q (w 0x1524f6c7410922 0x18cc1b849ef8a6e 0x27f61b686ec93e7 0x1a124b1c49112c5) (w 0x284e144800d040a 0x2c1234ac69505d1 0x14cc3fc4a279066 0xb043574a438a72))) (q (q (w 0x2a5e521802894c7 0xccc198824514c5 0x2a6e5a1872e848b 0x205a55ec0590291) (w 0x18ba573c7070226 0xb7a24dc49f0936 0x297a574c2b50456 0x1a6a582c4d907d6)) (q (w 0x1bea34dc4550582 0x2c1259bc7ef0232 0x211c2034b0588aa 0x13bc2758582880f) (w 0x1ffc075878a9687 0xcd44648bd09763 0x177411388aa976b 0x22ae0998bf0844f))))) (q (q (q (q (w 0x52600280070291 0x3da5dfc4a10e11 0x48c3bf4bc1853e 0x2f4e2848558979f) (w 0x1d42542c6191509 0x16223a8c133025e 0x1d225eac2c108aa 0xb043c34bd98622)) (q (w 0x2f7616084be97b7 0x3c00480130cad 0x24009863097d3 0x1f844374beb801e) (w 0xf1a437c757105a 0x20525f8c553043e 0x18925fac83b091e 0xea423b4bf78836))) (q (q (w 0xc8427343a98242 0x300e0c1870497ff 0x2caa603c11102bd 0x1c52604c1bd063a) (w 0x1eba605c7a100ee 0x16ec5744c0d8a62 0x2ba62ed85dd0c1e 0x4c00780090e99)) (q (w 0x2fae4178bea8e9b 0x1a9a3a6c8130e99 0x135c5a883f108be 0x26fc5dd481389aa) (w 0x305622f86e69823 0x1b0a60bc06f02c1 0x1b0e26c84d5091e 0x1b0c409848f1829)))) (q (q (q (w 0x2ffe0de8bfe8d87 0x2d041758a6f074d 0x24ca1d3c137096e 0x2efc4204c158446) (w 0x306627e8558977f 0x3c0e180090349 0x302c09187ee834b 0x302e0b0815d00ee)) (q (w 0x1e92314c6291655 0x14241e34b2f965e 0x30760db826b1837 0x2fa260fc5370dc1) (w 0xf9c1f74be98e06 0x2d4c4034c2187d6 0x17161e085c496a7 0x2fb2123c223048d))) (q (q (w 0xd8c1ac4bed8622 0x215605c885486b3 0x31a273c1bd09cd 0xc641d340c78342) (w 0xe9e5cf82ec8343 0x11aa1dcc1bf0771 0xc9c1dc446b9686 0x10561b084148773)) (q (w 0x109c21d8365154d 0x2b2c4f04aa79662 0x26fa5cfc6e31012 0x3dc6084c238432) (w 0x1df608c877c9823 0x2d9a53ec35514f9 0x238c5b3c5a1148e 0x84c1024c258382))))))) (q (q (q (q (q (q (w 0x146e476851a984f 0x1e8a614c45b0d4d 0xc245134b47968e 0x17ac3e84c2b8616) (w 0x201c22d86e0985b 0x30c612e8028985f 0x1e8e3d184550f4d 0x203213fc00304fd)) (q (w 0x1af2619c82708aa 0x8c41f24c3580de 0xc7c12b833e986f 0x30e608882da863f) (w 0x14d43f84c3b8602 0x2cf411b4c3d9042 0x1d2422a8bc4967b 0x202422a8822987f))) (q (q (w 0x310e0e289829883 0x31165e48bb90e41 0x8ea623c36d13ed 0x4fc2424c4980c6) (w 0x12443234c4b875e 0x313e5718ae0989b 0x195e09c812b0cad 0x1974310885915b1)) (q (w 0x150c52e4ad98cc6 0x150e56c84d90a8e 0x1afa2a3c4b70905 0x18c56b4a5d8302) (w 0x2b6622a880a95af 0x1942628c16d0dc1 0x225c44046518596 0x143e2cd850e98a7)))) (q (q (q (w 0x24141d84c5596e2 0xe540844c579202 0xd541f043918722 0x1f2c25086f498b3) (w 0x317622a889a98b7 0x2fda62fc5470f95 0x103403d44218842 0x2fde0bc86d680f7)) (q (w 0xe72446c88d0ec9 0x4fc43544dd89ba 0x313e0478c4e98c3 0x2922631c20105e1) (w 0xf82524c00d028a 0x1b52632c34b069a 0x13140de821f132e 0x4ec53044c58956))) (q (q (w 0x13cc27a8550932f 0x25264a489b094c3 0x26fa0d6c9a70359 0x159c55f49a784ce) (w 0x7b40214abf860e 0x1e820f6c559073a 0x13fc4c1439d981a 0x4e409e8630981b)) (q (w 0x20bc3f1836a98cf 0x31ae29a87ac98d3 0x25fc3c04c6d8f42 0x31be16286e092ff) (w 0x20aa638cb6d0aad 0x14d43f74c738a6a 0x229452d4c75902a 0x14d441d4c7787e2))))) (q (q (q (q (w 0x25444b64c798ffa 0x25b617d87c692a3 0x31ee40b85310fdd 0x572300c6011029) (w 0xd7c56948cf919e 0x2b4e16485b086bf 0x29ae17c8a6b1421 0x154a63ec537106d)) (q (w 0x21ec3e34b6d96da 0x31fe4bb833490f7 0x32063d6852f0f5d 0x1ff24b7c96f0e5d) (w 0x6dc60d48039006 0x299e0e78a669837 0x4cc09781a714ed 0x320e0c182d494ef))) (q (q (w 0x2c320d3c201034d 0x3216198824105e6 0x1772643c0db1195 0x321419a4ad595aa) (w 0x189e3138672990b 0x2eea339c2411195 0x198234bc30f0d2e 0xc3c4838263161e)) (q (w 0x269e13589a69913 0x322e3dc892b0e39 0xf361ea83cd1461 0x19640af83d109ad) (w 0x11d4329864d0bc2 0x71411c43cd879a 0x584159824100d2 0x18842f0860b066a)))) (q (q (q (w 0xf560c587088473 0x1cb2329c23b0051 0x6b43894a3195be 0x98c01441ad979a) (w 0x323646a844c979b 0x1fb43c38b030e39 0x51e0a389c0991f 0x27060ae88531795)) (q (w 0x1d9235bcbe10d6d 0x18b22e9c1110ba6 0x2f2e1f28941075e 0x18925f0c2531079) (w 0x1892057c42f015e 0x1da221ac435014e 0x29fc4a246258a4e 0x3fc053815c8ed3))) (q (q (w 0x3bc31640a781b2 0xb3c5134a7f81e2 0xb043cb42d185a2 0x2dd60068b749923) (w 0x26da649c5371071 0x19b43de41d583aa 0x119623283e8992b 0x325e0a180bb1661)) (q (w 0x2e6c2b388db13c1 0x1efc24b8b729737 0x26ac0074b73891e 0x1a1a594c2011652) (w 0x326e13d8c998222 0x112a64ec27b0d0d 0x107c23b4c9f919a 0x25264a48aea88ef)))))) (q (q (q (q (q (w 0x109a650c25f0051 0x245bf442795e6 0x30dc102400f801e 0x2dfe1098ad70766) (w 0x2bee6328afb0eb1 0x1d0261bcb211569 0x2a4a651c113112e 0x6e41394a938172)) (q (w 0x8140318a48994b 0x1b4406f87809493 0x25fe4bb897e994f 0x291a654c4ab1551) (w 0x23540ae4cab897a 0x121420c810b0892 0x80a46ac3c3158a 0x48c62942039492))) (q (q (w 0xdac47189969493 0x6d42128444932f 0x19e438042a5854a 0x2c3a222c7bf0f4e) (w 0x2f6c3dc4ac584b6 0x29e622d8a7898a7 0x272a656c1850dad 0x18e40cf4caf858a)) (q (w 0x10342ab43ab8756 0x113c4e388008c73 0x2b7446384890942 0xfac26b880095bb) (w 0x2d82658c55903ea 0x2f62455c89f1156 0x28644bc4b61862a 0x95c5864979840a)))) (q (q (q (w 0xdea50cc1ff0616 0xc2c3a4437b8066 0xeb43b84bd98612 0x1dc620083e507ce) (w 0x30da659c0c10511 0x73c45a4b27964e 0x32de0af871e996b 0xaaa65cc4170871)) (q (w 0x7fc65dcb2b053e 0x42c09c8cb6997b 0x15641ee8500996f 0x14240e683dd847a) (w 0x2dfa65fc7491802 0x2002660c23d0a9a 0x32c60fa8cb10922 0x32c42a484fd07c5))) (q (q (w 0x1ffc1d98cc1045e 0x32dc0a186fd00d2 0xa145d486851156 0xc4c2928007001a) (w 0x201c29a87ed197e 0x80417443e38a4e 0x73c442889f04ea 0x22d45fd4549838a)) (q (w 0x152c11e47ff847e 0x227c1bc808d0a02 0xf8c2a487ff0402 0x14d43f68cbf0626) (w 0x16121f1c527100e 0x167c2b2857714fa 0x14d43f68cbf0626 0x20143e981ff100e))))) (q (q (q (q (w 0x197c1f1861d10b2 0x186442388c50c3e 0x167a2a4c2c1066a 0x1fb23ffc3131416) (w 0x1ffc29a8b25197e 0x20241f18549100e 0x2314423802717de 0xcd430f865f0c32)) (q (w 0x2c521f1c7890582 0x141c0fa454983f2 0x13fc6604a7d9176 0x2fee04789e70282) (w 0x198c2f08ac30e3e 0x20045a78cb189aa 0x273c24485c514fa 0x32fc4ab82a30216))) (q (q (w 0x152429285350fda 0xc3c19f8b0d0db2 0x1eec5ff82631912 0x20143c487d307c6) (w 0x9c5f78809100e 0x330615189ce87c7 0x20143e98cbf14fa 0x330e1878263067e)) (q (w 0x273c24485c51961 0xa8c4008b4f0216 0x1fb465f8cc312ae 0x2c342a485250a6a) (w 0x3224187833f0db2 0x201c3c487d317fe 0x9040138bef1012 0x14945fd454987c6)))) (q (q (q (w 0x1e2627f83e88db3 0x13440cc4bfb846a 0x24c45c988ab17f6 0x171436c80270626) (w 0x2c844ab82a30b42 0xb4c65f831303f2 0x7e60138bef1012 0xa142bb80d30551)) (q (w 0xd542938cbf0626 0x13ec44f85590aa6 0x24c440287d3039e 0xc4c455819881a7) (w 0x7fc047808d197e 0x34c11b823d09a2 0x2fbc404893103f2 0xc4c36a40d3804e))) (q (q (w 0x308c1b587590882 0x141c49484f9138e 0x7d453e855717a6 0x1f4c0698cab0812) (w 0x9c5f78809100a 0x34e2a483e30482 0x22ec25c85071659 0xb4e0ef8a7a83f3)) (q (w 0x8f4280838f06f5 0xdee28481cd17a6 0x34e40380d317f9 0xf8e2a98be5078d) (w 0x11065b084131155 0x110437e830715b9 0x14d43f68cb50973 0x97c13187bb11c2)))))))))) (q (q (q (w 0x9c5f788091802 0x161442d8c8489a3 0x2f6428187bb11c2 0x134458685a707c6) (w 0x2fbc40480270fa6 0x12e2268c807101a 0x1614281850106f2 0x14d430e87ed10b2)) (q (w 0x8bc3dd88e1066a 0x904600825f04c6 0x201c5f78809004e 0x238442e89f88973) (w 0x2b5465b45498f76 0x2f6448382eb056e 0x2fbc40480690a92 0x8f22a4c80d004e))) (q (q (w 0x110437e854909f6 0x227c14285031836 0x9c5f788090572 0x2adc27e823c8883) (w 0x8042204549811e 0x202460d8749078e 0x2ff401381ff17de 0x25a440384d10972)) (w 0x34e0d580d3101a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,68915929865478614002499726),(9,1026919682631073939),(11,80273610948714),(19,1523798),(20,1425454),(29,3122240455364105195389349438561857214248787978),(36,11843327642267988451354),(40,231462834962488),(42,19109802615014329022975860717952450594),(43,1085495067438227601),(57,927828394320977935),(60,1582191371073917348503010435743750),(61,1085487920612253835),(63,1085463728873529489),(78,2066283061724846432270),(82,2535548817783202240660741470543901),(83,86448526675474818955157523),(85,1396146124410445865),(86,282270278373146871828672757766),(87,16617236416925606785221221818539524102),(95,1777718),(99,247607957310063223079140941863),(100,873791246241448070),(101,117570471193471488694116358),(105,1433686),(106,3247018808625449869326),(112,117570471175457090184601610),(114,1139544860841705629),(115,32040224014487368405155874),(121,10604445847),(123,1026919683100868776),(125,123709756661965),(126,1425494),(135,123615100178952994481725446),(146,1825580289944514897476308764278790),(163,986395533261389980),(164,981871590655615111),(168,1085473625216540847),(207,10994736874783114616842),(208,139102919286941),(209,23757406307),(210,1026919682631073959),(211,7158178969948368552070),(212,873796743799586950),(213,227),(214,10604445719),(215,14905419600110310195234),(216,72846193360509896266252482),(217,873793445264703622),(218,873797843311214726),(225,107214464712872),(227,123709823778905),(229,1324083581899038726),(232,95668787273862),(234,1012672734756945604285275889698),(240,13873572903074627518536),(245,102266997956777),(246,4888635183947949998675866315522182),(250,1085495068646301872),(252,76473450448213248235290800),(254,1621357445551554600),(257,120408201593003),(258,95669055742090),(259,102266125508746),(263,132504641470609),(270,1139542659738009777),(275,10588683330128273858582),(284,1072108970797933207916078424086),(290,1441231049958326319),(291,1080969473349263407),(292,1687599),(294,175926223011895),(296,1135039612819472587),(300,842269349196734606),(311,596757225045801650684908077250),(315,1085463728604979342),(316,1687666),(319,1338782651207984607975840436797446),(320,282280554095039643588122443794),(321,11289920815357093109778),(323,12483723443),(324,12081062034),(329,14020966716625669070901),(336,13825998912),(338,40545916543835764551501911759059501190),(341,1139542659738009772),(342,85766269509660),(348,113811266068615),(350,13023919262985399754778),(355,1441187618846318617),(360,869296444452053106),(361,277330306792363168098911879202),(399,869295894897729693),(418,124531165899515065725886520),(424,15906513073),(426,8892357580805304344770),(427,14794739153262386675778),(428,138554640179401),(431,1008927827197239452),(439,436896997912944662),(440,1468216364308684806),(442,1085481323139809415),(445,8892348570305299865769),(450,34155733486830477442940945),(456,7416487435122425118868),(457,132506990485703),(459,4612203980767409692728),(461,1966134),(462,131955221282874),(465,120411087610010),(467,66800641758581733673123996),(468,12765628834200420605963),(469,262466865186225998015146319882),(472,113263389532298),(473,119860459298954),(474,76171219011303095710113963),(476,9335137975471669878941),(477,1067455378080784553),(482,76473265980763713637466300),(483,1135039612819210412),(486,3579082731498452017178),(490,123708011069468),(494,72846340938958936059797670),(497,623994626140626491302026272938),(502,131954281111616),(503,1080977169931051089),(505,8265069165717538734161),(509,13651113095329869389874),(512,8412670175645416308881),(515,157793945133144),(519,9298244508218461757648),(520,3579082729848245289008),(521,846779546028187787),(522,1008923428546789520),(526,12987070842172886155325),(528,19109680895795185690677187267669344262),(529,12470512453668838203410),(531,986404880787955854),(532,14631461010),(538,16617236399593237087901235419493253126),(540,936862535235526815),(546,96722330575308749361905720),(560,932356186829086859),(561,8412728726838417309849),(562,981898531508961418),(563,15034163352),(564,4219253764885110406635521900691482),(565,7626493054560994031859556330045506),(571,12765664862997775466522),(575,10588822942266880737311),(589,123314123386407213708361757),(594,2515266406971510306941989988876316),(595,4612203982417817985053),(596,842260551895662646),(605,8412728729037172129949),(607,98967590600758),(609,9335079443521531822237),(610,1139534415481479341),(612,9335137992516986142927),(617,284755528881373902947058376729),(621,1585320401323032601),(622,70125999567891541779857544),(624,114363101405199),(626,1621353595046060072),(627,139104395690157),(630,13429734148749316948012),(642,109411608748178),(645,131957033337000),(647,626470506071744914045481230512),(651,68917073743777711762563266),(653,15385147570656690135132),(654,113812742193227),(656,14020088496555383291949),(657,1085486271345270920),(660,138554573168844),(661,131957301805228),(662,138554371711148),(669,1819515829223014446),(672,4612203994513452793944),(673,508960090112925752),(674,193520556802135),(675,1139531116342124698),(676,70427972705310178425430154),(688,16107405340),(694,139102986346675),(695,76169411027718040785748122),(698,116009685147786),(700,16913440985),(701,13873392752489308553269),(702,4612122915974116991005),(703,16443482301),(711,1425462),(713,131956428595296),(715,16107962464),(716,1693422187086413880),(723,96768768688297),(724,14351864145614343323654),(725,10201784459),(726,14499438098204019736582),(727,932341891634348167),(728,14315123789751604543522),(729,2312442300355490579888528234397714),(730,14942159955973048975366),(731,15089733908562725388294),(732,15089887043596923011106),(733,3449143),(734,3514655),(735,3547451),(736,19647221532257293988732950),(738,14832722075),(742,3449113),(743,3514649),(744,3547417),(745,2398342468350616248334),(746,3416349),(747,3514653),(748,869298644482064438),(751,10552469966348691431450),(752,3547423),(753,14499591230488700059682),(754,14647165183078376472610),(755,14794739135668052885538),(756,14499591248083033849922),(757,188022327369750),(758,990912325216264334),(759,3186983),(760,3285287),(763,96768164479022),(764,3350827),(766,3186995),(768,16107913306),(769,2892087),(771,2066283061724846407694),(773,3547447),(774,3383611),(775,3416379),(778,1693417238075727897),(779,711649014735487006),(784,3547457),(785,3187015),(786,1139543210836074669),(787,2990435),(788,1139544862250991793),(789,14942313105852063088706),(790,80273610948722),(791,15052993570294320398402),(792,1080944184179867760),(794,7158129427602614665262),(795,8412701700842472407194),(796,1085497266461343889),(797,96768433111086),(798,2312442310028077872559061452996626),(799,14757908718808822603794),(801,123158187999289),(803,34760196396652087829258262),(804,3514711),(806,3383643),(807,1292583676697788442),(808,175926222856209),(809,96768432914478),(810,4612208489316382900253),(811,6899798441129537486876),(815,3514721),(816,9334921798841869369497),(818,102816082509963),(819,10603585566),(821,33853797089749560520400902),(822,12618090910408166268950),(825,6530440166308080459798),(827,990912328639299788),(828,1441187618846343197),(829,1425515),(830,3416435),(831,3039519),(834,103366643761299),(835,3209985700644520189978),(838,522470889263661112),(839,175926222913561),(842,846779546229653676),(843,626463553456856899838322901138),(845,3579082729298489475127),(846,842270998531358858),(850,3383667),(853,12617969311018801094687),(854,1288072926217814033),(859,711647911733485583),(865,106394770212925612774662235),(868,684627416971264024),(874,1139544861244612796),(886,12618090910408166268998),(887,1687606),(892,522465391034163225),(903,120410147479606),(904,9335137965575863779358),(920,132506990420137),(921,4612203980767409700920),(923,80273610948662),(925,837768498281513018),(927,864771402066083904),(928,10551947485560401289245),(930,927821796849270862),(931,11843201539279130345503),(932,98967590600790),(934,981883686357368922),(936,8264983604474263158880),(938,12618009843415447429145),(940,981899081869263046),(942,11677589558),(943,1135006073687965820),(945,4612122915974116999197),(946,1441187618846277661),(948,29319698112935438443733009),(949,1597519),(950,1687747),(952,68916852346815081218187406),(953,34759975017706601956188174),(954,1932106369059192849),(955,11879637135),(956,11677868086),(957,53332287078425),(958,3579078226249758760989),(964,113813010833550),(977,123157785288762),(1002,986375739837407374),(1005,1135039612819472588),(1013,1135006073687965813),(1023,1139540460647653546),(1025,9298086840439994327101),(1033,12987435652987310841948),(1037,1135026963334570077),(1050,869297544769167533),(1057,1026942225639678146),(1058,113813011112078),(1059,3383583),(1060,2629919),(1061,176473696845846),(1062,7121285487298574753916),(1063,1080947480969617497),(1064,1080987066072694873),(1065,1288079525166702614),(1066,103366643605651),(1067,157784281120816),(1068,3449209),(1069,3088705),(1071,522474735742156848),(1072,8264979067335235330075),(1073,188568324718606),(1074,522470888995160120),(1075,2892063),(1076,3088695),(1077,932332544376094859),(1078,157786428866640),(1079,594245071879327059109264850984),(1080,3579064711049407315990),(1081,76472970792327787375550618),(1082,188580270710872),(1083,8855419025868775497821),(1084,10551947485560669921311),(1085,8855301932278463569979),(1086,11677818934),(1087,1585329197751664657),(1088,1288079525166702606),(1089,1013423728900579470),(1090,1396151622304153638),(1091,842268248410013742),(1092,1288059732078305294),(1093,139104596893867),(1094,19647258443765338347905050),(1095,436899745752383513),(1096,8154325639884241059904),(1097,1013416029231218712),(1098,2398346971950243561486),(1099,1292583126337929242),(1100,68917073748282960456048834),(1101,4612203985717024194620),(1102,1139513522008596634),(1104,716150961068228654),(1105,76168193357941247314985006),(1106,157786428899408),(1107,2892097),(1108,1585320401054588943),(1110,37783211917445566571151389),(1111,4612203982416677044253),(1112,37783211917454912755327005),(1113,3579082731499056414794),(1114,932341341542989959),(1115,2580767),(1116,29319845686888028321480733),(1117,9335079445721964413122),(1118,1139531116141191322),(1119,1666400589322141778),(1120,8412728724089973891266),(1121,14765744323),(1122,3383607),(1123,522465939649167416),(1124,2629943),(1125,2398324453952576495638),(1126,2810167),(1127,2066283055127776673814),(1128,16980418780),(1129,3449175),(1130,586850077621946245499538628630),(1131,3247018808625449877526),(1132,3383639),(1133,3088727),(1134,15033311328),(1135,86871821705350),(1137,9335079443522806939842),(1138,15033114678),(1139,2892119),(1140,1589819052812451862),(1141,29319845722928921377816598),(1142,3416445),(1143,932341891634380959),(1144,14315123807345938333762),(1145,262466865186225991416331452422),(1146,16980418748),(1147,131955221053470),(1148,1139544862251253964),(1149,1139516821147631770),(1150,67706745750898610778406958),(1151,842260551895662682),(1152,788217356300238987),(1153,842269348257251467),(1154,932341340804694166),(1155,1085473625686343855),(1156,1288108114348269599),(1157,3416411),(1158,1085473625686343726),(1159,12765664863547799822362),(1160,9335137992517120303182),(1161,76472970792326687394119834),(1162,522474737889902672),(1163,109413152407694),(1164,10604126238),(1165,16107421726),(1166,13825720350),(1167,1134992872366907451),(1168,837755300248821821),(1169,442415),(1170,1134992875118403645),(1171,113262583087151),(1172,128104917229738),(1173,2398328957551734079502),(1174,8265123215508995563547),(1175,842269899086880907),(1176,932347939015483531),(1177,1966254),(1178,123615100291544634567647238),(1179,15033172015),(1180,15033811040),(1181,1135030266030686301),(1182,846779546229530781),(1183,1080987070167130256),(1184,114363101986951),(1185,12416557208),(1186,1441187618644942865),(1187,8892393620597305336007),(1188,287236849089221411937397956634),(1189,8707908161061572706400),(1190,9298244482376448442537),(1191,4612208495362153349176),(1192,1966286),(1193,113812742193233),(1194,138554371571884),(1195,102816753819802),(1196,4612208495364770594872),(1197,102266461053066),(1198,104576695600647841765384221),(1199,783705503623798799),(1200,2028404384168011861222355525255174),(1201,3579078226246335963158),(1202,1693416687716180024),(1203,37783175050993312446734358),(1205,1008893734148317239),(1206,8855301915236033339451),(1207,9297870667657008095262),(1208,105560230273079),(1209,1134993975368638494),(1210,1396146123604959254),(1211,10201079865),(1212,6420241650805747433624),(1213,936862532081139847),(1214,1666400589322010674),(1215,12886147129),(1216,468422193693638681),(1217,837765749099577482),(1218,4612154446121056010296),(1219,990912328639144095),(1220,193520556761168),(1221,175926222970928),(1222,194070782345272),(1223,96216797241383),(1224,931024605536773599839077720086),(1225,864777993699385374),(1226,76472970792326687528386754),(1227,626466576730713201534865498259),(1228,2398346976349900914710),(1229,67707483638682556216574095),(1230,13825671192),(1231,4611978784841981575194),(1232,139100838338653),(1233,990912328639144083),(1234,139104060407989),(1235,8892357570357997478059),(1236,103915594293390),(1237,96218677321870),(1238,788221204657979531),(1239,837765749099683982),(1240,11585073225236054728730),(1241,16443400338),(1242,1085481323140268174),(1243,123617277192009961460531234),(1244,80273610948687),(1245,113808983597127),(1246,132506722107441),(1247,1026919682631098536),(1248,10552375365460568563734),(1249,1013416029633888280),(1250,138552290484302),(1251,1085491220020134095),(1252,1085481323207401670),(1253,206723823108152),(1254,124255954870343),(1255,1139544860908855483),(1256,932336942758183047),(1257,8080624275417260540046),(1258,8412728729038447247554),(1259,7084252354570109820987),(1260,936862535503962271),(1261,120410617782426),(1262,8855301946026721869968),(1263,1085497267669557424),(1264,1693417237404647449),(1265,13872514556610761654297),(1266,206724628545592),(1267,932356186829086879),(1268,1085491219147604166),(1269,34759975017706603835285526),(1270,29319808829440772280672285),(1271,19109620060948193422948365795913490466),(1272,1288077324264357913),(1273,1765453939715137542),(1274,1292566082363932698),(1275,3579060207452397232153),(1276,1441220604597829661),(1277,986391685037965471),(1278,12618469225971206258775),(1279,16443138194),(1280,3579064714900986707990),(1281,132502963167313),(1282,132505110650929),(1283,13873037025294894432305),(1284,113650834045464181847105561),(1285,134702725243050),(1286,3579064711049407315982),(1287,3579064710499651502097),(1288,1288061931101593622),(1289,6936818043813170102444),(1290,114363102093451),(1291,3579082731499056414746),(1292,873804443132747949),(1293,29319808829428677921341469),(1294,1292563883072307222),(1295,2066283061724846440470),(1296,3247018815222519611406),(1297,3247018808627060531226),(1298,193520556802073),(1299,98967590600818),(1300,1711436585595797564),(1301,1013397337467404422),(1302,851283146058317978),(1303,120960977592525),(1304,10552249241580989767694),(1305,113813010628743),(1306,1288077325875011610),(1307,130307229155533),(1308,2515308503280075497729613917339700),(1309,1292580927314321433),(1310,1589819052812550166),(1311,391858249638551566),(1312,1139540462862295197),(1313,16107814959),(1314,102816485294234),(1315,139104395952333),(1316,3357676757270472679438),(1317,11437373169657520209951),(1318,207262304403512),(1319,132505111175217),(1320,106114683740217),(1321,869297544366366874),(1322,206723823337560),(1323,193528073035864),(1324,522465939649167385),(1325,1288072926217846801),(1326,1080950232500273168),(1327,8892393607395178717240),(1328,16175112400),(1329,79169199742992),(1330,1139540462862344379),(1331,96768768483463),(1332,3858185466848698294028083724668496889889505286),(1333,2398342472748662759446),(1334,34760011924705548257411097),(1335,1139531116543705242),(1336,34758794281953104282992662),(1337,139104060408020),(1338,103375185250551454533009480),(1339,58639802126322834567553158),(1340,1540278906819698713),(1343,716156463526002802),(1344,13652184952592550150194),(1345,132506990485680),(1346,226511274123320),(1347,1085495067505336465),(1348,460548454589179168865973952534),(1349,1819479540909793286),(1350,1139516821147566234),(1351,1085495617328111758),(1352,1585335794821431325),(1353,12685041815),(1354,102815746965650),(1355,16107815086),(1356,226503757856816),(1357,9298140884736309698590),(1358,1085463729074946190),(1359,1585335794821455960),(1360,116011027513491),(1361,113260301246494),(1362,2398346977998698528794),(1363,986401578427760778),(1364,990912328773517516),(1365,8412710713539151020189),(1366,3579064714901121007638),(1367,1441220604597854264),(1368,1441220604597854256),(1369,1139544860908806325),(1370,103366643843242),(1371,8043712770123626700938),(1372,14020088509751536091179),(1373,873796744135131270),(1374,8043492070650799079567),(1375,4612203982966432923677),(1376,139104597278893),(1377,1288059732078313497),(1378,8892204445222357557421),(1379,131957301805227),(1380,986391685037899935),(1381,138554572185712),(1382,8389566518),(1383,68916852324294334302339214),(1384,12953247889),(1385,117269494144199086670413858),(1387,114363102224523),(1388,7651205209),(1389,93696068076206599713513494),(1391,1288077325875011598),(1392,7158124910807975280774),(1393,113812541137055),(1394,72846045570359781437407376),(1395,8855419025868774957083),(1396,86742604520875811462660118),(1397,111829918476942290041921591),(1398,11437499272096421175334),(1399,1085473625619234989),(1400,1896084170318086200),(1401,986404327542382734),(1402,1008911879848042513),(1403,14832787602),(1404,114363102126215),(1405,626466576952150701509589983436),(1406,7600896314770914394139),(1407,8855274911783164182555),(1408,131956429406304),(1409,3209985700644520189966),(1410,106394364519633739590410296),(1411,8412584591307564245134),(1412,8412526042313250930856),(1413,34760196392146838867107869),(1414,7158183480145401471146),(1415,7158183480145401471149),(1416,810742502202261534),(1417,16443482292),(1418,139104060145844),(1419,864790096045736000),(1420,58035339234529919429312576),(1421,842260551761551502),(1422,7084391984856363483200),(1423,986399381686542483),(1424,102816753819818),(1425,1139516821147680944),(1426,1139513522142945450),(1427,9334899280843732582573),(1428,68915671611061580860604555),(1429,1139544862250991788),(1431,8265123232005697019962),(1432,986403780940742794),(1433,788217356300238983),(1434,846779546699251858),(1435,8043708243427744768027),(1436,96768768532615),(1437,8892141388779454971934),(1438,837766299459616934),(1439,6899915549015916511403),(1440,990912328639144093),(1441,25233760344),(1442,47758178207441651138748446),(1443,102264782659642),(1444,83568857112630),(1445,131957033410728),(1446,123155503587415),(1447,15033630809),(1448,927825092632322126),(1449,123155503726681),(1450,1008889887065841751),(1451,1139516820946280621),(1452,96768768655499),(1453,7121294485151041167390),(1454,128104850071694),(1455,981898531710288010),(1457,52896666536813259746492494),(1458,58639839069350577686372486),(1459,626470506071740400000493387957),(1460,716156463526002742),(1461,869298093988094104),(1462,8892375580907947810982),(1463,130305752514731),(1464,16175112368),(1465,7084265865370938335296),(1466,873795096478441611),(1467,4612203985716755529757),(1468,4612203985716755521565),(1469,1085481323139948679),(1470,936862533691826311),(1471,8043717278673002700971),(1472,68916852324289933571375243),(1473,12618581872587074895894),(1474,7342241038884607229974),(1475,106113543323744),(1476,8892272009660182266008),(1477,8597119600882410184846),(1478,68915893012529460567990440),(1479,65893947393870761792094364),(1480,10201276470),(1482,1085463728873414798),(1483,842270998262898835),(1484,14832836760),(1485,37783175023969513511264278),(1486,9335156015159752204460),(1487,13873086582487276978232),(1488,15237528568874854981654),(1489,106114617524393),(1490,66195846802871445708161179),(1491,11437499272096421175318),(1492,1139513522210095258),(1493,8597119600882410184863),(1494,810742502202212376),(1495,98967590600810),(1496,119852807479319),(1497,927840490828922958),(1498,26296534905579585715617823),(1499,1597487),(1500,981870484633411611),(1501,1139516821147631786),(1502,1139544861982597307),(1503,1134992875655536733),(1504,1103507265045233832),(1505,83566574952471),(1506,1008905284121591904),(1507,6862981525173181931655),(1508,711654509138894875),(1509,8080610766816529203314),(1510,132504104607790),(1511,837719562094108699),(1512,11437373169657520111647),(1513,132505111232681),(1514,13872419971122982297655),(1515,1324083581899038743),(1517,113254932684857),(1518,810742502201499705),(1519,93469830922286),(1520,1080926587094179857),(1521,122408351372412926619615298),(1523,123315045737123898500644930),(1524,810742502202245148),(1525,1080962878159519856),(1526,102816485187731),(1528,1135039612819316912),(1529,1751925546499235846),(1530,1135026959979126877),(1531,1013423176526970904),(1532,932347389192257671),(1535,139104395731117),(1537,106113140604956),(1538,932356184748441735),(1539,1288061931101593614),(1540,1139544862251032757),(1541,708167596529302829295919685654),(1542,896318592173326474),(1543,96768768655375),(1544,76472970675220451356410024),(1545,20771215915288153484462606280588328994),(1546,1966127),(1547,1288055334031769617),(1548,1085481872761684135),(1549,138554639777961),(1550,138554639917225),(1551,10200932376),(1552,8855328947281171587153),(1553,1067478468093370536),(1554,76473450407667105881620661),(1555,97318457401482),(1556,684626314170916880),(1557,869298644482064498),(1558,22951780374),(1559,10201415769),(1560,106114751733806),(1561,138553498501209),(1562,648576623611994127),(1563,103366643884202),(1564,11584825526706189361181),(1565,11585118260681968443421),(1566,15034073184),(1567,1008905284121591897),(1568,131956428636249),(1569,837765747488931879),(1570,981871590654828571),(1571,7342241038334381252633),(1572,914327493124669579),(1573,990912328437588107),(1574,34760196392146838866862102),(1575,7637740263871517638790),(1576,87421711368216),(1577,113262583201849),(1578,76473450416684750496833712),(1579,7527185909015792271510),(1580,72846193301955953345216706),(1581,9298023790046486437952),(1582,4612203985717024186428),(1583,66196437121189355780538432),(1584,986402128519151755),(1585,842270998598467723),(1586,13960339651),(1587,8855279415932480438384),(1588,1080980472493310064),(1589,12482895930),(1590,13825949754),(1591,83569997717559),(1592,8892267494516890919078),(1593,1876047),(1594,14631419994),(1595,3579082724898160984081),(1596,16913121404),(1597,131956026753114),(1598,16107044911),(1599,175932061524016),(1600,16107651130),(1601,869296444989046941),(1603,2398324453952576544793),(1605,510089330454440614311525269518),(1606,1292580927314640918),(1607,7600770169994171793422),(1608,7650943033),(1609,933935),(1610,846816880412436791966988501014),(1611,8080601748622493769866),(1612,26296313544650701335158813),(1613,34759827313132582266462237),(1614,34759827313132582266462234),(1615,1400667868462891030),(1616,132503030800430),(1617,27506272499037494252396573),(1618,8855301946026721902736),(1619,864774697177841687),(1620,9335065931623943487692),(1621,139104395993293),(1622,1013423176392753176),(1623,1693481558901973017),(1625,14161445043),(1626,113811198918791),(1628,4868332964583439089578417275003024),(1629,1139542659738001580),(1630,76473413374560222181712043),(1632,9335043399330477580469)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577892,get4 s2577892 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577892 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1544120850310bd 0x34c07e44418aae 0x7c459f82d481a7 0x3f65918661186e) (w 0x12e6280877707cd 0x2a42268cb3f1641 0xed41f146d9931a 0xb3e1678906876b)) (q (w 0xf8e3c688e516ed 0x1bf637887970f32 0x1fb618a83111611 0x177a406c3c107c1) (w 0x11ec39b871306f2 0xbb43428ac90216 0x1bc418086fc8bbf 0x1144229862e90bb))) (q (q (w 0x18643448a0888a3 0x217e447878088a7 0x55c42f830f0df9 0x1e3424482eb05e6) (w 0x2b343cc485f88f6 0x1594103888b111f 0xd442cf888e9117 0xb8455d8b7d1672)) (q (w 0x2da4366888b10be 0x11ec2b2878518ae 0x21f41e080630762 0x2954280485f8f26) (w 0x2d942ef803510be 0xec40d5847b0f0a 0x216433185e10782 0x2e443c684d50cba)))) (q (q (q (w 0x66a2efc48916d2 0x1bf4257830f0802 0x137c2ef82f302ae 0xec43c2879107ce) (w 0x1e52200cb690782 0x94432287990a36 0xdcc27c844b11c6 0x1e143c8836d07b2)) (q (w 0x1e4c06987970912 0x1dfc42e87988a37 0xd5420084af0962 0x14bc29b87950ec2) (w 0x2e4428d83e709be 0x1e440b580d716d2 0xec43c9847b0f0a 0x14dc45044018782))) (q (q (w 0xf041d883cb0802 0x21fa1e0c70f0f26 0x54431444018cb2 0x27fc59181bd12f2) (w 0x2e45468b350512 0x11ee0bb830f05d6 0x25e459881511971 0x132c1b089db037a)) (q (w 0x1e2c20c89db130e 0x141406986470892 0x5ec06b80b90512 0x2a4432c85ab11b2) (w 0x1e3425086cd0ef6 0x1e640b886f102fe 0x146e3cb817708f6 0x146c17582f31135))))) (q (q (q (q (w 0x5dc366877b0942 0x5c4378817f0f1a 0x11ee23d87990f2e 0x11ec1788a9305d9) (w 0x1e441e08ace88f7 0x22ec3cc451b8f0a 0x2d7c6268b9b0f1a 0x55c378851b0f16)) (q (w 0xcda28dc7850f22 0x192c11e86210482 0x1e2c55b866d09fe 0x2e444bf851b130e) (w 0x1e0436680bb0f2e 0x34c5b4873705e6 0x35c3328b6508f6 0x23c3c284a9120a))) (q (q (w 0x153c5ae8272866f 0x12a60d5850084e7 0x284482847b04e6 0x239c3364273811e) (w 0x260a23dc45709b2 0x2df445a821304e6 0x24144e880371672 0x2232109c005011e)) (q (w 0x73c4c1427385f2 0x177e04780050a37 0x177c0a08379156d 0x245a109c0050426) (w 0x18c60645df811e 0x23c1f383e50bbe 0x239424888ea8c53 0x5b40bc86f10f1a)))) (q (q (q (w 0x35c282878b01a6 0x3402f886b0c6e 0xe3c2ef83d9181a 0xfac047879106da) (w 0x17e10983370c52 0x1cdc1d983c10bd9 0x1e34472877c871f 0x5b40bc841f0de2)) (q (w 0x21ac1d785ab0f16 0x1e5c069838f00c2 0x18a402f83e9077e 0x84c19b877f011e) (w 0x137445d405f8dde 0x325c553421389be 0x83414a8960866f 0x29c07f81dd0036))) (q (q (w 0x7760b08101066a 0xcc4125824f15a5 0xfdc47842958666 0x774198438f87ea) (w 0xf06425833083bb 0x1c121ecc41f1475 0x1c821fac83b092e 0x1376376844b1762)) (q (w 0x1c12282c2c10f35 0x28c43cb45df8226 0x205c09187ae8c6f 0x87c2cd852c8dfb) (w 0x14bc494894a8a5b 0x86c2cdc8211272 0xcfa387c215043e 0xc043df87011906)))))) (q (q (q (q (q (w 0x1dee0db81bd05f6 0x24e4297825b1045 0x3264391484b9042 0xb540c181770e02) (w 0x6dc0de833f056e 0x2ae416c485d8f1a 0x2db242fc60f11da 0x16144428503038a)) (q (w 0x190c42f868b0c0a 0x159c3bd885d0f7e 0x20043c6882704f6 0x24e4297882309ce) (w 0x1c3c16b884b1042 0x2ad410f859a8e1f 0x1c3c3d3884b037a 0x166c0ff89388b37))) (q (q (w 0x166e412870f0f4e 0x30ea1bbc3770a01 0x97c2d3470f916e 0x20064668ba68ef7) (w 0x217606f884b8896 0x2324557486b88b6 0x10b4211487d974e 0x112a211c44b089a)) (q (w 0x324c014442d87ae 0x223629788389117 0x202a447c2f5035d 0x444384489f81d6) (w 0x22ae1b989c89143 0x2da245ac23f0051 0x36c49548c98582 0x23c31b48cd857e)))) (q (q (q (w 0x2f605e8abc91c3 0x2b7a471c3191279 0x3da475c0eb191a 0x14bc318491784b6) (w 0x252e64a87ba927b 0x208a4b4ca9b0e45 0x205a1f9c3ef07e6 0x115454849798c8e)) (q (w 0x79c4ab89be9393 0x28c606f844a93ff 0x2b8c5b24a3b88ae 0x32f4265898694ab) (w 0x98c49f82eb084e 0x2ce411f8465077e 0x144e8803716fa 0x5c40bd808f14aa))) (q (q (w 0x2d8a213c16302fe 0x23c11e89311672 0x132c19d84268997 0xb9e4d482e6884f) (w 0x2a342b68155074d 0xf121d3c30f1776 0x295642283e506a2 0x171453283c3158d)) (q (w 0x2c1c14f82eb14aa 0xc3c50c8b2b047a 0xd2c1a683e894ab 0xfa41df83e694cb) (w 0x28440bf872a877f 0x29ee38388230f5e 0x1ada387c70f1421 0x298235bc06f1852))))) (q (q (q (q (w 0x18c5674a7d8812 0x2a6e2598a2e9527 0x291a55cc1bd1649 0x2dec55344b38966) (w 0x14aa523c005000e 0x2f5255ecac71572 0x15dc2d24ac790b2 0x2b4e18b8a26959b)) (q (w 0x5aa56ac41911d5 0x13d4611485590aa 0x195e09e865695bb 0x325a590c01116e9) (w 0x29842074b25801a 0xf1647a83c4881f 0x3a530c15b1815 0x13ac169400f8386))) (q (q (w 0xb4e0de84d08387 0x1ada268c2c510d5 0x2af429446b782b6 0xa9615382a48a53) (w 0x2ca2057c347015d 0x97c1bd42a7827a 0x10861a3842086f7 0x2352435c317164d)) (q (w 0xd7415243c98792 0xa9e04182a6854b 0x34a1aec1bd10d5 0x87c4aa486b946a) (w 0x23560788b32843f 0x1a3255ec8ef0051 0x5146314b2788aa 0x2cb659387229653)))) (q (q (q (w 0x15124c9c9930e25 0x1c5c3918331114e 0x13401180ac914f 0x2cd61208c0e9667) (w 0x1c0259fc565139d 0x23d46084b5f8232 0x14d42ef4b61861e 0x3da2efcc75079a)) (q (w 0xc545874b698ada 0xf342ef81230f5a 0x96c29a87df18ea 0xc564a885390052) (w 0x2fd424883b90e09 0x14e4014825b062a 0x14d43ef8c7512a2 0x6340224315987a))) (q (q (w 0x48c3d043b98212 0x24a2efc71d0fde 0x1dfa38ec007001a 0xb043e345058a0a) (w 0x60c3714b6d8f2a 0x2dde1608aae96eb 0x247c37983070f65 0x245e12f891696f7)) (q (w 0x2bde2428af7090d 0x1cfa5c8c40915ad 0x1f225c9c13f0276 0x1eec1cf8471083e) (w 0xdb422a844a9777 0x23643268bbb07d2 0x23c24784d70cb2 0x2eee3dd80d70052))))))) (q (q (q (q (q (q (w 0x12c45a08c430565 0x1cfa5ecc19b12fe 0x2f6446ac8d50faa 0x11241d784190f02) (w 0xdb430588d913ce 0x136450086630cb2 0x1eec5dd87bd08aa 0x14bc3e38355081a)) (q (w 0x1f0c3db890501ae 0x1334014808f07d6 0x4b425884829777 0x28ec4738a90825b) (w 0x10e41b687bb08ae 0x1edc48987cb1776 0x2e4a258c2230f86 0x244e04781410a36))) (q (q (w 0x244c258812d0de9 0xd843df86d10f8a 0x13641f58af8825b 0x115c3aa88d90cb2) (w 0x1064212873f0f76 0x4b63df86d1025a 0x23c1f28b7d13a5 0x11e4520819a8963)) (q (w 0x1f2c4f380a106a2 0x2eec01b8b391306 0x1f14111890513a2 0x2bcc39f84b10f7e) (w 0x30144c147bb811e 0x1cfc3dd814108fa 0x317a3ddc08f15e6 0x22643df819b1776)))) (q (q (q (w 0x1f144c180a1130e 0x23544e88b7d1672 0x88c3e187b7120a 0x23c28d4913811e) (w 0x66a28dc9130282 0x1f0c3db80a11132 0x66c09687709227 0x1e0446a87c30f6e)) (q (w 0x268c047885502ae 0x274628d8b930e7e 0x27542b783931949 0x10e44e884ab02fa) (w 0x7fc0ab852d1226 0x260c11e88551346 0x23543e187b7047e 0x241439f80b9011e))) (q (q (w 0x10e21c9c51b1726 0x268c4e8889909fe 0x146c39f87c30f6e 0x226431443938726) (w 0x2e4c3e187b70906 0xdcc4da87c68a5b 0x4b44ed836b0a5e 0x1f143c083930a5a)) (q (w 0x1edc28d8b9311aa 0xfb2096c08f0f86 0x23543e287bb0812 0x23c579873f0962) (w 0x11f45194393825a 0x23c5c9813f025a 0x4b45c08392825b 0x4b604787c30f6e))))) (q (q (q (q (w 0x9be21f884304dd 0x2d12194c1570651 0x1c5c38f8191083e 0x1c4c4b983310727) (w 0x1a8c31089d50e42 0x1cbc244872d1452 0x11f6393871b1176 0x1c4c4c982c51385)) (q (w 0x146e20f86f88963 0x12c423e83070725 0x1c84389872d12e6 0x1ba445d872f13aa) (w 0xe4e393871b0976 0x11f63e2898b0f25 0x1e4a220c2c10881 0x14d438244bb8582))) (q (q (w 0xbb405e82e88a5b 0x44c5e486f2817b 0x572314cbb90f4a 0x14b437d464f8c9e) (w 0x1bec17c87b88a5b 0x210e22d84528f77 0x26c246ac26b17a5 0x176c3078ba714a2)) (q (w 0x2eba489c5dd0b76 0x2f3c3c5498b8a6a 0xdc431185c6936b 0x10c4147803f019a) (w 0x2c42e680ff0202 0x116c0b08a3f0bba 0x7c2e68100807f 0x2740b0803f0bba)))) (q (q (q (w 0x7e162845b01b6 0x234c22583cf09b1 0xfe42386590bba 0x23644628adb0891) (w 0x1e343438722851f 0x270e1c484348863 0xa24e8c2310051 0x159c57549d3811a)) (q (w 0x28fe4688b689467 0x191c20f864f0e45 0x1cb443888249483 0x25ee017897a94a3) (w 0x277252ccb4f14b1 0x14d437d49dd8372 0x2b6e22a85429523 0x192c46c86210689))) (q (q (w 0x2d161318c70868b 0x2d9415382011459 0x1af412987c4854f 0x2df60bc8b46945b) (w 0x5aa5c0c33b1719 0x60c05e4b9381ae 0xc2c54e894302ee 0x20d61e381ff106a)) (q (w 0x2dc45c082cf1611 0xc2c05e8a9c9773 0x11b40c1817703fe 0xc2c60e8bb88617) (w 0x6b40ae430b8b16 0x36c1594a9d8216 0x7140e786c90e6e 0x1d4451286c89777)))))) (q (q (q (q (q (w 0x1b0c61e46c9825e 0x2eec11e86c9011a 0x177442385bb0cb2 0x2472364c12f153a) (w 0x1b223a8c6170572 0x1b260978751056e 0x123c47e82b91879 0xba4209812f0d92)) (q (w 0xb540a8822314a6 0xc3448381f10616 0x104e2c5846d106a 0x9e2364c45f1309) (w 0x1b0c32e88590b32 0x2c9c06945998b16 0x123c36486e50ace 0xc2c20981968d87))) (q (q (w 0x241c15b85988827 0x30f42c58c1d1702 0x2dc4209892f0a92 0x162c23688350a06) (w 0x2bc4412430b8616 0x1b744968ac30bba 0x140c36187230f1a 0xc2c0c6817b030e)) (q (w 0x162c2368835056e 0x241c60e8b808617 0xc2e5b8858b0616 0x104e3c689810db9) (w 0x34a2a4c2151251 0x1b4065459981d6 0x20f2361c16102ba 0x227c3cb47518a5e)))) (q (q (q (w 0xccc30c884702ba 0x23f609c862c906b 0x261604480830c59 0x2872512c3790c59) (w 0x287606d8ac3058a 0x402529c13714a5 0x117c3b4409b8136 0x61438442cd859a)) (q (w 0x2a7607587968ed3 0x23a2561cad909b1 0x206455b8a9f06da 0x55c4fd48e99116) (w 0x2aaa578c0b91346 0x2bc44c3862d148e 0x261e09587e71066 0xde4523c54f0951))) (q (q (w 0x15d43168bcb0996 0x222c0b3898715e6 0x210455d88e282cf 0x59c55b88e906f2) (w 0x9e42978535107a 0x35c44587e71072 0x109c050819b02cf 0xf2c4bd89e70b5e)) (q (w 0xd44058b5504f2 0x13344458007006e 0x9dc57240a194fe 0x23a44204427847a) (w 0x132e61588fb13f6 0x9644208ba9144d 0x1f240cd82bf0ec6 0x20f421381cd0996))))) (q (q (q (q (w 0x35c0b3852f0e12 0x1f9c55d88390dca 0x29fc4058b550f2e 0x4e4445808f099a) (w 0x28613c80a10c5a 0x222c3f38833054d 0x286050813d000a 0x284006800501f1)) (q (w 0x59e19987c88143 0x32d43168abb172d 0x96644587e704f2 0xa9e1608ad90ec5) (w 0xc4442087090f2e 0x2dc3f38abb1752 0xf72265c0a10c5a 0xf7628481cd04be))) (q (q (w 0x289c61584cb0f91 0xc2a265c88b03fe 0x132c5b2430b84c6 0x9e4297883d07ba) (w 0x222c12c88390356 0x28431680b70fce 0x14042a7883c8143 0x6ac13c852f12f6)) (q (w 0x2ce401a80371072 0x28605082599116 0x209407c81790b55 0x942265c00d0142) (w 0xbc2284c3e509fa 0x18b405b87e71576 0x2ccc0ae47638996 0x942471c7e502c2)))) (q (q (q (w 0x1cb44ec843909f2 0x231415982b111c6 0xb041988619108e 0x289c3e4828b1752) (w 0x10241ee87971856 0xbcc13c852f107a 0x2dc3b181ff16ca 0x1f9c265862d1576)) (q (w 0x209416b80d71116 0x96441c81ab0142 0x14bc1ee883c8143 0x6ac41c8279144e) (w 0x289a05bc88b03fe 0x14bc41e83dd04b6 0x222c0d5883904f2 0x30ec45b8c068997))) (q (q (w 0x16f444f8a108ec7 0x7cc16e87970c26 0x444180888b0476 0x1ec442087090e5a) (w 0x4441808834916f 0x223441e48358482 0x1f244c3c26311d3 0x222c45b883513b3)) (q (w 0x1ec4384872d1082 0x90419989d8906b 0x210438483011116 0x13b42fc8674916f) (w 0x12c0328511033e 0x14460a985950416 0x113c16280db0075 0x6444e381fb0dca)))))))) (q (q (q (q (q (q (q (w 0x128c25088251072 0x223441e85110912 0x1f943ad80810d82 0x23b42ea82231062) (w 0x183c16e85dd0b9a 0x301c18081110bb6 0x1c2403487971116 0xee39682791082)) (q (w 0x67c04a80470125 0x1fec298853504aa 0x11e104888b0446 0x18b405182c10501) (w 0x17d42fd8047010e 0x82414681db0bca 0xec3e483330662 0x7cc45b82370062))) (q (q (w 0x211c307861905ba 0x1a460387630bb6 0x1d6c3968111106a 0x1c24180888b1062) (w 0xf9a018c8410f62 0x128441284090a12 0x222c04787091082 0x175447685108077)) (q (w 0x8ec12083330c36 0x2092023c22303e6 0x26428c84d713be 0x197c34c81530b2a) (w 0x184c30682410bae 0xc0402382dd04e6 0x18e2023c83d1116 0x99420683e516de)))) (q (q (q (w 0x256445808f172a 0x26638482a71049 0x19cc2048bab03e9 0x1e5c04c81790dca) (w 0x11c085890501ae 0x71401d80950d82 0x23c42087b10e12 0x11e41e888b0062)) (q (w 0x20941f584a11171 0x9044c18b9115ae 0x1ec4023823d047e 0x222c04787091082) (w 0x25d2023c83d0062 0x25626b86630c16 0x202a04ccc1907cd 0xfac04a819f81be))) (q (q (w 0x8f40e287970132 0x1b9401d888b04c6 0x5fc0bb823d104a 0x23c02387c904c6) (w 0xc641e80311116 0xee120826302cd 0x82c02580650755 0x242c0a982dd08ea)) (q (w 0xc2023c5d50c1e 0x116c5184031911a 0x19601882788097 0x20cc5138b8116ae) (w 0x2b4a04ac3391116 0x117c20e41538626 0x1b940c588250c2a 0x1c24483879705a2))))) (q (q (q (q (w 0xbcc17d83010f92 0x183c42c865905ba 0x222c2ed85dd108e 0x8260c5806482cf) (w 0x1a4047815f0e59 0xb5c104420b9116 0x3644b042098b16 0xb1c125802100d6)) (q (w 0x1b94360815f02ba 0x5cc0c281890e5a 0x20c43f2875b00ca 0x186419881db05ae) (w 0xb74309860d0b7a 0x8243e4899f05f6 0x324419840d98b16 0xbec16e860d0c32))) (q (q (w 0x1cb452d86c083b7 0x16f40328171030e 0x162c16b82dd0c26 0x8263fd81db0f92) (w 0x1cb4372845f141d 0x1b043fd81710306 0x8241808709030e 0x36441281db0f92)) (q (w 0x82644f815c81b3 0x95610481710e59 0xc7a139c9871115 0x6f40db82819906) (w 0x222c06c820b02ce 0xa0206cc88d107a 0x59c12a4281837a 0x36411e81cd0502)))) (q (q (q (w 0x20f413987971116 0x162c16b8065111a 0x3640ed87c881b3 0x156427d8c7081b3) (w 0x2b0a0edc88b02cf 0x8f404c825587d6 0x16f444582790416 0xec44542738cbe)) (q (w 0xa0604c823c8077 0x222c13c820b0812 0x186401d8273104a 0xb74309860d0b7a) (w 0x9e420481da851b 0x10e4104872c854f 0x31c413c84fd0f2e 0x209412a888b0ab2))) (q (q (w 0x9562de865f054e 0xacc0b6819f0dc9 0x1e5c10482c10e5a 0x9e4105823d038a) (w 0x2b0c41242c79116 0xc061f582790812 0xdac26185770b41 0x14940f48507144e)) (q (w 0x155c2ac8c710a4e 0xb1c42386590602 0x20cc49082550c12 0x7a6179888b0fce) (w 0x714372819f0565 0x82c396823d02ee 0x241c15b87970412 0x102441282730c12)))))) (q (q (q (q (q (w 0xc02105c88b04f2 0x76c10588470cb2 0x7a617981e90f92 0x10141aa84c31599) (w 0x1f9c419854d04f2 0x222c12f825b144e 0x159422087968417 0x28ec37242558b4a)) (q (w 0x10e40b6882506da 0x2364104872d02e6 0xb0419a8619108e 0x82c13c87971016) (w 0x90413187c91242 0x222c14682f303d2 0x36606c884105ae 0x7a654183c50aad))) (q (q (w 0xac2139c0d911d1 0x22843d8428d91c6 0x18b2163c313064a 0xbac05b82b9050a) (w 0xc7e445893105da 0x122c246837f08d5 0x151446b8871153e 0x1f942ac850308aa)) (q (w 0x56c54e8a508757 0xfa40318464878b 0x23bc0348636883b 0x2382220c88b0476) (w 0x18b2235c88b00d2 0x122440c8c4b0bda 0x248422a84111436 0x20f413187c91016)))) (q (q (q (w 0x9e4297808f196a 0x904445814b1072 0x67c465447585ae 0x98c0e287970f92) (w 0x14bc047883d047e 0x904445883904f2 0x1c240b6819f8dca 0x9ce13981f308ea)) (q (w 0x50409c8a2508c9 0x240c13c808f120a 0x16aa23ac88b0142 0x241408c870902da) (w 0x11d43d882730216 0x279a251c2791116 0x2f2c1d783eb170a 0x202c22a84a31032))) (q (q (w 0x96406b808f0c5a 0x9cc0858279120a 0x96644584750f62 0x34077895b033d) (w 0x222c13c890504b2 0x11d43d882730216 0x10144cb80f4833f 0x206401881db117a)) (q (w 0x3640858119120a 0x7cc3f3883305ae 0xc6384888b11de 0x28449788fd1209) (w 0xc0414041db9116 0xafc15986090cbe 0x42c5c981710f92 0x76c3d880d90062))))) (q (q (q (q (w 0x14bc15c883d0f2e 0x7cc11e81c51072 0x67c44588ef011e 0x9e2018c2790dca) (w 0x76e44580a1120a 0x8f401c846504f1 0x50409c89850c5a 0x67c445892f03b6)) (q (w 0x20f40f980d88073 0x20e413c852f11de 0xe43d8819f1116 0x206212cc10b03b7) (w 0x241408c8a7f1526 0x9e40ed88ef011e 0x1c2401c87b104b2 0x20cc0cf803102da))) (q (q (w 0x3e2018c88b0fce 0x148a01cc2b9001a 0x56455581050206 0x81c0678215042e) (w 0x1c2440c80390c5a 0x1ec406c81110246 0x1cb43f388330142 0x222c13c82b90062)) (q (w 0x7cc41c852f107a 0x141c20285548073 0x48c0ac88191556 0x36410a8219042e) (w 0x1f9c41987b1040e 0x1fb418f410383e6 0x1cb441980cf0206 0x14bc41e83dd0062)))) (q (q (q (w 0xae431681ab1072 0x2722081c88b04f2 0x202c0758455147a 0x30c42087970832) (w 0x2dc14280d11752 0x18b401c80310e5a 0x1c2444582790572 0x44406c40398206)) (q (w 0x40c38480390f62 0x14bc41e80310e5a 0x280201cc1f31072 0x202c1b6889f08aa) (w 0x18c1f583e90f2e 0x222c01c808715ae 0xe613c80310e5a 0xfac1f48c471015))) (q (q (w 0x222c0438ad700c6 0x18e13c80310e5a 0x1074001846d0c7d 0x11ac355802500d6) (w 0x178446c879702c2 0x1b041b686630cb2 0x10344fb84d90856 0x1f943ad83eb06aa)) (q (w 0x20f413c87e71066 0x1cb406e88390a5e 0xa0444540038062 0x20e4297883d04f2) (w 0x1404657879681a3 0x3542ee836d10b2 0x344034823502c2 0x13345aa80dd0006))))))) (q (q (q (q (q (q (w 0x28c0d580310e5a 0xae437280630c5a 0xe4405888b04f2 0xe622a886c8007) (w 0x13ec22084070ab1 0xc11b8ad91016 0x20e413c852f107a 0xeac31e40039116)) (q (w 0x10bc1f583b706fe 0x1aac26c84d50896 0x20e4297883d15b2 0x211c42c88d30cb2) (w 0x1e5c10480eb0bba 0xae431680a31016 0xc439688310fca 0x222c0018b210216))) (q (q (w 0xf141e78a2280c7 0x133456c880b0f2e 0xc08580310e5a 0x1042001c0630ff6) (w 0xbcc0a98311177e 0x1f2426581b90482 0x20e4297883d04c6 0x2502031c0031116)) (q (w 0xa143168379148e 0x8c4117806305d6 0x19944058455148a 0xc26582791116) (w 0x34641c852f107a 0x21c04686850c59 0x9e456c80630462 0x1362031c0031116)))) (q (q (q (w 0x234c32c844b1376 0x342046c5dd108e 0x18c046815d0216 0x1cb456c880b153a) (w 0x1362031c2790062 0x104432f8499071e 0x34655882fb0c3e 0x82c537887307cd)) (q (w 0x20640688841058e 0x214c361810b0e12 0x1d6c046815d1422 0x90441988310fca) (w 0x1b0413187c904f2 0x18c3d8888b04ca 0x20e4297883d08aa 0x1cb400184cb153a))) (q (q (w 0x152c28040d18062 0xdb424482550207 0x210422584d50416 0xbec49088d30cb2) (w 0x22542ee884705e6 0x344034823302c2 0xc43968455153a 0x98c3e481ab0482)) (q (w 0x222c41c852f107a 0x202c03187b10006 0xc618e80648007 0x20944238a110ed1) (w 0xa9c41240638006 0x223441e82d70006 0x18642bd85b281a3 0x211c127824b10b2))))) (q (q (q (q (w 0x181c49586c10bba 0xb04034808108d6 0x28c3cb8b8b01d6 0x24c420485030c5a) (w 0x20c43ad81f50572 0x222c40580d10f62 0x1d4413c8003104a 0x23f40b540d19072)) (q (w 0x28644580a11206 0x36406f8be11195 0x5e408586c10dca 0xc412816b02fa) (w 0x1c242e086e481b3 0x36406b817302f2 0x7cc11a80a10f62 0x1cb44058003104a))) (q (q (w 0x222c0e781c501a2 0x364477827881b3 0x366068872d1116 0x36411e808f04f1) (w 0x1e5c068872d1116 0x1f240018b8681a3 0xc404a40d981a2 0x20cc19f8b810316)) (q (w 0xc600188251116 0x4443d881ff13fd 0xf54085888b1066 0x16f431b80690476) (w 0xadc5e888cf0c12 0x222c0e281cd0062 0x1cb40758003104a 0x1f243cb880b01b2)))) (q (q (q (w 0x17c40e5409581a2 0xa0c015803d0bfe 0x2c422581010d82 0xa2c53c845b0326) (w 0xb4451382d70dca 0xc4128223040e 0x234c2e68b59046e 0x1cb407582b117a2)) (q (w 0x18dc2ee85bb0f2e 0x202c04a823d00d2 0x3443e4803101b2 0x6444a1403d9116) (w 0x3443e48031007a 0x81a01ec003104a 0x8dc0dc81b7016e 0x256445809516b2))) (q (q (w 0x25401882b70079 0x261c018c0d10f92 0x37c3cb403d9116 0x271c46c844f0896) (w 0x1943b288bb0c32 0xdb41b980a10f62 0x23c204843915f2 0x20cc2978279107a)) (q (w 0x20e4405888b0fce 0xf43e480310482 0x5e437281730e12 0x2e3a032c003104a) (w 0x1a426483e516fe 0xb04655892b08c6 0x20cc17983071082 0xf43e482410fce)))))) (q (q (q (q (q (w 0x20e4297883d0812 0x2a7413c8003104a 0x194396880b0062 0x190421140958e12) (w 0x1d041b6810d021e 0x211c46c83e702ba 0x225430c806900da 0x1c240ca80950666)) (q (w 0x1f2412087e50eb6 0xc4128409007a 0x1cb44058a9d04f2 0x20f413286c100ca) (w 0xc444588390a5e 0x211c462828c812b 0x321c15f83350c32 0xb5c04a81850dca))) (q (q (w 0x1f241208003104a 0x132c54e828b007a 0x194396880b0062 0x8fc5c88982812b) (w 0x23346438069038a 0x1864490803a8143 0x2843728063030a 0xc41280950f62)) (q (w 0xf43e482411116 0x20e4297883d04f2 0x1cb44058031153a 0x1f12001c79700ca) (w 0x46437a403187da 0x2fc45b583c68077 0x1234478403d84c6 0x89416c40638916)))) (q (q (q (w 0xdea032c27b15da 0xd7416a82ab07ba 0x2e7459540958356 0x1abc03887868143) (w 0x98c1878b2a8163 0x3461318950816f 0xc3c47a8a6514a9 0x282c118822f01a2)) (q (w 0x98c12e8b61016e 0x3663c4823c816f 0x55406c81651335 0x255c15189cf0b8a) (w 0xcfc2c5884d012a 0x330206cc30f016e 0x7c46328b6103f2 0x23d406c81f50812))) (q (q (w 0xc3c05b833f0142 0x1b5400a869681b3 0xc3c47a817f03f2 0x290463a4105939e) (w 0x65c1078c250006 0x4365a780d3035a 0x4e411e81cf15c1 0x4143b6810d02ca)) (q (w 0x42c4e7848902aa 0x2540a889570546 0x2842c5884d0402 0xc3c05b833f186e) (w 0x7fc55c409581b2 0x2ffc4994095812a 0x318410240a1812a 0x37c3ca40b79592))))) (q (q (q (q (w 0x3f402b40d98dc6 0x35202bc30f04da 0x2cfa00fc06f003e 0x80c56440fd8912) (w 0xc626878b020b 0x25418781710de2 0x4360698b490142 0xfac46a8b690d29)) (q (w 0x135426c87950912 0x584423865910fe 0x1abc086871312be 0x28404a830f11ea) (w 0x1a52086c0d31692 0x1de43ca410f9976 0x1e1c086805702a7 0xe9a02bc0950142))) (q (q (w 0xdb43c589e90406 0x2d844af80d50ee6 0x10240bf88d50e26 0x2d24050809502a6) (w 0x1e3400186cd01a6 0x1e340c9878700ae 0x12444f7405780ae 0x1bc4001817f0f1a)) (q (w 0x6b405b81710f16 0xc3c3c3805701ae 0x2d243c187350142 0x15e04a876101a6) (w 0x15e02b80950eb9 0x1924225836d0951 0x1a5413a82b10c12 0xcfc15b81e703e2)))) (q (q (q (w 0x196205bc30f04d2 0xc3c087410d851e 0xcfa087c0a1012a 0x2d84087826d05a6) (w 0x5ec5a781ad016e 0x25418780d30326 0x191a05bc0570142 0x1c8407ec51b01fa)) (q (w 0x30d20a9c6c70e46 0x1ae20aac7730a6e 0x218a00fc155003e 0x1b6c353866d00de) (w 0x55429c801e82ab 0xa40a581a102a6 0x15c04a80d3032e 0x7e0018b4f016e))) (q (q (w 0x205207ec0fd0dfd 0x31343b78c4d0a6e 0x1b6a07ec17101fa 0x5c407e86c5189a) (w 0xac413a869481fb 0x25ac5c1864b0c16 0x25418780d301fa 0xc5a780570142)) (q (w 0xc3c00f8105003e 0x1b2a00fc0a1012a 0x34c00f80df183e 0x2bea00fc057012a) (w 0x12c415840fd8956 0x4162f0860b15be 0x113420f845b0db5 0xb40f6414b8896))))))))) (q (q (q (q (q (q (q (q (w 0xb626f88bb0426 0x12a4016800b03a1 0x414325814b06da 0x2ef42a580fd00e6) (w 0xa7c5cc84ab09be 0x6e41698b2316d2 0x15c05b88f501a6 0xc0bf81ad0052)) (q (w 0x1a5413a801f1956 0x284c18780950142 0x28404a830f0d2a 0x2e0a00fc0951266) (w 0x25e2016c6dd01be 0x15e41180d910ee 0x71428088591395 0x28d4467836d0bba))) (q (q (w 0xdd412440b79446 0x7440058149184a 0x1ddc0f28b6104e2 0x63459180290306) (w 0xc3c050866102ee 0x3092082c01f012a 0x14041a5814906ee 0xe4413783b882a7)) (q (w 0x14041a5815311be 0x15b414e87ff0a96 0x9ac5b0869505ca 0x5dc591818311ea) (w 0xc3c0508661020a 0x6ac087801f012a 0x3e421f83b8820b 0x80c00284c706be)))) (q (q (q (w 0xa745de8525184e 0x269c5b4829f050a 0x2a3447d893304d6 0x2c8c0c88177020a) (w 0x28400f81830cc2 0x1618788f5012a 0x7e03483e700e5 0x120a050c4f71781)) (q (w 0x10241f241058956 0xd344f487ce821f 0x244c0ae41538696 0x67e25588c282ab) (w 0x328a0d0c17f0e25 0xf0c4f441d1883e 0x3f20f2c95503b7 0x10b456f41e7897a))) (q (q (w 0x198c32c85e111b2 0x229435641ed81d6 0x298c359420987e2 0x83e43d87ae8417) (w 0x31e20dbc1b71299 0x1d12109cc750616 0x2afa10bc0170a6a 0x27142c242258582)) (q (w 0x240212ac7b917b6 0x23145d341298252 0x31b4134c61904b3 0x9b60e08b6684d7) (w 0x1bb2137c455101d 0x124422a854511ce 0x9ce0c88bc284e3 0x27c213cc06912a5))))) (q (q (q (q (w 0x5fc4bf428d87b2 0x2e6c001429d82f2 0x1e2c36680d3035a 0x1304256879902e6) (w 0x271c1cd42a792fe 0x62c15342c7817e 0xa9e3778185058e 0xb1e63a84910a59)) (q (w 0xa41608065065d 0x1962df860b0c42 0x86c29385490aa5 0x279456042d189ce) (w 0x2edc349850f0582 0x6fc168802900ca 0x149c2a9850305e6 0x19600184e70436))) (q (q (w 0x14dc168c9290051 0x8545ff80650f8a 0x139c10d85270aa6 0x15943d188c680cb) (w 0x143c6368ac10812 0x1943cf879b0a0a 0xc5c1798bff037e 0x19627386250436)) (q (w 0x2c52169c32709cd 0xa216ac1bd062e 0x137c263430184b6 0x110c0f4835b0aae) (w 0x99c29385a30b3e 0x27b438a41e98642 0x1bcc3d287a70f46 0x1940f4426781a6)))) (q (q (q (w 0x1a4c2c441e985a6 0x19e417c8048861f 0x1c143e287ad0232 0xec3de4049902a) (w 0x7e426b87a68077 0x16142b2859d0912 0x187430f88590cbe 0x14143cf879b0662)) (q (w 0x203a18bc5530a06 0x26c426b831f96be 0x186430f860d0cbe 0x135c08c82bc8643) (w 0xcc422287bd0dea 0xb0401d41198642 0x135c33185bf1362 0x244208cc1190c86))) (q (q (w 0x122408c81f90ed6 0x86c31283eb062e 0xb4c16a84e705e6 0x6fc29381e900ca) (w 0x7e652685848233 0xb4215ecc530f72 0x85420482bd0a72 0x86c31285530a06)) (q (w 0x149c0f484e705e6 0xc8608c8ac10aca 0xa403f83150e21 0x8541e58539082a) (w 0x29cc273821b0c4a 0xc8408c80650a4e 0x1ef4563880e80ff 0xc564d889490c22)))))) (q (q (q (q (q (w 0x183416c822b1109 0xa41228619118a 0xc54622803b11de 0x1fc15e863901a6) (w 0x46456085650642 0xfac281831704f6 0x86c10a86250aa6 0x6fc27382d505e6)) (q (w 0x7a416980650a4e 0x1fe16081f88077 0x208461e88ef0cf5 0xee01d80028233) (w 0x17a42f182ff0a41 0xe0c01583710c66 0x2f5c15741e983b2 0x5c439541f98562))) (q (q (w 0x159c33781e08437 0x21643c1878f17c6 0x4c409a873683c3 0xabe2b386f8848b) (w 0x1c1a15ec13d0cc9 0x30f2169c7af0efa 0x73c11f42d588aa 0x135401643158112)) (q (w 0x2d8a016c6490cbe 0x8d442a43179372 0x31a2190c1390d0a 0xd8c1178b710a5e) (w 0x2eca193c36906ce 0xbc455d89050a6a 0xc4c0d28baf064e 0xc5c00a81390642)))) (q (q (q (w 0xc9e0e681cf057a 0x97c1adc98b1765 0xa1410b435d92a2 0x85a1afc31305d6) (w 0xdec4a843638272 0x23c0d58baf06cf 0x14d41b38bb286d3 0xd8c0d5835f06d2)) (q (w 0xda615e8089011e 0xc9c11e831306b9 0x87412f800e86e3 0xdc081421d91ea) (w 0xbac14f835f0b3e 0xdda081c1ab02d6 0x12242d1826d0a96 0x186420f864d08e6))) (q (q (w 0x2c160833518ea 0x42c0a083630542 0x9040d580050206 0xaf41b8821d12a2) (w 0xc9c02f8369047a 0x1dc40cd400b81a6 0x2ec2f68105095e 0x40e0b58a651636)) (q (w 0x14042a781ef1695 0x2faa0cdcaf906f2 0x6ec41584270a5e 0xc4c58d8103020a) (w 0x5ac05d88550632 0xf743e341038272 0x93423e852f1632 0xdb40a5864b0c42))))) (q (q (q (q (w 0xc4c06b8103156e 0x4e442a816b05e6 0x29940cd81a71636 0x8fc11e82410016) (w 0x17c19381ab06d2 0x1401480d3057a 0x1f2c20f82ae8017 0x188412687bd0da2)) (q (w 0x2adc1b6814b0c96 0x116c14789e08207 0x23b442c8a290dce 0xcc430c861b0c3a) (w 0x40c09685ed0912 0x5ac4bf82f301ae 0x23c09c8b1b10aa 0x66a081c2bd00be))) (q (q (w 0x40c62782b9039e 0x34c081c2bd0356 0x240c0bb85aa8297 0x7be5a584a88337) (w 0xde40e7825d04c6 0x2f1210ec2b915f2 0x1fac3af8be90caa 0xc2419d823d039a)) (q (w 0x2c6c42a8b4f05e6 0x4e4047817102fe 0x52c0cd821d189e 0x8761b1816a8297) (w 0x346005814b01a1 0x73c10e832101e9 0xaf60bb819b047a 0x206c3a684d31759)))) (q (q (q (w 0xc242ec817b07de 0x2c9415e8c3d061a 0x7340bb817f01ea 0x34c11e81cf043a) (w 0x84a15ec14b0336 0x2ee40bf80f5164a 0x7340e7821d057a 0x2c0a580d1047a)) (q (w 0x255c58440d18336 0x2dc448381651836 0x30745c6416584c6 0x5961318b7102ca) (w 0x3440b2814b12a1 0x6ac1b340d18016 0xbac10b828506b6 0x224005814b06c6))) (q (q (w 0x22bc45141658106 0x66e58e88ff0cae 0x66a109ca4506b9 0x8dc12082130272) (w 0x224068800b0296 0xf1c2b380508337 0x9344a88c790c3a 0x8c402f82a10582)) (q (w 0x52c0b282f30336 0x2eba028c0d10016 0xf1c5228beb0a5e 0x20c04484fb06c6) (w 0x20e1198235039a 0x31e41fa84971521 0x16141d284ba82cb 0x193442c847104aa))))))) (q (q (q (q (q (q (w 0x59451486990d3e 0x2fc42b3841f0a06 0xa844a88c7918ea 0x20c028419b85e6) (w 0x66a028c00b0296 0x87417185751662 0x8f4497823b039e 0xc541b140838622)) (q (w 0xcda0cdc13d05c6 0x28a40b28c751652 0x31e4199861b11da 0xa6c04182410542) (w 0x66c0b582f30622 0x1b7a041c14b01a6 0x2c5c3f5800f14b2 0x7341ae823c8337))) (q (q (w 0x5cc0b6819b0427 0x52c17980830656 0xd6c0a582128107 0x27ec63a419b8296) (w 0x157c2ae8275083e 0x161c1c581c28427 0x1884344832f04aa 0x143410986830d4a)) (q (w 0x254429e82a10a3e 0x314c3a18c790ace 0x9041e342178a6a 0x1a8c2818621065e) (w 0x85c10ec59112b2 0xa844a8853518a6 0x254210bcc790ace 0xb5210ecc79043a)))) (q (q (q (w 0x278c2c386e102f2 0x189c27642318ace 0xcbc10982110346 0x1a4c34486210d4a) (w 0x254429e83bd0462 0x11640e141a38ace 0xcbc2c385850422 0x1a8c34f862110b2)) (q (w 0x25c410e81a31452 0x159c10b87930ea6 0x254463c82a10a7a 0x34c0a5819b0516) (w 0xc8418b419b8106 0xb5432341a3839e 0x5e449d8c75187a 0x16ac56480d702da))) (q (q (w 0x34c0d182011206 0x11344e685848347 0x186430e88d910b2 0x23244bf4211866a) (w 0x107c5988c748427 0x6ac0b182110832 0x249429a88028423 0x84c06b8210842f)) (q (w 0x159c10b812b02d6 0x8041208c790542 0x34c0d1823f047a 0x25441bd835a8257) (w 0x20c095819a82d7 0x2c06880510296 0x275c3e540518052 0x125c487408396f6))))) (q (q (q (q (w 0x4ae297882a81a3 0x20bc53e8c730fe9 0xcec477414b8256 0x1c9c415867b02d6) (w 0x26c416c811103e6 0x1d242a286630b7e 0x1e44381800304f6 0x6ec27881c10646)) (q (w 0xbcc0a5881f037e 0x122427a84f70b3e 0x70419487ab11a2 0x13d427b859f037e) (w 0x1a6c402419b91a2 0x234424482f30f22 0x207c27a84f70b3e 0x66c5b08b170296))) (q (q (w 0x66e0df81c10376 0x20aa095c12b105d 0x2f743e182630cf6 0x30fc5b887eb10ca) (w 0xfac0dd81bf0382 0x13d4279812b0aa2 0x4ae0cd814b103e 0x2b6a0a5c4ad1681)) (q (w 0x236c2c4419b8582 0x48c44b41a38892 0x19ec61a41bb90a6 0x19ec00b41bf8052) (w 0x8465ae89328383 0x12a420184090a16 0xbc01b80351282 0x1af2109c0bb01f2)))) (q (q (q (w 0x1e6a10ec729182e 0x2ab2041c08316f6 0x2d2a118c82108aa 0x19ea108c40d0422) (w 0x8c41088417151e 0x12a41cc83eb01a6 0x106406b897b077e 0x3e40178037006a)) (q (w 0x1dfa07cc2130176 0x25ea0ddc78b0376 0x15ba108c12b06aa 0xd444ee859d0512) (w 0x16ac01a85af1306 0x5fc0b9816301ea 0x10f4204840b02f2 0x23c1a788c10876))) (q (q (w 0x58e09580bb01f2 0x58e0b184091265 0x3e44bd80bb1455 0x2bd4020416382c6) (w 0x178c2e485c3019a 0xe3421b80a90bce 0xac40ef820d052e 0x31fc126810101fe)) (q (w 0x192c31085d10c16 0x2d3422486f90346 0x20743a7841901ae 0x1e3436e87bf057e) (w 0x58c05d80f50032 0x21d4224401981a6 0x34c07a8b4f12f6 0x58c05d841901ae)))))) (q (q (q (q (q (w 0x24e200cc0190083 0x58c21381630082 0x2ec07a808b006a 0x24fc1f3403581f2) (w 0x3e40458163006a 0xd605d80f5006e 0x8440b180410b2d 0x3d40b8817b006a)) (q (w 0x3e400c80bb069e 0xd605d84288033 0xd41d78c4f0381 0x3e400c80bb01e2) (w 0x641a78ace8033 0x19ec5d740358256 0x1060d980c9036a 0xd4017808f010a))) (q (q (w 0xbe07c80bb069e 0x3e40b4801907d1 0x313c0204019805e 0xbc09f8019006e) (w 0x10a407c80bb069e 0x17462440198176 0x16242b38c32805f 0x4ac1b540358b0a)) (q (w 0x10609588ba806f 0x118a02ec12b1181 0x4ac00940858256 0x2609580088027) (w 0x2b3a045c12b0985 0x4ac07b40c98256 0x3de095899481e3 0x6c207cc12b10e5)))) (q (q (q (w 0x4ac44c41638256 0x6c6095835482d3 0x2c1a0e0c12b1611 0x4ac5c641df8256) (w 0x84e09589be8423 0x2752118c12b18b1 0x4ac00742338256 0x69609581a4801f)) (q (w 0x145a11ac12b122d 0x4ac5c042378256 0x79e09581e6847f 0x24e207ec12b01f9) (w 0x37c4ba412b84c6 0x2c8407a890084ab 0x8f41038bc7001a 0x30f407ac08f11de))) (q (q (w 0x4ac49c81771286 0xa6e4778c3c852f 0xa08cc12b0231 0x181430782d904f6) (w 0x2e4c0e2896b0566 0x81c5908b5900b6 0x24e43c6811903e6 0xa5c19f82f30f4e)) (q (w 0x85414d405b8256 0x24e414b833f00b6 0x20842c9805b8256 0x2a3c1e34119800a) (w 0x98c14088ef03fe 0x23c08c859700b6 0x16f44354119987a 0x24a40f982dd0c26))))) (q (q (q (q (w 0x1e9c18d87010222 0x2fc460e823f178a 0x98c08c87230f1a 0x4ae2cd890705e6) (w 0x2c8c5e283bb0e61 0x241c2cd812b063a 0x394407412b84c6 0x233c08881230e02)) (q (w 0x1b7406d8b3d038a 0x7ac5e282cf0546 0x98c08c87230f4e 0xec0958339056e) (w 0x69a04ac0950f1a 0x294c0a1819714ce 0x2f145dc829912ae 0xc2c4078b0f161a))) (q (q (w 0x209c19c81190fb2 0x4ac1318095036e 0x71420980d281cb 0x2f1459e8503059e) (w 0x2540db8339078e 0x166c072812b04c6 0x29aa04ac8210b26 0x270c08040e581d6)) (q (w 0x19ea08cc3b701fe 0x3ac616412b8446 0xd1c1a488be836f 0xa5e29a87cc83d7) (w 0xadc2c285030769 0x98c10889070d12 0x159c0f587670d4a 0x143f48c1d0256)))) (q (q (q (w 0x252095c3410006 0x3ac22a871902f2 0x1b4c3248c2d088e 0x9ec2b184d10d02) (w 0xd241a180030fa2 0x140c36c4211868e 0x19ec108879c8533 0xbcc126412b8256)) (q (w 0x1c6432481b68423 0x162c0f581030d02 0x76433541038fa2 0x3f2000c3530002) (w 0x1f5c4e384091956 0x42c48bd5089e 0x2364305868917a2 0x1c6407585eb0c96))) (q (q (w 0x40c3f4803b0016 0x1ed429e87d10582 0x88c00182970256 0xbe437b40018cf6) (w 0x2414085816d1362 0x3ac06f87190da6 0x16fc32485eb01ae 0x9ec2b186830d02)) (q (w 0x1e7400183470692 0x433d812b0f6a 0x63ee87d1052e 0x43f0852f0fb9) (w 0x2e0f384e28003 0x58207ec2f91871 0x18842f08335166a 0x4ae11989c68207)))))))) (q (q (q (q (q (q (w 0x57a000c0010f05 0x15ac0e141b790ae 0x1b5a0f5c5890b0e 0x27d40ae4297831a) (w 0x150422a80d28537 0x12342458a388547 0x2ddc3d742bd8002 0xc3641f87c70f2a)) (q (w 0x18644628bd101a5 0x89c4954317866a 0x115c26c422782c2 0x12ac2a288228637) (w 0x287439543218912 0x14aa193c7af04f6 0xfcc19089a51536 0x95c130865917d6))) (q (q (w 0x554438884704ba 0x202462080eb146a 0x1ebc39581911046 0x95e08583270dc6) (w 0x184c2de8a351011 0x1cac12b883f1876 0x4c43d7827b0e0e 0x95e085813b0286)) (q (w 0x98630686190499 0x95c3e3820f01fa 0x4c4383813b0e56 0x1e540a187af04f6) (w 0x3ac5748a3484af 0xa43ca880904f6 0x4ec395810b04ae 0x95e00181430f5e)))) (q (q (q (w 0x95422581e90b11 0x182c46c88ed10b2 0x19740f685710ae6 0x2c9c33186590cb6) (w 0x20b43ab82c50a8a 0x439580eb0912 0xc9e433854483d3 0xc3434d8547041d)) (q (w 0x198c31087950f8e 0x19c40fe430d8a8a 0xcbe43485868653 0x122418643379496) (w 0x5dc0bc88230906 0x208c2448c768673 0x1d8c41f81050906 0xce43958aff00e2))) (q (q (w 0x1afc3fc87af0e0e 0x92c1278c128673 0xbec44a836f0412 0x1f1c41180eb00e2) (w 0x60c0c2872b107e 0x1afc19c816d0a8e 0x1ebc12b882d0eae 0x82600087950ff2)) (q (w 0xc32125c70f0e0d 0x120c4118489031a 0x9d412b8209031e 0x2024143828b0182) (w 0x2e7c0828822831b 0x231432f868909b6 0x134415883cf0c12 0x1ebc2418489058a))))) (q (q (q (q (w 0x36437188090ff2 0x30413a82570f2a 0x6360c688090006 0x8262a38c09041d) (w 0x208c62081e916e9 0x1caa0f4c809095a 0xc34411424b8496 0x1ebc12584ad03d2)) (q (w 0x1cac07584830912 0xf020f4c8090f2a 0x82457f87c716da 0x7a441f85471812) (w 0xa4482872b01d6 0x9d43ca828718fa 0x1c00680151576 0x20240608257031a))) (q (q (w 0x14040f8833e831b 0x9740e6823d07be 0x7a417085a683d3 0x24cc50c8beb04ba) (w 0x6341428487002a 0x7c606082570356 0x55c19581050331 0x241455a89ab0102)) (q (w 0x3104346415797d6 0x894383814b1046 0xb044d184890006 0x167c0a5c83f1596) (w 0x1e544d1815705c2 0x95c4ed8529050a 0x1f1c003800d1576 0x54060818d03e2)))) (q (q (q (w 0x7fc55c814a82af 0x3040c6879502ae 0x52e49981f10f8e 0x95c060800d1662) (w 0x1cac48480c88183 0x55e2de8257002a 0x1aac22782371881 0x7c620c842508f2)) (q (w 0xf9a104c809002a 0x5a639581691212 0x208c26b827915bd 0x1cac32f85bd02d2) (w 0x8cc62042258912 0x8941b683730896 0x3ac0ab82091346 0xbc40ff80510e56))) (q (q (w 0xc12b80150446 0x30432487951012 0xdc221867b0183 0x268c41b83ad002a) (w 0xdcc0b48c40846f 0x16f400a844b046e 0x1e5439580eb0c92 0x2c4a0b4c9a31012)) (q (w 0x89211bc14b050a 0x544d1816906da 0x540f887951012 0x20243ca872b0c92) (w 0x55e3ca880902ae 0x5a605d89051541 0x304482857f16c9 0x5a44d18015000e)))))) (q (q (w 0x1a72060c25702ae 0x5a44d180c1046e 0x30612b800d02ae 0x13620abc4790191) (w 0x17432c88231882 0x8241f388d907d6 0xeb401b879506e6 0x2ec482872b084a)) (w 0x121412b801500d2 0x95c00a806902ae 0x2af 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(1,114),(2,16980123835),(4,98967590600839),(5,1139534415280079055),(7,810744151738220686),(9,98967590600851),(11,80273610948714),(12,14161666199),(15,7674737334260475486223),(19,1523798),(20,1425454),(22,1062220261596219708961398120503),(23,111612242813067),(24,16107700288),(26,13873086573688700862520),(27,116561924391106),(28,157786428858448),(29,139104395567159),(30,9298244508216112570520),(31,10588867995857488306198),(32,1139534415615557826),(35,567608602161276519391595796364699631829009),(36,539799892430658722247259652151),(37,1540278906014588953),(40,842267698989522990),(42,19109802615014329022975860717952450594),(43,4868332967906213989869155313713239),(45,8892339555959890501728),(46,1013426478418354370),(47,11745353782),(49,117269494288334069109948482),(50,1139543211574140983),(57,927828394320977935),(60,1582191371073917348503010435743750),(61,1085487920612253835),(63,522474735742189623),(65,1135012671697158205),(66,1013429226861772953),(69,1139532215182966941),(70,86748065148960638346387478),(74,123158255755360),(76,8892267506061762945166),(77,693273021356469244245145993233),(78,2066283061724846432270),(80,134702188298408),(82,2535548817783202240660741470543901),(83,86448526675474818955157523),(85,1396146124410445865),(86,282270278373146871828672757766),(87,2028471242300489109506482273075206),(88,927820691699654671),(91,559575497335009106739492765718),(94,65893393987035604224016527),(95,1777718),(96,129666149577226489970188400),(99,247607957310063223079140941863),(100,8080606260471344087182),(101,117570471193471488694116358),(104,104576695600647841765367834),(105,86),(106,3247018808625449869326),(108,1080947480969535511),(112,117570471175457090184601610),(114,26296534919090934823247901),(115,32040224014487368405155874),(120,98968060395688),(121,10604445847),(122,62568774146582232972910744),(123,9335038905077705801922),(124,9335038906177552965786),(125,123709756661965),(126,11584848044704326213661),(129,130872677081342682534764566),(130,1139534415481421978),(134,874021033058849703535061688342),(135,1085491219147604110),(140,25577393817150391245302906748612830453105021763590),(146,1825580289944514897476308764278790),(148,788217356501565579),(149,72846082653021656617386178),(150,8080606254972510920768),(163,986395533261389980),(164,981871590655615111),(165,73753330420049890103156848),(168,1085473625216540847),(169,132506252238926),(170,477898052143236709364611104790),(171,594277415331064773344324616207),(177,8892344074404938547394),(178,1135020366264770651),(179,1085481871889268911),(181,1017926777564422316),(198,73753330420038345231065200),(205,508960090045816887),(207,139103322202307),(208,123708010577950),(209,3837319131933054533654),(210,98967590600871),(211,7158178969948368552070),(212,873796743799586950),(213,227),(214,10604445719),(215,14905419600110310195234),(216,1085484072456282306),(217,873793445264703622),(218,873797843311214726),(219,2398328957551734112270),(221,65893319727128564973428758),(223,95667175546895),(224,810744701695393960),(225,33853797089752859659304994),(227,123709823778905),(229,1324083581899038726),(232,34759975013195857113899037),(234,1012672734756945604285275889698),(237,8892398120348642025670),(238,29233222134314316329596799643072931737703702249482),(239,869293696008708238),(240,8539203962907924415043914336632886),(242,76171219033841986648457388),(243,1139534415615623375),(244,68311946674609903971459241),(245,7626470771035233617323945839919138),(246,13023797680640209903647),(247,1080978822822953126),(250,1085495068646301872),(252,93702597957880921314410536),(254,1621357445551554600),(257,120408201593003),(258,95669055742090),(259,102266125508746),(260,56829365140391545649387089323807399967),(261,105562780409872),(263,8855301948774091194429),(264,175934544551991),(265,98967590625448),(267,1135020366264541245),(269,1080970023978008606),(270,10552249258074939187222),(271,138554371571901),(275,19647110851797799667941390),(280,8892285520462017511618),(281,1013431426891710658),(282,1085466478256726191),(283,594278020089122492437482332272),(284,1072108970797933207916078424086),(287,869298644482121896),(290,986374640459890742),(291,1080969473349263407),(292,1687599),(294,175926223011895),(296,1135039612819472587),(298,1396163716931960857),(299,1080984317495238768),(300,15237528551280588808214),(304,173177443942455),(307,67707889516591773727014967),(308,11843327641718031310870),(309,97023897920365115973492758),(310,76473450412170705508991157),(311,1008926169338945623),(312,4243188036150669918237),(313,1013416022721683479),(315,1085463728604979342),(319,1338782651207984607975840436797446),(320,8892267506061763010702),(321,11289920815357093109778),(323,12483723443),(324,12081062034),(326,4243161012350123982873),(327,1022573837773095336522956595222),(329,14020966716625669070901),(330,117277610869221904951296017),(331,927847635841826840),(332,8596745741634292351005),(333,2213875024314985824278),(334,15100796985),(336,13825998912),(337,563013182924005468),(338,544759813944144032382082695302),(339,15100780598),(341,1139542659738009772),(342,85766269509660),(343,4612203980218794696729),(348,113811266068615),(350,2515308503280075556285756197109812),(355,981897978934206557),(358,3579028674007124877329),(359,8892199941622327533721),(360,128104917188654),(361,594267439663483219696270639186),(362,123159127466071),(371,56523849896099208473297038),(384,132503030833198),(389,72846045642423973819949147),(391,237501491642424),(394,96218677239943),(395,2398328961401165758495),(397,1585320400987488281),(399,8265123215508995792923),(400,106394807259574085708808279),(403,157786428899415),(404,1837530227665338408),(407,170981843468344),(411,35062095787625176545771551),(418,12655029435651370524728),(427,14794739153262386675778),(428,138554640179401),(443,1044959371854135431),(445,1085491768836087977),(450,34155733486830477442940945),(455,117269494288329120636485649),(457,1013431425616298014),(459,4612203980767409692728),(461,1966134),(462,131955221282874),(465,120411087610010),(468,12765628834200420605963),(472,113263389532298),(473,119860459298954),(474,76171219011306944739016879),(480,2398346976348290105366),(484,71636935409357371346247702),(486,3579082731498452017178),(494,1085491768903196841),(497,8264704358201246007325),(502,131954281111616),(505,1080987069696835665),(509,13651113095329869389874),(512,1855545175393894417),(519,1135039612819579088),(526,981898531509198990),(528,2332724718724998253256490438705158),(536,67705675501939922743738394),(538,16617236399593237087901235419493253126),(540,936862535235526815),(546,96722330575308749361905720),(552,123314123386405015691821122),(553,15201202598601982222361),(560,932356186829086859),(563,15034163352),(564,4219253764885110406635521900691482),(571,12765664862997775466522),(573,34760196392146288641253398),(574,175934746214448),(575,10588822942266880737311),(589,123314123386407213708361757),(594,2515266406971510306941989988876316),(595,4612203982417817985053),(596,15570878630),(601,139104395944141),(604,8560307178080120127665),(607,98967590600758),(610,1139534415481479341),(612,9335137992516986142927),(616,4243142988607644950553),(622,103371201069098900751310918),(624,114363101405199),(626,1621353595046060072),(627,139104395690157),(642,105565598990393),(645,131957033337000),(653,4280162589091381567513),(654,113812742193227),(657,1085486271345270920),(660,131957301805243),(661,131957301805228),(669,1819515829223014446),(673,508960090112925752),(674,193520556802135),(675,1139531116342124698),(688,16107405340),(700,16913440985),(702,4612122915974116991005),(703,16443482301),(711,1425462),(716,3691241495),(724,14351864145614343323654),(725,10201784459),(726,14499438098204019736582),(728,14315123789751604543522),(730,14942159955973048975366),(731,15089733908562725388294),(732,15089887043596923011106),(733,3449143),(734,3514655),(735,3547451),(742,3449113),(743,3514649),(744,3547417),(745,2398342468350616248334),(751,8043708259925788049435),(752,3547423),(756,14499591248083033849922),(759,3186983),(763,96768164479022),(766,3186995),(768,16107913306),(769,2892087),(771,2066283061724846407694),(773,3547447),(774,3383611),(775,3416379),(778,1693417238075727897),(779,711649014735487006),(784,3547457),(785,3187015),(788,8043618172539943247899),(789,14942313105852063088706),(791,15052993570294320398402),(792,1080944184179867760),(794,7158129427602614665262),(797,96768433111086),(801,123158187999289),(803,34760196396652087829258262),(804,3514711),(806,3383643),(807,3394610782210705539094),(808,175926222856209),(809,96768432914478),(815,3514721),(818,102816082509963),(819,10603585566),(822,12618090910408166268950),(825,6530440166308080459798),(827,990912328639299788),(828,1441187618846343197),(829,1425515),(830,3416435),(831,3039519),(834,103366643761299),(835,3209985700644520189978),(838,522470889263661112),(839,175926222913561),(845,3579082729298489475127),(850,3383667),(853,12617969311018801094687),(859,5608458765685466849295),(865,963203791195364248658964037649),(868,4612154446121055748121),(874,1139544861244612796),(886,12618090910408166268998),(887,1687606),(892,522465391034163225),(894,8855419042361449373723),(903,4611951758295274070038),(910,927828394523099279),(921,4612203980767409700920),(923,80273610948662),(925,837768498281513018),(927,864771402066083904),(931,11843201539279130345503),(938,12618009843415447429145),(940,981899081869263046),(945,4611951758295274070030),(946,1441187618846277661),(950,1687747),(953,34759975017706601956188174),(954,1932106369059192849),(957,132502896591017),(958,3579078226249758760989),(964,113813010833550),(977,123157785288762),(989,7600923335263932358715),(1002,986375739837407374),(1005,1135039612819472588),(1023,1139540460647653546),(1024,12654984380961251581974),(1030,995409880751382726),(1033,12987435652987310841948),(1057,15201202598601915113497),(1058,113813011112078),(1059,3383583),(1060,2629919),(1061,284752808613717738307371589654),(1063,1080947480969617497),(1064,1080987066072694873),(1065,1288079525166702614),(1068,3449209),(1069,3088705),(1070,284752808613717738307371589657),(1071,126035128903319903525101618),(1072,8264979067335235330075),(1074,522470888995160120),(1079,594245071879327059109264850984),(1080,3579064711049407315990),(1083,8855419025868775497821),(1084,10551947485560669921311),(1085,8855301932278463569979),(1086,37783174906860530037088278),(1087,1585329197751664657),(1088,1288079525166702606),(1089,1013423728900579470),(1090,1396151622304153638),(1091,842268248410013742),(1092,1288059732078305294),(1095,1000285777286429109445917474850),(1096,8154325639884241059904),(1097,1013416029231218712),(1101,4612203985717024194620),(1102,1139513522008596634),(1107,554655171868777371645912743966),(1108,1585320401054588943),(1109,132505044336841),(1110,37783211917445566571151389),(1112,37783211917454912755327005),(1113,3579082731499056414794),(1114,93469629595694),(1121,14765744323),(1122,3383607),(1123,522465939649167416),(1127,2066283055127776673814),(1129,3449175),(1130,132505111371945),(1132,3383639),(1134,15033311328),(1138,15033114678),(1141,3210102802481504575502),(1142,3416445),(1143,932341891634380959),(1144,14315123807345938333762),(1145,262466865186225991416331452422),(1147,131955221053470),(1148,1139544862251253964),(1149,1139516821147631770),(1152,788217356300238987),(1154,932341340804694166),(1155,1085473625686343855),(1157,3416411),(1158,1085473625686343726),(1159,12765664863547799822362),(1162,522474737889902672),(1164,10604126238),(1165,16107421726),(1166,13825720350),(1167,1134992872366907451),(1169,442415),(1170,1134992875118403645),(1171,113262583087151),(1174,8265123215508995563547),(1177,1966254),(1178,123615100291544634567647238),(1179,15033172015),(1180,15033811040),(1181,1135030266030686301),(1182,1080944184179867755),(1184,114363101986951),(1185,12416557208),(1186,1441187618644942865),(1187,8892393620597305336007),(1189,103371201222221288081719318),(1191,4612208495362153349176),(1192,1966286),(1194,138554371571884),(1198,104576695600647841765384221),(1201,3579078226246335963158),(1202,1693416687716180024),(1203,37783175050993312446734358),(1204,9298167939323516395550),(1206,8855301915236033339451),(1207,9297870667657008095262),(1208,105560230273079),(1209,1134993975368638494),(1211,10201079865),(1214,1666400589322010674),(1215,12886147129),(1216,468422193693638681),(1217,837765749099577482),(1220,193520556761168),(1222,194070782345272),(1223,96216797241383),(1224,931024605536773599839077720086),(1225,105563719933982),(1228,2398346976349900914710),(1230,13825671192),(1232,139100838338653),(1233,990912328639144083),(1236,103915594293390),(1238,788221204657979531),(1239,837765749099683982),(1240,11585073225236054728730),(1241,16443400338),(1242,981886976972283931),(1243,123617277192009961460531234),(1246,132506722107441),(1248,10552375365460568563734),(1250,138552290484302),(1251,1085491220020134095),(1252,1585335794821423133),(1255,1139544860908855483),(1256,97318255845422),(1257,113809051148334),(1264,1693417237404647449),(1267,932356186829086879),(1269,34759975017706603835285526),(1270,29319808829440772280672285),(1272,1288077324264357913),(1273,1765453939715137542),(1275,3579060207452397232153),(1276,1441220604597829661),(1278,12618469225971206258775),(1280,3579064714900986707990),(1281,132502963167313),(1282,132505110650929),(1283,13873037025294894432305),(1284,113650834045464181847105561),(1286,3579064711049407315982),(1287,3579064710499651502097),(1288,1288061931101593622),(1290,114363102093451),(1291,3579082731499056414746),(1292,873804443132747949),(1294,247725469376659481),(1295,2066283061724846440470),(1296,3247018815222519611406),(1297,3247018808627060531226),(1300,1711436585595797564),(1302,864770300876505137),(1303,120960977592525),(1305,111830250518335616813850679),(1306,1288077325875011610),(1307,130307229155533),(1309,12618009843414642122777),(1311,1139531664017686696),(1313,16107814959),(1314,102816485294234),(1316,3357676757270472679438),(1317,11437373169657520209951),(1319,132505111175217),(1321,986394433817034909),(1323,193528073035864),(1326,1080950232500273168),(1327,8892393607395178717240),(1328,86446239810705904330072086),(1330,13893132430),(1332,3858185466848698294028083724668496889889505286),(1334,34760011924705548257411097),(1336,34758794281953104282992662),(1337,139104060408020),(1338,103375185250551454533009480),(1339,58639802126322834567553158),(1341,708174245141695362744783208470),(1344,13652184952592550150194),(1346,226511274123320),(1347,1085495067505336465),(1348,460548454589179168865973952534),(1349,1819479540909793286),(1351,1085495617328111758),(1354,102815746965650),(1355,16107815086),(1356,226503757856816),(1359,1585335794821455960),(1361,113260301246494),(1362,2398346977998698528794),(1363,986401578427760778),(1364,990912328773517516),(1366,3579064714901121007638),(1367,1441220604597854264),(1368,1441220604597854256),(1369,1139544860908806325),(1371,8043712770123626700938),(1372,139100771688618),(1374,932341891298746414),(1378,8892204445222357557421),(1380,986391685037899935),(1384,12953247889),(1386,7784917850759610228750),(1390,130304208887976),(1391,1288077325875011598),(1392,7158124910807975280774),(1393,113812541137055),(1395,8855419025868774957083),(1396,86742604520875811462660118),(1397,111829918476942290041921591),(1398,11437499272096421175334),(1399,1085473625619234989),(1403,120410080493714),(1406,7600896314770914394139),(1407,8855274911783164182555),(1408,131956429406304),(1409,3209985700644520189966),(1410,106394364519633739590410296),(1413,34760196392146838867107869),(1414,7158183480145401471146),(1416,810742502202261534),(1419,864790096045736000),(1423,986399381686542483),(1424,96768768565387),(1427,522470889263652920),(1429,1139544862250991788),(1430,67705675592014666150641694),(1431,8265123232005697019962),(1432,986403780940742794),(1435,8043708243427744768027),(1437,8892141388779454971934),(1438,837766299459616934),(1441,25233760344),(1442,8892267498365852704934),(1443,102264782659642),(1444,83568857112630),(1447,15033630809),(1448,927825092632322126),(1449,123155503726681),(1451,1139516820946280621),(1453,7121294485151041167390),(1454,128104850071694),(1462,131954281152569),(1465,7084265865370938335296),(1467,1441220604597854263),(1468,4612203985716755521565),(1470,1013412181410783290),(1476,8892272009660182266008),(1479,65893947393870761792094364),(1485,37783175023969513511264278),(1488,15237528568874854981654),(1489,106114617524393),(1490,66195846802871445708161179),(1491,11437499272096421175318),(1492,1139513522210095258),(1495,98967590600810),(1496,119852807479319),(1498,26296534905579585715617823),(1499,1597487),(1505,83566574952471),(1510,132504104607790),(1512,11437373169657520111647),(1513,132505111232681),(1514,13872419971122982297655),(1517,113254932684857),(1518,810742502201499705),(1519,93469830922286),(1523,123315045737123898500644930),(1526,102816485187731),(1528,1135039612819316912),(1529,1751925546499235846),(1530,1135026959979126877),(1531,1013423176526970904),(1532,932347389192257671),(1537,106113140604956),(1539,1288061931101593614),(1546,1966127),(1549,138554639777961),(1550,138554639917225),(1551,10200932376),(1552,8855328947281171587153),(1554,76473450407667105881620661),(1559,10201415769),(1560,106114751733806),(1566,15034073184),(1568,131956428636249),(1570,981871590654828571),(1574,34760196392146838866862102),(1575,7637740263871517638790),(1576,87421711368216),(1577,113262583201849),(1578,76473450416684750496833712),(1581,9298023790046486437952),(1582,4612203985717024186428),(1587,8855279415932480438384),(1589,12482895930),(1590,13825949754),(1591,83569997717559),(1592,8892267494516890919078),(1594,14631419994),(1596,16913121404),(1597,131956026753114),(1600,16107651130),(1605,510089330454440614311525269518),(1606,1292580927314640918),(1607,7600770169994171793422),(1613,34759827313132582266462237),(1614,34759827313132582266462234),(1615,1400667868462891030),(1616,132503030800430),(1619,864774697177841687),(1620,9335065931623943487692),(1621,139104395993293),(1622,1013423176392753176),(1625,14161445043),(1626,113811198918791)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577892 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8241f0805d1881 0x28842ee836d11a6 0x1e540758adf11d6 0x54482872b02ae) (w 0x109405d841904ae 0x187a05dc9331012 0xcf415441578182 0xccc3e3833b03be)) (q (w 0x8ec2af82410aca 0x5a616c81f30a2a 0x28ec18d836d1841 0x35c1078ad114f6) (w 0x25b441f41df9012 0x5a40ef854702e2 0x197c307867d0c32 0x181446285bd0c92))) (q (q (w 0x1b8c0e282b50c12 0x2cc07780b91306 0x34482808f01ae 0x24cc12b80bb106e) (w 0x2ce00187af04f6 0x20fc3e38b6d10f9 0xc06b87af0a8e 0x21f20b4c2570176)) (q (w 0xa7c14341df81b6 0xafc0ef418d831a 0x5a406180cf0dc6 0x1cac3d780030f8e) (w 0x151c41f818d0166 0x3fa0b4c2570176 0x18242e7818b10a2 0x5a43d78003174e)))) (q (q (q (w 0x33c37180db018a 0x95c05d818d0186 0x1b8c16280b30e56 0x2ec12b80c3019e) (w 0x60c07940c3831a 0x30e05981690186 0x20fc32c83210905 0x3ac51a870f108e)) (q (w 0x1c1c3d7827b1012 0x2cc39580c315fe 0x1e5400182570176 0x15fc0f480a08167) (w 0x121c4d181ab0296 0x5450c82570176 0x1a8451440158166 0x268c24480030182))) (q (q (w 0x23ec41f82f30176 0x2cc12b801505d6 0x2cc0ab8330802b 0xbcc5b680150f8e) (w 0x54059825705d6 0x2ec05989a3046e 0x2864a880159266 0x1512059c2690cf1)) (q (w 0x5e40b6882310ee 0x208a05dc8090142 0x5e462040c182f2 0x196446c80030cda) (w 0x202405088170176 0x21dc62080548177 0x1d5c0bc816d1046 0x28440b88090796))))) (q (q (q (q (w 0xc01485370002 0x114437640c3952e 0x45c1e983a10b6e 0x193420f890f08e2) (w 0x135c32c800311b2 0x1c1c41183f310ee 0x5d43fc816d02f2 0x2ec07680c3120a)) (q (w 0x20b43ab80a31012 0x1e5407780a1102e 0x21dc06040bb8002 0x30605d81270142) (w 0x319c3e3820f0d35 0x49c4048795000e 0x2ec06081791046 0x36423d40bb82ee))) (q (q (w 0x1334371816f07e6 0x26c19a40c19012 0x192c15f86210ba2 0x5c4336847b0f8e) (w 0x205c48280d70f2a 0x49c05d86e30142 0x192c310868e8137 0xfdc1c7862314ea)) (q (w 0x1f1c12382cd0002 0x19ec02a848b0436 0x1d5c35f809b0052 0x107c371815b105a) (w 0x3041e58809109e 0x28440b80bb0006 0x251204dc16f0002 0x5cc41140c1857e)))) (q (q (q (w 0x214402b409b8136 0x202405d817d0187 0x31604d80a10006 0x2ec05080c31011) (w 0x3be15f80b28187 0x1e54077817f0f8d 0x26c0bf80c281e7 0x2e8430c41178006)) (q (w 0xb9a093c0290182 0x23c05c805103fe 0x49c1118951120a 0x3cc3d781170f8e) (w 0x2ec371879501b2 0x1c1c05088171012 0x26c06280c30d7e 0x37c07940b98006))) (q (q (w 0x2e463387af0f2a 0x202404d87070186 0xc05d86e3000e 0x2e615f86788137) (w 0x2ee126884915bd 0x14a2061c67d15d5 0x130418c85a3146e 0x1ebc37e8a70818b)) (q (w 0x17842e881dc81e7 0x1dcc325806b0c42 0x2e6a08bc0010cda 0x2f0c0c587c7057e) (w 0x26c39580030f2a 0x61437180a1102e 0x31441f41279012 0x202408b8127089e)))))) (q (q (q (q (q (w 0x1f1c35f82bf01e6 0x1b8c5e1818b0312 0x1d5c0018795030a 0x1cac0508817105a) (w 0x144c29d40c58136 0x159447c411787a6 0x24411181170aba 0x1fe41fe840b07d2)) (q (w 0xe041e984e30c56 0x12541cf844f06da 0x113441f84890926 0x34448784770cda) (w 0x20b40068007083e 0x19f44858707102e 0x5742ee88d30bb6 0x1cac05080c515ce))) (q (q (w 0x1b8a003c0010136 0x1c40440918322 0x1c0758808800f 0x1e54003c09b0e56) (w 0xa4415e40c58006 0x19642c384d5153e 0x1774423837f10b2 0x28d451188710d0e)) (q (w 0xe1c15e411781d6 0x162426a8a9f0522 0x211c42c86590b0e 0x5744388a1f0bba) (w 0x52e00085b4824f 0xd5a0abc0010949 0x431541698002 0x5d600088f082df)))) (q (q (q (w 0x17a20c6c0010c5d 0x42d441df8002 0x7c600085ac83d3 0x24d202ac00100a9) (w 0x45f341f38002 0x29600080a48413 0x32a070c00101c1 0x406340cb8002)) (q (w 0x83e000849a818f 0x2b2092c0010249 0x421a40ad8002 0x77600081dc8437) (w 0x1e2112c00108a1 0x413f40798002 0x91e00086c2846f 0x462031c00100c5))) (q (q (w 0x56c31440018002 0x13fc4d680c88233 0xebc04384610022 0x3ac6468a34810f) (w 0x95e4c988a68497 0x97648d80eb0735 0x1e4c3e28b770f59 0x6fc3b142699076)) (q (w 0x1eb4394870504f6 0x9e633d883b0f26 0x182c19882b10f01 0x9fe226864b0c42) (w 0xa1e1d7800d15ed 0x4fc04386670051 0x92c2c7429f850e 0x21c00880f70832))))) (q (q (q (q (w 0xfa41b688450216 0x1641d780d3053e 0x1ec13c4011850e 0x4d404380111266) (w 0xa1c001813f028a 0x16616280008023 0x259413e81e902e9 0xb044c8407b8562)) (q (w 0x3de0ae891c810f 0xb6a03ec07d04ed 0x3ca029c2d900a6 0x9a079c2bf01b6) (w 0x1ebc09ac27b0d0e 0x6c092413f8dfa 0x9de0268101014e 0xe2400d848d0435))) (q (q (w 0x40407f84d509b2 0x13430485cf0cbe 0x36c04e82b1143e 0x6c09080008437) (w 0x57444484d509b2 0x173c2de865f0202 0x156c50b401b81b6 0x5a41418121091a)) (q (w 0x171c2e485fd03d2 0x740548437019a 0xa4408080ff071a 0xe1c03d80ac8153) (w 0x13640908023091a 0x198c0ae888909aa 0x2a42e585d1108e 0x18542c482b30522)))) (q (q (q (w 0x86c00d86910c12 0x1b5a03dc45f01b6 0x23bc37d40a9858a 0x1f8a056c67b0a6a) (w 0x24f400b40cd82a6 0x9e61938a3482d3 0x33629785350199 0x51a01cc03915bd)) (q (w 0xb7a0a3c8c3096e 0x287213ec885131e 0x9844d8428384f6 0x386070806284c3) (w 0x9b2143c24d0541 0xa46192808b8116 0xa7e3de81230f35 0x2ae05580e70abd))) (q (q (w 0x18c2073c9830051 0x99401442bd800e 0xb3622a880684cb 0x300a16cc30b0051) (w 0x258c60140a5814a 0x1e4c40380eb102a 0x201c22a81770e52 0x11541e4852a85b7)) (q (w 0x168c0148b57120e 0xb7c15a82f30456 0xadc30785bb1362 0x28d434385db0bba) (w 0x5dc394880701d6 0xb6c3c987ad04f6 0xb9c0888c0285cf 0xb9e3d681770e52))))))) (q (q (q (q (q (q (w 0x12dc38283271421 0x201c07582e70912 0x1eb416d81770e52 0xdb442542e78f26) (w 0xc2e1f584cf07ce 0x13641bf8025015d 0x134075884b0d56 0x197c32486871606)) (q (w 0xc3613d8a4b0c12 0x1d4c0bb80a50e51 0x1e4c3d6827b1052 0x1362052c2e71076) (w 0x824112844b06fe 0x27243824225893a 0x28d442386590306 0x5dc3948793100e))) (q (q (w 0xb9e05280051076 0x231456f80230569 0x2c9a18cc0eb108e 0x20ec40382b70ace) (w 0x80a190c0a5000a 0xbb441b8aef120e 0x115444d82f30546 0x1441d82db100e)) (q (w 0xc84173810b014a 0x80c2508c028407 0xc05280051076 0x29422f86e0814b) (w 0x2c840178af68407 0x34298883704c6 0xc6a006c0110fee 0xa0c394402f8cbe)))) (q (q (q (w 0x268c085813b0f5a 0x2e9c3d6413b8906 0x192c41d89cf0c16 0x1be43aa82af0aca) (w 0x29437080df058a 0x22439442a38f26 0x42c3d689af0506 0x50405b87288113)) (q (w 0x42c00b81cf0112 0xa8c20c84830276 0x201c06f82c5001a 0x1b8410180030356) (w 0x2c9a006c793014a 0x3424484d5021a 0x37c16282030006 0x1e4c05286e1100e))) (q (q (w 0xf3c1e880d4801b 0x95200bc1ed0636 0xb1c0e284d50c06 0x1401d8171167a) (w 0x140c364408984c6 0xb14044883b007a 0x5c39483cb102a 0x201c0068531106e)) (q (w 0x5e3c980a50dc2 0x279c2d580611201 0x2fcc0314061956e 0x16241c4801d03c6) (w 0x1a2408082550a8a 0x23642e8860b0cb2 0x37c0258a010c96 0x48c08b4063858a))))) (q (q (q (q (w 0x6c03d8609174e 0xdb4030872913da 0x20a43a982c500c6 0x37c00688150446) (w 0x1e4c05286e1100e 0x13345a980170fee 0x9ec093400d814a 0x36c03d821b0246)) (q (w 0x20a43a981710e52 0x1b8422f8793058a 0x55a00bc705014a 0x10cc1c383b70b1a) (w 0x196430a858909aa 0x1774423829b10b2 0x287c467815d018e 0x36c22f82c510e2))) (q (q (w 0x1860c3821c8037 0x136426a801d0001 0x16ec32c81010566 0xb142ee88470b9a) (w 0x6c08f806108be 0x3401488290ea6 0x1ca406d80170e0a 0x6e05286e10f26)) (q (w 0x173c2de80a70249 0x274304804d00ea 0x294c13a8a1d0562 0x1ca406d801b0f5a) (w 0xb1400680290ea6 0x294370845f0f26 0x5c400b88150e0a 0x37c403400d8e0a)))) (q (q (q (w 0x5e05286e10f26 0x1a3432c828f100d 0x5c22f82c509aa 0xc3c980a50dc2) (w 0x5340a789b08037 0x18142e7860f01fe 0x1eb2026cba70c12 0x128441d804d000a)) (q (w 0x3400b80030036 0x29437082c508be 0x8442d0400d8f26 0x198c2b28621002f) (w 0x281200dc4d910ca 0x136423e858907d6 0x231432f86190d12 0x150c41b8ba70c12))) (q (q (w 0x11f2026c00d0f8a 0x3430c8689140e 0x97c272802880c3 0x7640fe406383a6) (w 0x2ebc55987ad15da 0xec337855900c6 0xfac1db883b02de 0x15942b38503070e)) (q (w 0x161c2c4896509b2 0x187c46288590cbe 0x122441486190c3a 0x343e28543106e) (w 0x197c52b806080c7 0x1562030c609118a 0x6c13683eb0a0e 0x1f142a188370fbe)))))) (q (q (q (q (q (w 0x121203ac241001a 0xfac52f89550786 0x9a42b3813710ca 0x1d441d8bf5124a) (w 0x150c41b8489037a 0x11f43e2824d05e6 0xbba03ac00d00c6 0x297c0558add04ea)) (q (w 0x1a241f580290d4a 0x4dc2c38865158a 0x249413485670606 0x2ebc01d883b17ea) (w 0xbcc3ef88290ea6 0x18c23e824d041a 0x1f142a1883700c2 0x11f2030c075001a))) (q (q (w 0x20ea03ac00d149e 0xfac43285670036 0x20dc244806100ea 0x343e280630a86) (w 0x18e13d82b480c3 0xa203aca190051 0x19fc519408983fe 0x1ce403d409d90f2)) (q (w 0x11bc09184eb0376 0x191c626828d0346 0xedc186407b883e 0x182432f802d0636) (w 0x20443c587a5174e 0x19b203dc07b0e96 0x9dc56f40a59002 0xbc30440a7946a)))) (q (q (q (w 0xbe42e8ba7079e 0xacc26a801d00b1 0x174430586590202 0x27dc32588d9023e) (w 0x135200eca3b1446 0x196407f8277029a 0x192c46c85e10ba2 0x28ec51180d5003a)) (q (w 0x3114146401d858a 0xa9c3c587130efe 0x7b4454816080b3 0x21c224403f807e) (w 0x21e42c85bb11a6 0x2ae3d289670f65 0xafc4f8812103b9 0x1ea431085e10ba2))) (q (q (w 0x192c3bf879b0e72 0x2de06e866d13d6 0x173c2de861903b9 0x287c30488c5023e) (w 0x1e9415f827b174e 0x1d2c40887bd0f16 0x1c4a05bc0dd016e 0x2ac3d340c79512)) (q (w 0x72c0a585f281ab 0x3760c086f081b7 0x1e207fc861101d 0x47c19a8989012e) (w 0x187432e80250236 0x323c043884b143e 0x3ac01f874318a6 0x35201fc27b01a6))))) (q (q (q (q (w 0x21c4a540978f46 0x66c40b40d591a6 0x18e07580628203 0x1c5c4c985430e55) (w 0x45e07589ea821b 0x1bc2092c1f113e5 0xbec2538261054e 0x4ee0c186f0824f)) (q (w 0x1e2c37f82c101c9 0x506133877e81cb 0x53641f852f1075 0x1c5c17c849104ad) (w 0x11fc56f414f8e46 0x6ee0f4829482bb 0x1820dec2f904c1 0x1bbc1e682c1059a))) (q (q (w 0x48c29a83cb187a 0x72e63583cb0542 0x1240eec1850dc1 0xf2c37789710506) (w 0x72c63581230a6a 0x2ec45d341cb8006 0x31d20f1c619118a 0xf820e5c3cb0396)) (q (w 0xe7c1f588d313fa 0x22045248a0d0bba 0x4d20f6c41f0246 0x1e842ef878718a6) (w 0x270209ac1cb02b6 0x26f419a41f1830a 0x68c30e83eb0a06 0x1e9c3d18087155a)))) (q (q (q (w 0x1b3a0d1c02701d6 0x21c05b85dd03e2 0x68c204800b089e 0x1414013841f01d6) (w 0x2de09a879b0efe 0x115413d82c10861 0x11a41f341a391ca 0x194417b888e83e3)) (q (w 0x18840f4814b052a 0x2624357866300d6 0x1a40f883eb081a 0x1cd407180e903da) (w 0x45c4f5878d0f1e 0x107c091815b0346 0x7fe22a811683fb 0x80e0fe87810f7e))) (q (q (w 0x2c2278117017d 0x2dc01382030812 0x9843c340b7826a 0x1e842ef87fd05f6) (w 0x25a09ac15b0f72 0x22c436786f3030a 0x9c20f851b01d6 0x1e6c3bf87b30ace)) (q (w 0xb043434097816e 0x7f4093879904f6 0x1f2a093c41f0246 0x9c0938781013a) (w 0x72c05b8135012e 0x2764068758812f 0xa05bc25f17a5 0x23640254097812e)))))))) (q (q (q (q (q (q (q (w 0x2ac442d8582824f 0x155c2a882410a06 0x28142c141358ace 0x1a7c31088591562) (w 0x4d428c85910d46 0x7aa09ac56705f6 0x9bc5ea8989070e 0x7ae160874b101e)) (q (w 0x10240c288430db5 0x93419a82f703d6 0x231432f86190d12 0x9c0728a4b0c12) (w 0xb040e587ef0a7a 0x1e943c5827b0f7a 0x21ba04bc003012e 0x283c0db845d049e))) (q (q (w 0x122c2468a5d00e2 0x21ec17b82f5079a 0x2db407982610dc6 0x14c404b81230f2a) (w 0xe1403580e080e3 0x60435a8253036e 0x287c36b87bb08ba 0x9ec14182610a86)) (q (w 0x1fcc3a1878718a6 0xe7409180710ff2 0x31ec04b8b01012e 0x61443d4071812e) (w 0x1e5407982610dc6 0x25c038839d0246 0x32b43dd40e18a62 0x3843c382610506)))) (q (q (q (w 0x1c404b839d0246 0x9a038c09718f6 0x2db409f40e188aa 0x1e9a079c0970f2a) (w 0x4fe3d185050a86 0x38c246864d14d1 0x15432c806d00d6 0x23944c481ed13d6)) (q (w 0x82c39a83f9004e 0x48c1e582c10c86 0x66c01341cb827e 0x7b635786bb03d7) (w 0x68c075887f0f19 0x211c32f8853004e 0x94c19a86190c3e 0x48c0ad81cb03da))) (q (q (w 0x1df406e41cb827e 0x190c01388e5083e 0x1e3206ec2c112ee 0x9c0d181170a86) (w 0x4fc09181cb01ba 0x1c40ad80f30a5e 0x203c0f5878a81bb 0x37604b80dd102e)) (q (w 0x113401584590249 0x2f443558121023a 0x9c20f8a3501d6 0x186442388c511b2) (w 0x1ce41e58253066a 0x92c0c48118823b 0xf9c1b68027083e 0x474358840b0102))))) (q (q (q (q (w 0x1dfc28285330052 0x47603880dd01e6 0x11dc24a80e311e5 0x211c326804710a6) (w 0x1b403586190c36 0x9c17c85d30eca 0x1cd415382530de2 0x48c1e582c10416)) (q (w 0x23ca090c52f0a66 0x19340238477092a 0x1ac30c861b01c6 0x174c19a83c100da) (w 0x1abc378825305f2 0x32740918735054e 0x14cc2978121004e 0x2d22023c1230796))) (q (q (w 0x107c0f8824b031e 0x204441802706da 0x11c20585330052 0x1c4079811d0246) (w 0x78c19a404781ba 0x1ae3c5881704a6 0x1ae4013818901c9 0x1e943c582c100d6)) (q (w 0x11e04b80dd008e 0x30a035c1ff004d 0x21e434385db0b02 0x1b613d8027022e) (w 0x1e6c14f87bd0f02 0x2372023c003008e 0x1a6c3cc40718336 0x21f204bc4551136)))) (q (q (q (w 0x37641380c381d6 0x1c2a072c0eb010d 0x30e37882ad0186 0x12b4448870f0de9) (w 0xfa079c4cd08da 0x1bbc61e824905aa 0xfe636815b004e 0xa8208ec5450f4d)) (q (w 0x12e42ac403f807e 0x6c401b80f90a0e 0x3e60988547084a 0x4742c382f31341) (w 0x187432e8693049a 0x9c07580e50472 0x1e8c0088065040e 0x2f440ea8224823b))) (q (q (w 0x197c19a802701d6 0x1a441a286210c16 0x1ccc2c3868d0d26 0x19ec08e87b30ace) (w 0x1eb43d1877f0a0a 0xfc3d487390f4e 0x32d439b411d808e 0x139c378820701f2)) (q (w 0x440d582f305f2 0x8460341218966 0x211c0d7814b1422 0x2a9430c81f703f6) (w 0x9b2010c1110666 0x141c5ee8037054a 0x2dc2ab85590a4e 0x15144c4848907d6)))))) (q (q (q (q (q (w 0x6ec03c40b78022 0x301c16e80e9009e 0x18842f085bf1422 0x8412080b70cc6) (w 0x28c07c86f10222 0xb2c00883cb0e6e 0xb0439a878f0592 0x14dc33d812117f2)) (q (w 0x190c1608793017e 0xfc08e80270022 0x12cc0ad81470356 0x3ac0264021808e) (w 0x13e410879308aa 0x3f4319855b14e9 0xe1c1db815703be 0x197c2c485451312))) (q (q (w 0x15a430688d910b2 0x231c30c861d0c3e 0x11b43c781210662 0x56c0a3858b0796) (w 0x262205bc02708aa 0x197403485450616 0x9ec07580e51606 0x9c22a80b701fb)) (q (w 0x18644d98016816f 0x231425b80f90a8e 0x10c452587010216 0x56c3c6827b1936) (w 0x5c05b867a802f 0x51c2598021009e 0x11c08e802702b6 0xf9a00bc1ab007e)))) (q (q (q (w 0x42401b8069072a 0x106400c84251442 0xe0c0f040198906 0x262450089150cba) (w 0x1e1429e801907d6 0x9142448567017e 0x1bc40088737019e 0x306a00cc45516f2)) (q (w 0x4d4202804504be 0x6406b81090302 0x2fc0088737019e 0x2de437882fb012e) (w 0x2fe451784550f32 0x19ec17d80970912 0x190c16087930f32 0x9c00882b712ee))) (q (q (w 0x5c01f8047023a 0xe5c07e87988033 0x3743c6402188aa 0x9c00b80190042) (w 0x18c200bc03f023a 0xb04027852f002a 0x3204499802717f2 0xfc00880170736)) (q (w 0x16e41074017808e 0x19644d8854505fa 0x176c423837f0c1e 0x326c5088a2310e2) (w 0x6607584550222 0x32a010c4b301f1 0x135413c86590632 0xf6c2ab404584f6))))) (q (q (q (q (w 0x96c1108481011a 0x1acc0338425048e 0x5641be8181006e 0x16c402284890412) (w 0x4417982ff0b72 0x4c407584550f6e 0x1bd406782bb0586 0x11639e87c10032)) (q (w 0x47c01283870841 0x2b7c4c486ab0896 0x191424e8583146a 0x226c34585db0cb6) (w 0x3ac22a827b10be 0x1a456a404f8ace 0x8c41f2848106da 0xd941d683ff096a))) (q (q (w 0x19c022897e80cf 0x1f0400c86f50262 0xcdc3db87810e7a 0x843e58567009e) (w 0x9c22a80190dea 0x9ec33d8bf90e7e 0xfc00881ab0f02 0x1f0439e87b7008e)) (q (w 0x5c3df87c50f36 0xc00b87c507da 0x660c48704802f 0x12ac1ac876d0465) (w 0x9fa01fc017008e 0x2ec0758afd07ae 0x1bbc13d82c104c2 0x10f436a82f318da)))) (q (q (q (w 0x19dc55480270832 0x5c023815b0966 0x217c3824045807e 0x9842b3861b0222) (w 0x1bbc63c827b049a 0x116022808318da 0x2aa2027c26b0661 0x12cc36a8677087a)) (q (w 0x31b443e8c78816f 0x2f0c02782f3016e 0x114153818512fe 0x254401f8017008e) (w 0x282201fc2a10006 0x19ec30e82390d26 0x1163d686cf01ca 0x2de42584e11605))) (q (q (w 0x25fc5e1804504f6 0x13140428027040e 0x12cc26480bf089e 0x67c01f80110812) (w 0x3204022c017008e 0x1864516847c8197 0x1584462852f0312 0x2fe464d8ba7057a)) (q (w 0xe6c07589330582 0x4402280270196 0xc00b8047007e 0x1b3c2e880a6808b) (w 0x3ac0c286930bba 0x20c183858701ca 0x1ecc3998567004e 0x113c23687390a0a))))))) (q (q (q (q (q (q (w 0xd6411989c7017e 0xf2c0a98047008a 0x2662053c017007e 0x288a065c97f1786) (w 0xf84061836d0222 0x32c04283ad004e 0x9ec22784090106 0x8cc4e380bf014e)) (q (w 0x54c023804506b2 0x30e00b803f0796 0x21f446284530dcd 0x6144bf8bc30562) (w 0x2fc053827b0186 0xd6411989c7089e 0x5c023840902a6 0x29e022803f0796))) (q (q (w 0x29c64040c38736 0xb0443e814c8197 0x9c06180eb0196 0x1160018045014e) (w 0x9c4bf8bc3016d 0x12cc264844f010a 0x9ec3db803f0812 0x5c02287810f36)) (q (w 0x1143e283ed008e 0x19c1d18036814f 0x4c41f68359138e 0x3ac079870f0dea) (w 0xa45fc873f004e 0x9ec05387cb0a6e 0x11c01f8011002e 0x1e043e2879b0f6e)))) (q (q (q (w 0x5d200bc003008a 0x183413e40378bde 0x71c09a403f918a 0x11e0f9818c808b) (w 0x36a033c18b0231 0x2bf2053c1d7033a 0x25401440b78316 0x46c05382b48187)) (q (w 0x1ada053c27b174e 0x6b2065c1930322 0x58460380cf8276 0xfac0b340db82b6) (w 0x36c423865909b2 0x1e4c1cd867b04c6 0x263206dc4cd11ca 0x241c4c48503056e))) (q (q (w 0x86410a83eb0aa6 0x98c11d8281040e 0x1a43c9839b0cf6 0x9c00888e501b6) (w 0x5bc54540db899a 0x106c1bf802b076e 0x2d0c22584d909aa 0x14dc22a802b9442)) (q (w 0x18c0eb8027001a 0x21642dd88d30cb2 0x2b7c58185dd108e 0x36c13d802701d6) (w 0xfac32f898881bb 0x18c13182810c12 0x260c57081c5002a 0x3433d852f17f2))))) (q (q (q (q (w 0x3740348a650022 0x4aa00ac02701b6 0x2fc1cd84c906b2 0x24e206dc78d0f0a) (w 0x10245a24095812a 0x19ec2978bf9057a 0x714008819118de 0x17742dd806301bb)) (q (w 0x36c13d8adf1606 0x3ce00a8095004e 0x6633d8019037d 0xf9c204818b0ac1) (w 0x1824324844b06da 0x644c181c500c6 0x36c07580111422 0x2e9a00cc069012a))) (q (q (w 0x17742dd806301ba 0x9c06d80eb0032 0x660798015012a 0x16f4508845b0d89) (w 0x260c0e280630c12 0x32c0c880290316 0x25407980690032 0x5406d80eb0022)) (q (w 0x160a00ac003004e 0x71428182b50ab6 0x26241f58c710ab2 0x211c42c85bb0cb2) (w 0x3ac56f8a210bba 0x159c48a401988aa 0x1942a987b30a06 0x264103821907d6)))) (q (q (q (w 0x6403489830476 0x98c3bf801108aa 0x1963d6867b1902 0x140c0e289810d9d) (w 0x10240fa8c710322 0x19ec13180650f4e 0x9c3bf87ad1902 0x136200ac0150006)) (q (w 0x173c32f88130002 0x743048025030e 0x71436b80a9056a 0x1d0c57e823d0306) (w 0x6429a80690fe6 0x9ec0ad800d08aa 0x3ac1318155023e 0x254437782490052))) (q (q (w 0x644449400198da 0x2da00ec2c50033 0x62032c84b07ae 0x74581806508b6) (w 0x5540888001012a 0x9ec075802904c6 0x254463686ef0492 0x600a846d02b6)) (q (w 0xdfc1db804705bd 0x13642a2822b0392 0x234c32c80630896 0x211c20d860f0b76) (w 0x2b7c51085db0bba 0x5622a827b01d6 0x196403181d70055 0x211c42c85bb11a6)))))) (q (q (q (q (q (w 0x3ac56f86070bba 0x1dd4304401984f6 0x46c08f80a700f2 0x9464f82b4803b) (w 0x401340238046 0x156c42c89e08003 0x2b7c51086070bba 0xa012c2c501d6)) (q (w 0x1df406740018002 0x1e2c20f89eb0057 0x11e266815b11ca 0x28d2031c1ff102d) (w 0x8c3a5808d003a 0xf2c00c811700d2 0x14cc22a827b01d6 0x4013804700c6))) (q (q (w 0x236420086b08033 0x50420f86ab030e 0x1e94266815b004e 0x643d187af0efe) (w 0x6600184cd0002 0x1e2c063841f0055 0x13340ad877f11ca 0xb1403d401d804e)) (q (w 0x48c22a81830db6 0x133413181550232 0xdb426e402381d6 0x1824206864907ce) (w 0x8b403782b50d72 0x1d2c408801500d2 0x9ec075815b022e 0x74011802908aa)))) (q (q (q (w 0x5601380010032 0xf9c39d837304d9 0x196426c83eb11aa 0x288446c848900d2) (w 0x19b432383230076 0x1e8c0a080ab083e 0x3ac00a879f0f4a 0x40ad8027003a)) (q (w 0x560018019099a 0x177c3d08ae914c1 0x1fba00cc15b0a72 0x14e43d0878700d6) (w 0x7600a80010052 0x31ec3778117004d 0xe740708001002a 0xc74167402b802a))) (q (q (w 0x1bbc0118026808f 0x740158001002a 0x56001801518da 0x1bf43d782830121) (w 0x5400088230f2a 0x1b3200ec0290a66 0x9c244819114da 0x1e343c589b5138e)) (q (w 0x64460f4023817e 0x205413d8123143a 0x19ec01489390f5a 0x54000801d0046) (w 0x644366401d8006 0x1e3401380590047 0x166091806c8057 0x5401586011902))))) (q (q (q (q (w 0xa32031c00102b6 0x9c0c886cf00ce 0x3fa032c7a50f4e 0x3ac0aa81190316) (w 0x400a802b004e 0x74031826302b6 0xc00a800100ca 0x1e3402c880e803b)) (q (w 0x8a00ac0150002 0x1e2c4da8027051a 0x62011c0150002 0x9cc0aa401984e6) (w 0x48c00c802904c6 0x54011827b18ea 0x31b4031801d0002 0x2082000c003003a))) (q (q (w 0x204140400d801a 0x16c3914015881a 0x15c01340198002 0x448d401d90a2) (w 0xae5fc86308047 0x26c01580110039 0x5dc00689330a5e 0x23da00ec02302e2)) (q (w 0x185202bc01d0002 0x1b5c05480df051e 0x364162802e80b3 0x216402c85310dc6) (w 0x2d3c26c86590cba 0xfcc0bb839d004e 0x2c0400e805702f6 0xa0200ec003003a)))) (q (q (q (w 0x22a013c263011e 0x69402184670a46 0x98c15c8b3d039a 0x61c191867b123a) (w 0x438d800d0306 0x65a017c01d0076 0x540e681a5008e 0x19ec48e8263167a)) (q (w 0xec0068001005e 0x280c26c402f803a 0x1824305865f061e 0x3d46368b5115da) (w 0x69418e8907056e 0x98c59e81c5039a 0x5dc00185350cf6 0x7401d800d005e))) (q (q (w 0x1ba45bc8002805f 0x250c27d8b3c8087 0x60c5ad803d067e 0x1cbc60e80e10086) (w 0x741318715005e 0x10e000800d0cf6 0x23c0138a8f0079 0x3433d8177005e)) (q (w 0xa62013c01d0086 0x31e45a8803d0152 0x14d433d80270df6 0xbc021817702e2) (w 0x7400c801d001a 0x760e780288033 0xa2013c2230409 0x23c014402f8402))))))))) (q (q (q (q (q (q (q (q (w 0x10e0e68028807b 0xa2023c22f0051 0x2a3c01440579352 0x16e570802880b3) (w 0xa2031c6650051 0x2c34014406595c6 0x1ae59d802880cf 0xa2036c1c10051)) (q (w 0x10e40144079920a 0x2065ae802880f7 0xa2045cba50051 0x29dc014408d82a2) (w 0x2466388028811f 0xa2007c00f0051 0x17c0144095859e 0x2661bd802880bf))) (q (q (w 0xa2053c3b50051 0x32d401440a98ef6 0x2de09680288157 0xa2063c2350051) (w 0x8fc01440cb87ba 0x36e1408028819f 0xa206ec1a70051 0xc5401440f382d6)) (q (w 0x3e6627802881eb 0xa207ec1290051 0x40c01440ff967a 0x4265d180288207) (w 0xa203ec07d0051 0xac0144015802a 0x4465fc80288057 0x161a014c03f0051)))) (q (q (q (w 0x643c9403f8d26 0x1c4c29b805e822f 0x6608b80190002 0x8e00c817f0045) (w 0x71436389810e3d 0x156404885030322 0x247429b8409179a 0x8c00c80010e52)) (q (w 0x640d0801902fe 0x42c03c40018002 0x2e9c014801981ae 0x2cc00c82608047) (w 0x66160870b123e 0xa627784e90abd 0x1a403cc36d0a39 0x19340b0844d08e2))) (q (q (w 0x198c32c85e111b2 0x329c22b86468123 0x35e37a816d0da2 0xcc200ac2650029) (w 0x2dc38b41178e8e 0x1c8c22a810c816f 0x3f62d580fc821b 0xb4a080c101101d)) (q (w 0x40420f80e10336 0xc7c0de410181a6 0x2fda080c1010e02 0xb0437d80b301be) (w 0x35e5b980d68233 0x2e637080b90e09 0x3f208dc0010061 0x44080811d82da))))) (q (q (q (q (w 0x3204038809b0056 0x34c00080171236 0x5cc2b0409b92a2 0x34c37080df01de) (w 0x3bc07e85608203 0x1c37180d90056 0x26c0bc81010a5e 0x400b891b01a6)) (q (w 0x305464089510236 0x3343ef40078006 0x1bd458580d28057 0x329c052409b82da) (w 0x1ef404d897f01a6 0x1e6c15080e1016e 0x1efc00080170e2e 0x134204dc0030002))) (q (q (w 0x102403d80d306da 0x1c0bc86d10542 0x400b87170f36 0x14dc001809b8136) (w 0x3e2052c0010f8a 0xf400887d50222 0x9c403c88b2819b 0x3343d28b2f083e)) (q (w 0x1e9c0b686f301a6 0x19cc3294079807a 0x3360738207038a 0x135408e8011165d) (w 0x37c043865d019a 0xf403c86cf01a6 0xec3d38c6d0f46 0x5c38a80a5000e)))) (q (q (q (w 0x49c22940cd8002 0x1b3c5a380d306da 0x31b4204817900f6 0x400b8715019a) (w 0x5d2066c007014a 0x6c0f48589070e 0x127c219811510b2 0x231c30e80ed0912)) (q (w 0x19e4059869b04c2 0x28c01086e905f2 0x1c00881110c2e 0x1c94386871b1326) (w 0x2940d580d301c2 0x6e0668001002e 0x2c442ac84050521 0xec07f80cb09f6))) (q (q (w 0x5c0d5871b000e 0x400b891d0002 0xfac29287588043 0x137426c8b0506da) (w 0x186430f88d90cbe 0x1ba40108241066a 0x34c00d8721029e 0x1c8c4c9891d01c2)) (q (w 0x1c0528001002e 0x2314011401b819a 0x8601e82c104f6 0xfac08e89890889) (w 0x90455e80db040e 0x34c30c8659066a 0xec000803d0042 0x982011c2c1000e)))))) (q (q (q (q (q (w 0x12429a87bb166e 0xc3c50189888147 0x2bb4304860b0cbe 0x1c01d80ff038a) (w 0x2ce05282c1019a 0xe1c1db803703f1 0x259426a898903b2 0x197c18788850052)) (q (w 0x188446286a510b2 0xcd430c861d0c3e 0x9ec16a80b30482 0x6c0118c3d0582) (w 0x6e06980a5019a 0x1b1c0d6825908a5 0x113c52f8525010a 0x29448e84090016))) (q (q (w 0x264c00d80cd000e 0x8e00080170e36 0xf40108a8501b5 0x28a01bc2c10812) (w 0x13a042c2c10002 0x14d417986e101be 0x3cc1b0811904da 0x12ac2598ca901a6)) (q (w 0xdc0b98179010a 0x6ac003803b0582 0x33400d80230056 0x199a00dc003014a) (w 0x8e00d8001002e 0x13406980df18a1 0xa01bc9710006 0x187c32f84d500c2)))) (q (q (q (w 0x38401b87050cf2 0x14dc49b87ad12e2 0x8c00d80a50002 0x37c5d38002806f) (w 0x2e430c88c501a6 0x1eb40bc81730dc2 0x6c05282c10a6e 0x1ea00dc0370046)) (q (w 0x26dc194402386da 0x1ef406b80d2806f 0x14dc07080b716f2 0xa843e587170f7e) (w 0x5c00d879b0f8a 0x8c025404d8002 0x34c367834507d6 0x1e42b3868d10ca))) (q (q (w 0x1e9c38a85370f46 0x1eb463687b30a0a 0x13400080170036 0x1b9c06f830a8047) (w 0x5b432c89890a8a 0xf4160802101a6 0x209c63c872f0032 0xef422c80ae8043)) (q (w 0x28a41cb897d129e 0x14c014819d0ace 0x1a944768aed1362 0x186c07688c50c1a) (w 0x9ec557887d0c32 0x34c160802985f6 0x400b801b0042 0xe5a010c023009a))))) (q (q (q (q (w 0x24dc41d897101c2 0x13401180210a6e 0x86001801b0002 0x159c0418b7d118d) (w 0x1ecc282871502e6 0x400b801b0f36 0x5cc00c40238042 0x6c3e58c790e5e)) (q (w 0x8c0108001002e 0x247420480448033 0xa2025c7170726 0x12c04d80d3053a) (w 0x400b80230032 0x1c00d802106b2 0x8cc02240198006 0x1c1ac802b0092))) (q (q (w 0x20ec3d680010f8a 0x10240b980030036 0x14dc124872912e2 0x8400080170032) (w 0x17c3894007800e 0x60038001002e 0x600080071245 0x2003c25107c9)) (q (w 0x32cc598401785ae 0x452282f100c6 0x6e14280008033 0x2010c3090001) (w 0xc4400040238626 0x1160a280008053 0x2024c1430001 0x4f4000404b826e)))) (q (q (q (w 0x13e1728000809b 0x2029c1330001 0x4bc000405f8272 0x1e6174800080c7) (w 0x203dc2ed0001 0xbc4000408385d6 0x2260448000810b 0x2017c02f0001)) (q (w 0xb8c000409b85c2 0x29634280008147 0x2057cac90001 0x221c000406780ce) (w 0x2de5c780008167 0x205ccb1f0001 0x2fb400040cd9752 0x22e045800081af))) (q (q (w 0x2047c08f0001 0x29c00040d98ffe 0x1d603a8000814f 0x206dc5290001) (w 0x2ae400040e1952a 0x2f605e800081cf 0x2067c0cf0001 0x5c11b40ed85b2)) (q (w 0x160028000802f 0x2077ca450001 0x14400040dd81ba 0x644e800080a3) (w 0x2cc007cbdf001d 0x315424240b381de 0x12cc10983b11942 0x662079c02f0046))))))) (q (q (q (q (q (q (w 0xb040db40f984ca 0x2c5c25f806901fb 0x2f34120800f00d6 0x2e4553406b9942) (w 0x12cc01780f30762 0x14c03181b48173 0x5c289856281ff 0x3a414983a908e2)) (q (w 0x193435288ed01c6 0x196432d80910c42 0x2c200bc41f0cc6 0x1c5a048c15f146a) (w 0x109453940b192de 0xc2071c4ab020a 0xe6c038852f001a 0x259a074c0a101a6))) (q (q (w 0x974300814d08aa 0x40606980050186 0x158424780010299 0x208c62089ed0c8e) (w 0x974300803100e2 0x34c080810d0736 0x9437040e981d2 0x1a448c852f185e)) (q (w 0x84c0218c310bee 0x20c01081910736 0x3a406280d30112 0x253c29f807e8043) (w 0xc40a682c10ace 0xbcc06d80e30736 0x36e062808301f6 0x158417981130781)))) (q (q (q (w 0x1582000c0010106 0x159c4588b9b03ba 0xb0420f8001029a 0x97430080310a5e) (w 0x8406d839b1236 0x607480c501a6 0x14041cc80810a15 0x741bc89d307ce)) (q (w 0x6ac00080dd0043 0x604289510006 0x274c4a081b903dd 0x374144801d06f2) (w 0x2844b388168103 0x30c00684550a5e 0x1a463786068143 0x3140c885f70a5e))) (q (q (w 0x84c0218c310142 0x9740a680810036 0x9d4069839b1236 0x254400280890002) (w 0x26c15540a18006 0x22400080810036 0x3104081803e8137 0x53403882c10ace)) (q (w 0x4341cd825d0062 0x19a4540403f81a6 0x45c08189b70d06 0xb042b387531052) (w 0x974018814d0a5e 0xfc062839b1236 0x84c0e980430136 0x9d404080d30036))))) (q (q (q (q (w 0x254405080010112 0x1d400940018006 0x408480ef01c2 0xfe06a85dc8027) (w 0x246c1cd80bb0061 0x2cc179804380d2 0x4c00080d300f6 0x39c07780f08003)) (q (w 0x33c04680828027 0x40028c1d0426 0x1641f340818112 0x741bc89d30a02) (w 0x1efc32c89c8811b 0x2ec42387cb0dea 0x25cc03f409b95be 0x17dc034809b0e2e))) (q (q (w 0xbcc5f8850309f6 0x1efc62d8c5c80ff 0x35c03f409b8f96 0x2240d580cb0426) (w 0x1e641f186f08143 0x2ee4a385008167 0x2ec2a784f907cd 0x11c06483ad043e)) (q (w 0x284059404793a2 0x6ac065821301ae 0x28606982f30112 0x102407d821f0aad) (w 0x37404080470142 0x11e00081ab011a 0x25c160892d0781 0x25e075893b0136)))) (q (q (q (w 0x35c49d80b304ae 0xbcc04480cb0426 0x87a04dc1ab01a6 0x7d42ab84f903b6) (w 0x13e400340a18812 0x102405089d1083a 0x20404180470136 0x84c066808d01ba)) (q (w 0x22400081ab0196 0x84c04680dd0036 0x6ac04480010196 0x11e6508c1a800f) (w 0x1fa04dc02f154d 0xa417980b301f2 0x34c04480470426 0x192c310828680ff))) (q (q (w 0x58c22780bf0d56 0x34c03f83590466 0x3cc20c809b084a 0xbc04480011662) (w 0x20400382f3123a 0x33404c821280ff 0x59451440bb8112 0x186c4768c7518f2)) (q (w 0x1bbc061c2a1049a 0x20c179807f0052 0x2ec02382130102 0x22400081ab000e) (w 0x1fe28383768053 0x1a1c33185451259 0x3ac15082c10206 0x10414886ef123a)))))) (q (q (q (q (q (w 0x122406e801d00fe 0x2e41098a3f0036 0x22400080d30132 0x9d400380810356) (w 0xfec63a40418052 0x3ac16081030d06 0x159c150891d0dde 0x7413a808118f2)) (q (w 0x6c04d80dd01a6 0x22400080470426 0x1e00380410052 0x2ca009c0130109) (w 0x1ba200dc0d3012e 0x1c843978973115a 0x212014c7171326 0xb445f84041800e))) (q (q (w 0x4c03d80ef018e 0xb040ae40138152 0x2a7c24780168103 0x1cd406988e50f1a) (w 0x40098040802f 0x3102000c003000e 0x177401880e500e2 0x1e069839b146a)) (q (w 0x2fc075803f1469 0x1740058013889e 0x34c0038b2b0aee 0x22408580079236) (w 0x8406e80490146 0x2e00280010356 0x534300890b01a1 0x246c1cd8a350bb6)))) (q (q (q (w 0x12400580318ac2 0x34c01080dd00c6 0x2e000810b0356 0x18c00582ab0061) (w 0x34c01080dd0092 0x405180890216 0x3da005c9510356 0x159c2c286930bc2)) (q (w 0xadc0d6850318f2 0x2f344868095014e 0x2641098c250216 0x1fc0518089011a) (w 0x402480dd003a 0x70a010c00b0356 0xcd422c85850dd6 0x9342b3830513f2))) (q (q (w 0x216430c82c101ca 0x211c37782a118f2 0xfe48e80910bba 0x84c1458c250042) (w 0x1fc03e80d30132 0x12406e801d011a 0x28c044810b0096 0x2c29e81ab0002)) (q (w 0x79c455826c8043 0x66465584090766 0x54051802f000a 0x8404480cb0426) (w 0x6ac04680dd00c6 0x792020c0010016 0x29c2ab819709f2 0x1765e680951712))))) (q (q (q (q (w 0x354485890f04dd 0x28d407585db0bba 0x1e2c00b878080e3 0x24ec03887930f32) (w 0x13e4207401781a6 0x41c154407d813a 0x1f44e38579032a 0x2c412b40838812)) (q (w 0x174041893b002e 0x34c03180b50082 0x32c046821301ba 0x28c044810b002a) (w 0x2c0d58001009e 0x7403f40158042 0x5e031829101ba 0x1bbc61e82c700e1))) (q (q (w 0x24c02c404181a6 0x12240c784e30a02 0x267422781c506da 0x21c467824b0c9e) (w 0xb0420f828d0bba 0x1bbc63a8a3501d6 0xa84069802f0082 0x5c0a4810b000a)) (q (w 0x22400a80990426 0x8400081ab0016 0x31d200bc015123a 0x1060c58c7901da) (w 0xd449d802d0d21 0x1bbc0498193169e 0x13ec2fb80410292 0x25405382b70a06)))) (q (q (q (w 0x28c0178bcd121a 0x2c02382130002 0x8400b80d30112 0xb54043400b802a) (w 0x1bbc51a80eb0bba 0x264c4b48b2c805b 0xb663c8567005a 0x247463a828d1339)) (q (w 0x30a017c0d3030a 0xbc3778035842e 0x34c00582a1005a 0x42c0108015002e) (w 0xb542be400b8002 0x1bbc1508c79187a 0x2e0058002802b 0x254400bc0ab02d1))) (q (q (w 0x2c0008049008a 0x8c021800e8043 0xbcc069800501ce 0x18c0298016801f) (w 0x34c0078030802f 0x39c00382aa801f 0x8400b800f000a 0xc4000810b0016)) (q (w 0x408580d3002e 0x1e4a880210016 0x1aa007c09300b5 0x11404581b50366) (w 0x5e055810b0092 0x86033802300d9 0x2942a68a150351 0x1ac01180d900f2)))))))) (q (q (q (q (q (w 0x2a408580e70042 0x28400d40238156 0x19c17980cf0052 0x1c01180170152) (w 0x400580ab011e 0x1f400984e2805b 0xbcc014801b0812 0x22d2009c0d30216)) (q (w 0x4c05e80b70f12 0x2f34180806b01fe 0x2ac00b8023005a 0x2c00380010216) (w 0x152c06c803e8027 0x22d406980330952 0x3c004801d0516 0x22c5e682650602))) (q (q (w 0x42c0258049008a 0x1c054853d0002 0x2a62004c0130016 0x24437788470582) (w 0x99406982a1123a 0x1407380210482 0x1c05480010216 0x2a1a00bc0130016)) (q (w 0x6e32982d1013e 0x6c15080811239 0x1a438e86ef01a6 0x18ec3298635038a) (w 0x4c003800b0002 0x1bbc01a82a08037 0x1a407e86ee8043 0x3c00e88b50542)))) (q (q (q (w 0x2474010806300a6 0x6c1208bcd04ca 0x1c0098009002e 0xc00580010216) (w 0x1e02880028003 0x1ea004c0010112 0x2544005c03d00ae 0xc000800900a2)) (q (w 0x22407a81b28013 0x3e000805f009a 0x1e0008009000e 0x540b680ad0e09) (w 0x159c28d899d02f2 0x643778c7918ea 0xc0400580e701a6 0x3c03a80510112))) (q (q (w 0xc003800100a2 0x161c1c580368003 0x1864344824d0b0a 0xc5a003c5670582) (w 0x8b411487c512e2 0x2600280010a6e 0x1f144b88599044d 0x400480050a6e)) (q (w 0x449180010cce 0x265218000800b 0x1fc2005c45b0049 0x60c37d81911392) (w 0x2c42386d70cb2 0x14e43fe80d315be 0x2e0028001124e 0x322c4238243000d))))) (q (q (q (w 0x1d0c3f9832d02c2 0x14e43fe8bdb0b32 0x14f400280010016 0x1e0008aa30012) (w 0x263dc8c531769 0x95422d82c5065d 0x8a40698009052e 0x1403b89c5045a)) (q (w 0x2a8c000800700e6 0x305400040078002 0x1f144b882268013 0x25c45da400b8a6e) (w 0x14dc11682290f8a 0x406980eb0016 0x3629b800c8017 0x7c2278025183d))) (q (w 0x8cc0c984f9138e 0xd6407d81910fb6 0x34c002800d0812 0x240058001000e) (w 0x1f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1589294),(1,114),(2,16980131998),(3,927848186470359095),(4,1966274),(5,106665513246751),(6,15033966639),(7,8080547689481630048287),(8,14698537099),(19,94569476735023),(21,1843395),(28,3579060207451390599182),(29,139104395567159),(42,2332739577028116335812482997796898),(48,34760528460564512249413687),(50,113812541005870),(67,127243685661941274161635350),(87,120409141100703),(96,11806208971389616201745),(105,86),(135,1085491219147604110),(232,34759975013195857113899037),(292,1687599),(819,10603585566),(845,3579082729298489475127),(950,1687747),(1157,3416411),(1169,442415),(1179,15033172015),(1198,104576695600647841765384221),(1208,105560230273079),(1391,1288077325875011598),(1427,522470889263652920),(1499,1597487),(1559,10201415769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577892 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0x20ec40a895d0e09 0x2b7c2ed85371216 0xe7c0e886b88027 0x1bc08781930d52) (w 0x340c5801300d2 0x24069800b001e 0x199c00380050002 0x1600089230002)) (q (w 0x9a003c2490001 0x2bc008883b0076 0x2c9c17988150ace 0x1154030869b00aa) (w 0x1e4c3a987c512e2 0x2400280d3126e 0x1c00085390a6e 0x1c0068000800f))) (q (q (w 0x18746178086800f 0x1af43c980df0182 0x34c29b87c50dc2 0x14003817d0002) (w 0x6003800502f2 0x4003817f0009 0xe1a580018006 0x2002c34d0001)) (q (w 0x2edc00040078eda 0x403280068013 0xfa400340098012 0xf82005c0050006) (w 0xe00280070006 0x16004871b0001 0xa003c0690015 0xe43c2400387d6)))) (q (w 0x1400187d90fa6 0x2001c001000e 0x30056 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h55 h59 h60 h80 h95 h115 h117 h123 h125
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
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
  have u51 := (R u115 Z2594 115)
  have u119 := (R u55 Z2806 55)
  have u124 := (R u60 Z3071 60)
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
  have u121 := (R u127 (R u123 (R u115 Z3055 115) 123) 127)
  have u107 := (R u127 (R u123 (R u115 Z3061 115) 123) 127)
  have u91 := (R u127 (R u123 (R u115 Z3062 115) 123) 127)
  have good : Claims4 f s2577892 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4115 u107 107),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1063,Z2041,Z3560⟩,⟨Z336,Z1259,(R Z2324 u111 111),Z3840⟩,⟨(R Z590 u16 16),Z1510,(R (R u115 Z2643 115) u119 119),Z3952⟩,⟨(R u80 Z814 80),(R u34 Z1801 34),(R u60 Z3087 60),(R Z4035 u91 91)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4136 u117 117),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1121 82),Z2080,Z3619⟩,⟨(R u80 Z399 80),(R u82 Z1325 82),Z2345,Z3878⟩,⟨Z633,Z1541,Z2773,Z3971⟩,⟨(R u18 (R u1 Z838 1) 18),Z1854,(R (R Z3226 u125 125) u128 128),Z4053⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4166 u121 121),(R Z164 u2 2),(R Z164 u2 2)⟩,Z1182,(R u98 Z2157 98),Z3706⟩,⟨(R u65 Z452 65),(R u60 Z1401 60),Z2371,(R Z3915 u121 121)⟩,⟨Z660,Z1659,(R u55 Z2862 55),Z3992⟩,⟨(R u82 Z914 82),(R u98 Z1936 98),Z3341,Z4071⟩⟩,⟨⟨(R u65 Z238 65),Z1216,Z2262,Z3763⟩,⟨Z524,Z1478,(R u80 Z2479 80),(R Z3935 u117 117)⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u98 Z1736 98),(R (R Z2935 u59 59) u61 61),(R Z4017 u91 91)⟩,⟨(R u18 Z985 18),(R (R Z2005 u111 111) u119 119),Z3467,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4120 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1077 18),Z2045,Z3578⟩,⟨Z343,(R (R Z1285 u91 91) u121 121),Z2329,Z3858⟩,⟨Z615,Z1527,(R u115 Z2680 115),(R Z3958 u121 121)⟩,⟨(R u80 Z818 80),(R u34 Z1812 34),(R (R u60 (R Z3096 u59 59) 60) u64 64),(R (R Z4039 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4143 u117 117),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u55 Z1139 55),(R (R Z2116 u107 107) u121 121),Z3635⟩,⟨(R u1 Z414 1),Z1337,Z2357,Z3896⟩,⟨Z646,Z1547,(R Z2800 u117 117),(R Z3976 u117 117)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1872,Z3317,Z4057⟩⟩,⟨⟨(R u1 Z195 1),Z1192,(R (R Z2193 u47 47) u59 59),Z3722⟩,⟨Z472,(R u60 Z1407 60),Z2380,Z3921⟩,⟨Z666,(R u34 (R u1 Z1669 1) 34),Z2897,(R Z3996 u107 107)⟩,⟨Z934,(R u98 Z1948 98),Z3417,(R Z4076 u121 121)⟩⟩,⟨⟨Z300,Z1225,(R (R Z2273 u107 107) u124 124),Z3774⟩,⟨Z530,(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3940⟩,⟨Z761,(R u98 Z1742 98),(R u60 Z2968 60),Z4021⟩,⟨(R u82 Z1000 82),(R (R Z2010 u111 111) u119 119),Z3493,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4125,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1089 18),Z2054,Z3593⟩,⟨Z347,(R u18 Z1297 18),Z2333,Z3863⟩,⟨Z621,Z1532,(R u55 Z2704 55),Z3963⟩,⟨(R u80 Z822 80),(R u98 Z1827 98),(R (R Z3199 u61 61) u64 64),(R Z4043 u91 91)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4147 u121 121),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1158,(R u34 Z2126 34),Z3642⟩,⟨(R u1 Z426 1),(R (R Z1364 u31 31) u59 59),Z2362,Z3902⟩,⟨Z651,(R (R (R Z1629 u16 16) u31 31) u64 64),(R u63 (R u55 Z2814 55) 63),Z3981⟩,⟨(R u82 Z901 82),(R Z1901 u117 117),Z3323,(R Z4062 u121 121)⟩⟩,⟨⟨(R u1 Z207 1),Z1200,Z2224,Z3739⟩,⟨Z488,Z1437,(R (R Z2456 u47 47) u64 64),Z3925⟩,⟨(R Z694 u16 16),(R u98 (R u65 Z1695 65) 98),(R (R Z2906 u119 119) u128 128),Z4000⟩,⟨(R Z964 u91 91),(R u55 Z1968 55),Z3439,(R Z4081 u107 107)⟩⟩,⟨⟨Z309,Z1231,(R (R Z2297 u47 47) u61 61),Z3800⟩,⟨Z543,(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),(R Z3944 u91 91)⟩,⟨(R u80 Z806 80),(R Z1769 u51 51),(R u60 Z2977 60),Z4025⟩,⟨(R u82 Z1011 82),Z2020,Z3503,Z4105⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4130 u121 121),Z88,Z88⟩,(R u82 Z1109 82),Z2064,Z3614⟩,⟨Z369,(R u82 Z1316 82),Z2341,Z3873⟩,⟨Z628,Z1536,Z2753,Z3967⟩,⟨(R u80 Z827 80),(R u98 Z1837 98),Z3222,(R Z4049 u91 91)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4159 u117 117) u121 121),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1178 u119 119),(R u98 Z2145 98),Z3670⟩,⟨(R u65 Z446 65),Z1395,Z2367,Z3908⟩,⟨Z656,(R u80 Z1644 80),(R u63 (R u55 Z2826 55) 63),Z3985⟩,⟨(R u82 Z907 82),(R u34 Z1917 34),Z3328,Z4067⟩⟩,⟨⟨(R u65 Z231 65),Z1211,(R u60 Z2231 60),Z3758⟩,⟨Z513,(R (R Z1469 u31 31) u61 61),(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z3929 u107 107)⟩,⟨Z722,(R u98 Z1730 98),(R (R Z2910 u119 119) u128 128),Z4010⟩,⟨(R u18 Z974 18),Z1985,Z3460,Z4086⟩⟩,⟨⟨Z323,Z1247,Z2307,Z3824⟩,⟨(R (R Z564 u91 91) u107 107),Z1503,(R u123 (R u115 Z2628 115) 123),Z3948⟩,⟨(R u80 Z810 80),(R u115 Z1791 115),(R (R Z3012 u121 121) u124 124),Z4030⟩,⟨Z1037,Z2031,Z3525,Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4116 u107 107),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1071 u117 117),Z2042,Z3572⟩,⟨Z340,Z1260,(R (R Z2325 u111 111) u125 125),Z3841⟩,⟨(R u80 Z596 80),Z1513,Z2647,Z3954⟩,⟨(R u80 Z815 80),(R u34 Z1802 34),(R (R u60 (R Z3092 u59 59) 60) u64 64),(R Z4036 u91 91)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4137,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1129,Z2089,Z3620⟩,⟨Z406,(R u82 Z1329 82),Z2349,Z3879⟩,⟨Z634,Z1542,Z2776,Z3972⟩,⟨(R u18 (R u1 Z840 1) 18),Z1860,(R (R Z3227 u125 125) u128 128),(R Z4054 u107 107)⟩⟩,⟨⟨(R Z188 u66 66),Z1187,(R u98 Z2160 98),Z3716⟩,⟨Z455,(R u60 Z1403 60),Z2374,Z3917⟩,⟨Z663,(R u34 (R u1 Z1663 1) 34),(R u55 Z2865 55),Z3993⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1937 98),Z3352,Z4072⟩⟩,⟨⟨(R u65 Z239 65),Z1217,Z2267,Z3764⟩,⟨Z525,Z1481,(R (R Z2482 u111 111) u128 128),Z3936⟩,⟨(R u80 Z751 80),(R u98 Z1737 98),(R (R Z2938 u59 59) u61 61),Z4018⟩,⟨(R u18 Z986 18),(R Z2007 u119 119),Z3488,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4121 u107 107) u121 121),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1082 18),Z2046,Z3579⟩,⟨Z344,Z1288,Z2330,Z3859⟩,⟨Z618,Z1528,(R Z2699 u124 124),Z3960⟩,⟨(R u80 Z819 80),(R u34 Z1813 34),Z3177,(R Z4040 u91 91)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4144 u117 117),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u55 Z1142 55),Z2117,Z3637⟩,⟨(R u1 Z417 1),Z1344,Z2358,Z3897⟩,⟨Z647,Z1552,(R Z2802 u117 117),Z3977⟩,⟨(R u82 (R u65 Z866 65) 82),Z1875,Z3318,Z4058⟩⟩,⟨⟨(R u1 Z200 1),Z1196,(R (R Z2195 u47 47) u59 59),Z3724⟩,⟨(R Z483 u2 2),(R u60 Z1412 60),Z2381,Z3922⟩,⟨Z671,(R u98 (R u65 Z1689 65) 98),Z2898,Z3997⟩,⟨(R Z940 u51 51),Z1958,Z3432,Z4078⟩⟩,⟨⟨Z302,Z1226,(R (R Z2274 u107 107) u124 124),Z3793⟩,⟨Z531,(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3941⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 (R Z1745 u66 66) 98),(R u60 Z2969 60),Z4022⟩,⟨(R u82 Z1007 82),Z2011,Z3495,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4126,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1103 82),Z2056,Z3595⟩,⟨Z348,(R u18 Z1303 18),Z2336,Z3864⟩,⟨Z622,Z1533,(R u55 Z2712 55),(R Z3964 u91 91)⟩,⟨(R u80 Z823 80),(R u98 Z1828 98),(R (R Z3200 u61 61) u64 64),(R (R Z4045 u91 91) u117 117)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4148 u121 121),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1161,(R u34 Z2134 34),Z3644⟩,⟨(R u65 Z434 65),(R (R Z1366 u31 31) u59 59),Z2363,Z3903⟩,⟨Z652,(R (R (R Z1630 u16 16) u31 31) u64 64),(R u63 (R u55 Z2815 55) 63),Z3982⟩,⟨(R u82 Z902 82),(R Z1903 u117 117),Z3324,Z4064⟩⟩,⟨⟨(R u1 Z211 1),Z1202,Z2228,Z3741⟩,⟨Z495,(R (R Z1442 u91 91) u124 124),(R (R Z2457 u16 16) u47 47),Z3926⟩,⟨(R Z695 u16 16),(R u34 Z1714 34),(R (R Z2907 u119 119) u128 128),(R Z4007 u117 117)⟩,⟨Z970,(R u55 Z1970 55),Z3445,(R Z4082 u107 107)⟩⟩,⟨⟨Z310,Z1234,(R (R Z2299 u47 47) u61 61),Z3813⟩,⟨(R (R Z561 u91 91) u107 107),Z1500,(R u98 (R u82 Z2583 82) 98),Z3945⟩,⟨(R u80 Z807 80),(R u115 Z1778 115),(R u60 Z2978 60),Z4026⟩,⟨Z1023,Z2021,Z3505,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4132,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1113 82),Z2067,Z3615⟩,⟨Z372,(R u82 Z1319 82),Z2342,Z3874⟩,⟨Z630,Z1538,Z2755,Z3968⟩,⟨(R u80 Z829 80),(R u98 Z1839 98),Z3223,Z4050⟩⟩,⟨⟨⟨Z146,(R Z4161 u117 117),Z146,Z146⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2148 98),Z3690⟩,⟨(R u65 Z447 65),(R u60 Z1398 60),Z2368,Z3909⟩,⟨Z657,(R u80 Z1646 80),(R u55 (R Z2829 u51 51) 55),Z3986⟩,⟨(R u82 Z909 82),(R u34 Z1918 34),Z3333,(R Z4068 u107 107)⟩⟩,⟨⟨(R u65 Z232 65),Z1212,(R u60 Z2233 60),Z3759⟩,⟨Z518,(R (R Z1470 u31 31) u61 61),(R (R Z2461 u16 16) u64 64),Z3930⟩,⟨Z724,(R u98 Z1731 98),Z2922,(R Z4011 u121 121)⟩,⟨(R u18 Z981 18),Z1988,Z3462,Z4090⟩⟩,⟨⟨Z330,Z1248,Z2311,Z3833⟩,⟨Z565,Z1504,(R u123 (R u115 Z2629 115) 123),Z3949⟩,⟨(R u80 Z811 80),(R Z1794 u107 107),(R (R Z3013 u121 121) u124 124),(R Z4031 u121 121)⟩,⟨Z1043,Z2034,Z3547,(R Z4111 u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4117 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1072 u117 117),Z2043,Z3574⟩,⟨Z341,Z1267,(R (R Z2326 u111 111) u125 125),Z3848⟩,⟨(R u80 Z598 80),Z1515,(R Z2670 u51 51),(R Z3956 u117 117)⟩,⟨(R u80 Z816 80),(R u34 Z1810 34),(R (R u60 (R Z3093 u59 59) 60) u64 64),(R Z4037 u91 91)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4138 u121 121),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1130,Z2097,Z3632⟩,⟨(R u1 Z408 1),(R u82 Z1331 82),Z2354,Z3881⟩,⟨Z643,Z1545,Z2793,Z3973⟩,⟨(R u82 (R u65 Z859 65) 82),Z1866,(R Z3228 u125 125),Z4055⟩⟩,⟨⟨(R Z190 u66 66),Z1190,Z2166,Z3718⟩,⟨Z459,(R u60 Z1404 60),Z2375,Z3918⟩,⟨Z664,(R u34 (R u1 Z1666 1) 34),(R u55 Z2866 55),Z3994⟩,⟨Z917,(R u98 Z1942 98),Z3385,(R Z4074 u117 117)⟩⟩,⟨⟨Z262,Z1218,(R (R Z2270 u107 107) u124 124),Z3765⟩,⟨Z528,Z1490,(R Z2511 u51 51),(R Z3937 u121 121)⟩,⟨(R u80 Z752 80),(R u98 Z1739 98),Z2965,Z4019⟩,⟨(R u82 Z997 82),(R (R Z2008 u111 111) u119 119),Z3489,(R Z4097 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4123 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1087 18),Z2047,Z3589⟩,⟨Z345,(R u18 Z1290 18),Z2331,Z3860⟩,⟨Z619,Z1529,(R u55 Z2701 55),Z3961⟩,⟨(R u80 Z820 80),(R u34 Z1815 34),Z3196,(R Z4041 u91 91)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4145,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u55 Z1148 55),(R u34 Z2119 34),Z3639⟩,⟨(R u1 Z423 1),(R Z1362 u31 31),Z2359,Z3900⟩,⟨Z648,Z1606,(R Z2804 u117 117),(R Z3978 u121 121)⟩,⟨(R u18 Z890 18),Z1880,Z3319,(R Z4060 u117 117)⟩⟩,⟨⟨(R u1 Z205 1),Z1197,(R (R Z2196 u47 47) u59 59),Z3733⟩,⟨(R Z484 u2 2),(R u60 Z1413 60),Z2435,(R Z3923 u91 91)⟩,⟨Z678,(R u98 (R u65 Z1692 65) 98),Z2901,Z3998⟩,⟨(R u115 Z950 115),(R u55 Z1961 55),Z3434,Z4079⟩⟩,⟨⟨Z305,Z1228,Z2276,Z3794⟩,⟨Z532,(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3942⟩,⟨(R u80 Z804 80),Z1746,Z2971,(R Z4023 u107 107)⟩,⟨(R u82 Z1008 82),Z2016,Z3496,(R Z4103 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4128 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1107 82),Z2059,Z3596⟩,⟨Z353,(R u18 Z1305 18),Z2338,Z3866⟩,⟨Z626,Z1534,(R u55 Z2713 55),Z3965⟩,⟨(R u80 Z824 80),(R u98 Z1829 98),(R (R Z3201 u61 61) u64 64),(R Z4046 u91 91)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4152,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1167,(R u34 Z2135 34),Z3651⟩,⟨(R u65 Z437 65),(R (R Z1367 u31 31) u59 59),Z2364,Z3906⟩,⟨Z653,(R (R (R Z1631 u16 16) u31 31) u64 64),(R u63 (R u55 Z2820 55) 63),(R Z3983 u91 91)⟩,⟨(R u82 Z903 82),(R u34 Z1906 34),Z3325,Z4065⟩⟩,⟨⟨(R u1 Z212 1),Z1205,(R u60 Z2229 60),Z3745⟩,⟨Z501,(R (R Z1444 u91 91) u124 124),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3927⟩,⟨(R u80 Z701 80),(R u34 Z1719 34),(R Z2908 u119 119),(R Z4008 u117 117)⟩,⟨(R u18 Z971 18),(R u55 Z1974 55),Z3452,Z4084⟩⟩,⟨⟨Z317,Z1235,(R (R Z2300 u47 47) u61 61),Z3817⟩,⟨(R (R Z562 u91 91) u107 107),Z1501,(R u98 (R u82 Z2586 82) 98),Z3946⟩,⟨(R u80 Z808 80),Z1779,Z2990,Z4027⟩,⟨Z1025,Z2026,Z3521,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4133,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1115 82),Z2070,Z3616⟩,⟨(R u80 Z387 80),(R u82 Z1322 82),Z2343,Z3875⟩,⟨Z631,Z1539,Z2761,Z3969⟩,⟨(R u18 (R u1 Z833 1) 18),Z1850,(R (R Z3224 u125 125) u128 128),Z4051⟩⟩,⟨⟨⟨Z158,(R Z4162 u121 121),Z158,Z158⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2151 98),Z3697⟩,⟨(R u65 Z449 65),Z1399,Z2369,(R Z3913 u117 117)⟩,⟨Z658,(R u80 Z1649 80),Z2859,Z3987⟩,⟨(R u82 Z910 82),(R u34 Z1922 34),Z3337,Z4069⟩⟩,⟨⟨(R u65 Z233 65),Z1213,(R u60 Z2240 60),Z3760⟩,⟨Z519,(R (R Z1471 u31 31) u61 61),(R u80 Z2474 80),Z3931⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u98 Z1732 98),(R (R Z2933 u59 59) u61 61),(R Z4012 u121 121)⟩,⟨(R u18 Z982 18),Z1991,Z3463,(R Z4093 u117 117)⟩⟩,⟨⟨Z332,Z1251,Z2320,Z3835⟩,⟨Z575,Z1508,(R u115 Z2630 115),(R Z3950 u107 107)⟩,⟨(R u80 Z812 80),Z1799,(R (R Z3015 u121 121) u124 124),Z4033⟩,⟨Z1046,Z2039,Z3553,Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4119 u107 107) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1074 u117 117),Z2044,Z3575⟩,⟨Z342,(R (R Z1283 u91 91) u121 121),(R (R Z2328 u111 111) u125 125),Z3854⟩,⟨(R u80 Z610 80),Z1516,(R u115 Z2679 115),Z3957⟩,⟨(R u80 Z817 80),(R u34 Z1811 34),(R (R u60 (R Z3094 u59 59) 60) u64 64),(R Z4038 u91 91)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4140,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u55 Z1136 55),(R (R Z2114 u107 107) u121 121),Z3633⟩,⟨(R u1 Z411 1),(R u82 Z1332 82),Z2356,Z3895⟩,⟨Z645,Z1546,Z2794,Z3974⟩,⟨(R u82 (R u65 Z862 65) 82),Z1867,(R Z3229 u128 128),Z4056⟩⟩,⟨⟨Z194,Z1191,(R (R Z2191 u47 47) u59 59),Z3719⟩,⟨Z460,Z1406,Z2377,Z3919⟩,⟨Z665,(R u34 (R u1 Z1668 1) 34),(R u55 Z2869 55),(R Z3995 u107 107)⟩,⟨Z922,(R u98 Z1943 98),Z3412,Z4075⟩⟩,⟨⟨(R Z296 u66 66),Z1223,(R (R Z2272 u107 107) u124 124),Z3769⟩,⟨Z529,(R Z1494 u95 95),(R (R Z2539 u117 117) u121 121),Z3939⟩,⟨(R u80 Z755 80),(R u98 Z1740 98),(R u60 Z2966 60),Z4020⟩,⟨(R u82 Z998 82),(R (R Z2009 u111 111) u119 119),Z3491,(R Z4098 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4124,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1088 18),Z2051,Z3591⟩,⟨Z346,(R u18 Z1296 18),Z2332,Z3861⟩,⟨Z620,Z1530,(R u55 Z2703 55),Z3962⟩,⟨(R u80 Z821 80),(R u98 Z1826 98),(R (R Z3198 u61 61) u64 64),(R Z4042 u91 91)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4146,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1156,(R u34 Z2122 34),Z3641⟩,⟨(R u1 Z424 1),(R (R Z1363 u31 31) u59 59),Z2361,(R Z3901 u91 91)⟩,⟨Z650,(R (R Z1628 u31 31) u64 64),(R u63 (R u55 Z2808 55) 63),Z3980⟩,⟨(R u18 (R Z900 u2 2) 18),Z1893,Z3321,Z4061⟩⟩,⟨⟨(R u1 Z206 1),Z1199,Z2223,Z3735⟩,⟨Z486,Z1432,Z2446,Z3924⟩,⟨Z690,(R u98 (R u65 Z1694 65) 98),Z2904,Z3999⟩,⟨(R u115 Z962 115),(R u55 Z1964 55),Z3437,Z4080⟩⟩,⟨⟨Z308,Z1229,Z2285,Z3799⟩,⟨Z539,(R Z1498 u125 125),(R u34 (R u18 Z2561 18) 34),Z3943⟩,⟨(R u80 Z805 80),Z1751,Z2972,Z4024⟩,⟨(R u82 Z1009 82),Z2019,Z3498,Z4104⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4129,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1108 82),Z2063,Z3613⟩,⟨Z363,(R u18 Z1306 18),Z2339,Z3868⟩,⟨Z627,Z1535,(R u55 Z2716 55),Z3966⟩,⟨(R u80 Z825 80),(R u98 Z1836 98),Z3221,(R (R Z4047 u91 91) u121 121)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4158 u117 117),(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2137 34),Z3661⟩,⟨(R u65 Z443 65),Z1394,Z2365,(R Z3907 u107 107)⟩,⟨Z654,(R (R Z1632 u16 16) u64 64),(R u63 (R u55 Z2821 55) 63),(R Z3984 u91 91)⟩,⟨(R u82 Z906 82),(R u34 Z1916 34),Z3327,Z4066⟩⟩,⟨⟨(R u1 Z213 1),Z1210,Z2230,Z3756⟩,⟨Z512,Z1447,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3928⟩,⟨(R u80 Z713 80),(R u34 (R Z1729 u2 2) 34),(R (R Z2909 u119 119) u128 128),Z4009⟩,⟨(R u18 Z972 18),(R u55 Z1977 55),Z3456,Z4085⟩⟩,⟨⟨Z320,Z1236,(R (R Z2302 u47 47) u61 61),Z3823⟩,⟨(R (R Z563 u91 91) u107 107),Z1502,(R u98 (R u82 Z2587 82) 98),Z3947⟩,⟨(R u80 Z809 80),(R u115 Z1782 115),Z3010,(R Z4029 u117 117)⟩,⟨Z1032,Z2029,Z3524,(R Z4109 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4134,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1120 82),Z2076,Z3618⟩,⟨(R u80 Z388 80),(R u82 Z1323 82),Z2344,Z3876⟩,⟨Z632,Z1540,Z2762,(R Z3970 u107 107)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1852,(R (R Z3225 u125 125) u128 128),Z4052⟩⟩,⟨⟨⟨Z159,Z4164,Z159,Z159⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2154 98),Z3703⟩,⟨(R u65 Z450 65),Z1400,Z2370,Z3914⟩,⟨Z659,(R (R Z1654 u95 95) u128 128),(R u55 Z2860 55),Z3988⟩,⟨(R u82 Z912 82),(R u98 Z1932 98),Z3339,Z4070⟩⟩,⟨⟨(R u65 Z237 65),Z1215,(R u60 Z2242 60),Z3762⟩,⟨Z522,(R (R Z1473 u31 31) u61 61),(R u80 Z2476 80),Z3933⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u98 Z1735 98),(R (R Z2934 u59 59) u61 61),Z4016⟩,⟨(R u18 Z983 18),Z1997,Z3465,(R Z4094 u117 117)⟩⟩,⟨⟨Z334,Z1256,(R (R Z2323 u111 111) u125 125),Z3837⟩,⟨(R Z588 u16 16),Z1509,(R u123 (R u115 Z2640 115) 123),Z3951⟩,⟨(R u80 Z813 80),(R u34 Z1800 34),(R Z3016 u121 121),(R Z4034 u91 91)⟩,⟨Z1051,Z2040,Z3559,(R Z4114 u107 107)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
