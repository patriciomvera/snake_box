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
private def s2574920 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 102264782405656) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1876137) (lf 13893181639) (lf 15906463915)) (node (node (lf 43431850270727) (lf 15033172003) (lf 43431850270727) (lf 43431850270727)) (lf 3288719399) (lf 113813078204559) (lf 68727329235005)) (node (node (lf 117108525703317) (lf 15033172035) (lf 117108525703317) (lf 117108525703317)) (lf 4094107701) (lf 16443416787) (lf 3211569)) (node (lf 8043618172539944263818) (lf 68723839311925) (lf 105181121517887267174711324) (lf 3178857))) (node (node (node (lf 1543626759) (lf 10469425180) (lf 1543626759) (lf 1543626759)) (lf 7046766631) (lf 14027399367) (lf 139104396091565)) (node (node (lf 96217938911371) (lf 123156980039726) (lf 96217938911371) (lf 96217938911371)) (lf 35737416622125) (lf 62128917192777) (lf 3187075)) (node (node (lf 47832446984199) (lf 138552290541646) (lf 47832446984199) (lf 47832446984199)) (lf 1396146674501828646) (lf 53332287348809) (lf 3350935)) (node (lf 157232243359758) (lf 106115557073053) (lf 139103053652125) (lf 3391859))) (node (node (node (lf 13745036271623) (lf 95668115193886) (lf 13745036271623) (lf 13745036271623)) (lf 32438747504683) (lf 120410416439435) (lf 132507057660081)) (node (node (lf 10035389090457605734408) (lf 16107044918) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 97318524493969) (lf 132505178546321) (lf 3178773)) (node (node (lf 50029859676187) (lf 131956428636256) (lf 50029859676187) (lf 50029859676187)) (lf 4362543129) (lf 51133398278171) (lf 3342663)) (node (lf 10537345169) (lf 1441187618913452080) (lf 123709823844560) (lf 3391869))) (node (node (node (lf 10403045515) (lf 11678277678) (lf 10403045515) (lf 10403045515)) (lf 3288702989) (lf 14832738507) (lf 68727329415221)) (node (node (lf 12013707411) (lf 13087801408) (lf 12013707411) (lf 12013707411)) (lf 63225610018867) (lf 981901281160872082) (lf 3490079)) (node (lf 120407194837147) (lf 103916399583387) (lf 53332555817037) (lf 3440987)) (node (lf 352291) (lf 11953940565911115726914) (lf 15637995687) (lf 13087408144)))) (node (node (node (node (lf 1597575) (lf 113259898847256) (lf 1597575) (lf 1597575)) (lf 1026919682631073954) (lf 927851487757353094) (lf 15839346858)) (node (node (lf 25840603750411) (lf 933923) (lf 25840603750411) (lf 25840603750411)) (lf 3154436111) (lf 114363102445710) (lf 1711436585662906428)) (node (node (lf 17044108140563) (lf 16107724912) (lf 17044108140563) (lf 17044108140563)) (lf 12416622771) (lf 14564368533) (lf 3326259)) (node (lf 51129237069845) (lf 68723570810909) (lf 123709890977949) (lf 3342697))) (node (node (node (lf 4764917767) (lf 13087506460) (lf 4764917767) (lf 4764917767)) (lf 7046897705) (lf 14564335817) (lf 647215)) (node (node (lf 113810124955783) (lf 11677876270) (lf 113810124955783) (lf 113810124955783)) (lf 62125695688721) (lf 123709085573325) (lf 3326211)) (node (node (lf 86871620378770) (lf 1876054) (lf 86871620378770) (lf 86871620378770)) (lf 1515577) (lf 5973401625) (lf 3473729)) (node (lf 10671546511) (lf 139100905906333) (lf 9298154428528259072156) (lf 3178869))) (node (node (node (lf 900812294115631238) (lf 10603749406) (lf 900812294115631238) (lf 900812294115631238)) (lf 11745468587) (lf 1679437) (lf 132506990543024)) (node (node (lf 14027202705) (lf 12482797626) (lf 14027202705) (lf 14027202705)) (lf 132503030849681) (lf 8855446076609906966672) (lf 3375385)) (node (node (lf 50031738724379) (lf 16108003440) (lf 50031738724379) (lf 50031738724379)) (lf 106115288604825) (lf 1558296054712582170) (lf 3359055)) (node (lf 15100780689) (lf 106115490054320) (lf 860261) (lf 3539325))) (node (node (node (lf 13624369291) (lf 12483584058) (lf 13624369291) (lf 13624369291)) (lf 7315234829) (lf 14027432077) (lf 139104664330421)) (node (node (lf 14161207443) (lf 123158187999296) (lf 14161207443) (lf 14161207443)) (lf 63225610002451) (lf 5973385299) (lf 3227941)) (node (lf 120407060603019) (lf 103366643826842) (lf 51133398294557) (lf 3318163)) (node (lf 1400995) (lf 1679561) (lf 1630375) (lf 123154966773776)))) (node (node (node (node (lf 1335443) (lf 15369175064) (lf 1335443) (lf 1335443)) (lf 10846892702916925472774) (lf 7047028807) (lf 68726792233005)) (node (node (lf 43433863667727) (lf 11677384750) (lf 43433863667727) (lf 43433863667727)) (lf 97318524477583) (lf 44535523155985) (lf 139104664395965)) (node (node (lf 30238247673863) (lf 16913031292) (lf 30238247673863) (lf 30238247673863)) (lf 12685090997) (lf 48934106587159) (lf 3506487)) (node (lf 12684861595) (lf 106115557187741) (lf 121510733389981) (lf 3211631))) (node (node (node (lf 10134610055) (lf 123155772080156) (lf 10134610055) (lf 10134610055)) (lf 15637749927) (lf 1663051) (lf 7584194641)) (node (node (lf 7600770206283894702214) (lf 548918) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 62126769446953) (lf 132505178595529) (lf 3514795)) (node (node (lf 48932092846103) (lf 123159932829786) (lf 48932092846103) (lf 48932092846103)) (lf 35737953558553) (lf 5973286937) (lf 3178821)) (node (lf 12953313437) (lf 9298010295745849426076) (lf 1585320401323098192) (lf 3408249))) (node (node (node (lf 2885787659) (lf 119857371365406) (lf 2885787659) (lf 2885787659)) (lf 11745452171) (lf 5167996941) (lf 1666395641519816754)) (node (node (lf 3422724115) (lf 119859250413626) (lf 3422724115) (lf 3422724115)) (lf 132504104607913) (lf 63227757764691) (lf 3244315)) (node (node (lf 50029859659787) (lf 16913309820) (lf 50029859659787) (lf 50029859659787)) (lf 33539064487979) (lf 121510733373595) (lf 3342675)) (node (lf 15101075609) (lf 680003) (lf 1908965) (lf 86871082516496))) (node (node (node (lf 42333143965709) (lf 1335363) (lf 42333143965709) (lf 42333143965709)) (lf 12685025453) (lf 5436465223) (lf 1135041811574325428)) (node (node (lf 7748434236364146507923) (lf 12885835840) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 102816485367955) (lf 6241853525) (lf 3162407)) (node (lf 102815008776331) (lf 35738222026805) (lf 68725987057749) (lf 3490145)) (node (lf 368681) (lf 1876173) (lf 7584161833) (lf 9664610320)))) (node (node (node (node (lf 1006706695) (lf 86871887822876) (lf 1006706695) (lf 1006706695)) (lf 783718705347707014) (lf 7047159881) (lf 16175177901)) (node (node (lf 113809185431687) (lf 13087653934) (lf 113809185431687) (lf 113809185431687)) (lf 96768768688270) (lf 53331750412305) (lf 139104597278908)) (node (node (lf 47832446984211) (lf 13825253454) (lf 47832446984211) (lf 47832446984211)) (lf 16443154581) (lf 1540278906820018198) (lf 3391803)) (node (lf 1302559) (lf 103916399599773) (lf 139103322218701) (lf 3342703))) (node (node (node (lf 13355901063) (lf 10469916700) (lf 13355901063) (lf 13355901063)) (lf 15637881001) (lf 120410416455883) (lf 7583965233)) (node (node (lf 44533509398537) (lf 14630469686) (lf 44533509398537) (lf 44533509398537)) (lf 106114751783085) (lf 132505178595473) (lf 3326221)) (node (node (lf 7969822186296669536392) (lf 14630666330) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953542169) (lf 123159866671256) (lf 3293509)) (node (lf 15100797081) (lf 1441187618913452080) (lf 193520556769360) (lf 3539321))) (node (node (node (lf 2885902347) (lf 131951999451166) (lf 2885902347) (lf 2885902347)) (lf 4094009387) (lf 7315628109) (lf 8389566579)) (node (node (lf 3422773267) (lf 131953878499386) (lf 3422773267) (lf 3422773267)) (lf 8855234388183685070992) (lf 63228026183699) (lf 3359007)) (node (lf 85232590957988797898440714) (lf 1414163272303001626) (lf 120960977551514) (lf 3490135)) (node (lf 1008911880251736208) (lf 1728707) (lf 15638225095) (lf 9664118800))) (node (node (node (lf 1171471) (lf 704547) (lf 1171471) (lf 1171471)) (lf 8707709976289488486540) (lf 5302181903) (lf 206715971502136)) (node (node (lf 10182981059645553156114) (lf 704579) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 3825639475) (lf 6241820693) (lf 3244331)) (node (lf 120409073868939) (lf 33539064504349) (lf 68725987057693) (lf 3195235)) (node (lf 1417379) (lf 47834058006599) (lf 16175145129) (lf 10200834072))))) (node (node (node (node (node (lf 1138823) (lf 105563317338136) (lf 1138823) (lf 1138823)) (lf 1482925) (lf 113812943986823) (lf 15235375275)) (node (node (lf 25840603766799) (lf 15033720928) (lf 25840603766799) (lf 25840603766799)) (lf 3288719375) (lf 114363102478534) (lf 68726792364093)) (node (node (lf 117110136316053) (lf 15033983072) (lf 117110136316053) (lf 117110136316053)) (lf 7852204085) (lf 14295916693) (lf 3244337)) (node (lf 8043618171440365453450) (lf 35738221912093) (lf 123709890978005) (lf 3211625))) (node (node (node (lf 2617368583) (lf 102265050841116) (lf 2617368583) (lf 2617368583)) (lf 3825606697) (lf 14564270279) (lf 9298240007367613317292)) (node (node (lf 113810124955787) (lf 11677769774) (lf 113810124955787) (lf 113810124955787)) (lf 35737416622121) (lf 53331750363153) (lf 3195139)) (node (node (lf 84023517546404981246148614) (lf 14630469718) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1396146674501828630) (lf 6510288983) (lf 3375425)) (node (lf 157232243326990) (lf 139101174472877) (lf 8265136760400524181660) (lf 3424627))) (node (node (node (lf 22541666230281) (lf 10603642910) (lf 22541666230281) (lf 22541666230281)) (lf 32438747488267) (lf 13893197963) (lf 132506789224625)) (node (node (lf 11879456911) (lf 933942) (lf 11879456911) (lf 11879456911)) (lf 132503030849705) (lf 132506252353681) (lf 3277077)) (node (node (lf 32437539397651) (lf 15033319520) (lf 32437539397651) (lf 32437539397651)) (lf 3825541145) (lf 51133398212635) (lf 3457353)) (node (lf 12953297049) (lf 12953559225) (lf 1859683) (lf 3416479))) (node (node (node (lf 11476787339) (lf 442403) (lf 11476787339) (lf 11476787339)) (lf 7315267629) (lf 15906480331) (lf 8389566549)) (node (node (lf 14161191059) (lf 113262583201856) (lf 14161191059) (lf 14161191059)) (lf 63225878454323) (lf 116562394103954) (lf 3522847)) (node (lf 102814874558611) (lf 102816351084699) (lf 68725987057755) (lf 3490139)) (node (lf 417827) (lf 1646787) (lf 1859783) (lf 113259361976336)))) (node (node (node (node (lf 1204363) (lf 10201251864) (lf 1204363) (lf 1204363)) (lf 1368103) (lf 1646665) (lf 15168258218)) (node (node (lf 43432789794827) (lf 1335410) (lf 43432789794827) (lf 43432789794827)) (lf 11142049619144025096206) (lf 113813011087502) (lf 1711436585126035516)) (node (node (lf 47830433718291) (lf 933955) (lf 47830433718291) (lf 47830433718291)) (lf 12685058227) (lf 16443482325) (lf 3359031)) (node (lf 51131384569877) (lf 68723570745373) (lf 139103053766869) (lf 3244397))) (node (node (node (lf 4765048839) (lf 113260167282716) (lf 4765048839) (lf 4765048839)) (lf 11879653543) (lf 15638077641) (lf 201218144714798)) (node (node (lf 113811198697607) (lf 138550143057966) (lf 113811198697607) (lf 113811198697607)) (lf 35737416605713) (lf 132505178595533) (lf 3350935)) (node (node (lf 83573018345606) (lf 16107044950) (lf 83573018345606) (lf 83573018345606)) (lf 35737953558581) (lf 6510288981) (lf 3506497)) (node (lf 87421510402190) (lf 7084401006900703232156) (lf 9298167940976408625308) (lf 3309941))) (node (node (node (lf 1138699) (lf 13087522846) (lf 1138699) (lf 1138699)) (lf 12550774955) (lf 5436448843) (lf 132506722107568)) (node (node (lf 1204243) (lf 13087752250) (lf 1204243) (lf 1204243)) (lf 132504104607917) (lf 8855446076609906933904) (lf 3424537)) (node (node (lf 32437673615379) (lf 933989) (lf 32437673615379) (lf 32437673615379)) (lf 105565532881064) (lf 1558295504352788506) (lf 3293521)) (node (lf 15101075613) (lf 1597507) (lf 893029) (lf 3383707))) (node (node (node (lf 13624500363) (lf 12885426211) (lf 13624500363) (lf 13624500363)) (lf 11879686315) (lf 15906611405) (lf 138554908639444)) (node (node (lf 12013756563) (lf 12885729344) (lf 12013756563) (lf 12013756563)) (lf 92484965266054652776169490) (lf 6241820755) (lf 3260709)) (node (lf 120409073885339) (lf 103366643761306) (lf 68725718605901) (lf 3375457)) (node (lf 1466531) (lf 1745097) (lf 127558517047462) (lf 9664503824)))) (node (node (node (node (lf 1597587) (lf 131951596797976) (lf 1597587) (lf 1597587)) (lf 10846928731713944436742) (lf 5973352521) (lf 13429734148748914294828)) (node (node (lf 81605370723237347941498886) (lf 102266258800686) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 96218744414351) (lf 53331750412361) (lf 139104127525053)) (node (node (lf 47832447000599) (lf 13825130574) (lf 47832447000599) (lf 47832447000599)) (lf 16443187381) (lf 1540279456911474758) (lf 3522871)) (node (lf 14832345243) (lf 139101174472891) (lf 139103053766813) (lf 3244399))) (node (node (node (lf 11208351879) (lf 10469810204) (lf 11208351879) (lf 11208351879)) (lf 12416589993) (lf 50033081294923) (lf 7584194609)) (node (node (lf 7600842263877932630150) (lf 1597494) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 62126769446929) (lf 114912858284177) (lf 3547567)) (node (node (lf 10330573028832560988180) (lf 14630559834) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 4362543159) (lf 123709622493337) (lf 3195205)) (node (lf 15100797085) (lf 9298023808193998979228) (lf 1585320401323098192) (lf 3424633))) (node (node (node (lf 1812062219) (lf 123155906297886) (lf 1812062219) (lf 1812062219)) (lf 12550758539) (lf 6241787981) (lf 1666395641519685682)) (node (node (lf 1812127763) (lf 123157785346106) (lf 1812127763) (lf 1812127763)) (lf 132503030800529) (lf 63228026200147) (lf 3391773)) (node (node (lf 50031738740763) (lf 16107061360) (lf 50031738740763) (lf 50031738740763)) (lf 33539064487963) (lf 120410684874907) (lf 3359063)) (node (lf 15101075601) (lf 811075) (lf 1941733) (lf 9663963152))) (node (node (node (lf 9887797121270329483274) (lf 1597603) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 15906250925) (lf 5436465167) (lf 7852597337)) (node (node (lf 1220629) (lf 138551351017536) (lf 1220629) (lf 1220629)) (lf 102266662445218) (lf 7852466261) (lf 3211559)) (node (lf 120407194820747) (lf 35738222026797) (lf 53332555767837) (lf 3514795)) (node (lf 434217) (lf 1876181) (lf 7047028777) (lf 138548129792016)))) (node (node (node (node (lf 1543577607) (lf 10469269532) (lf 1543577607) (lf 1543577607)) (lf 1384489) (lf 5973286921) (lf 16980484301)) (node (node (lf 96217938927759) (lf 113261375242286) (lf 96217938927759) (lf 96217938927759)) (lf 96768768655502) (lf 62127843434513) (lf 139104060407996)) (node (node (lf 30238650327047) (lf 15369617486) (lf 30238650327047) (lf 30238650327047)) (lf 9002857885867424759956) (lf 1777753) (lf 3440955)) (node (lf 17044242358287) (lf 139100906021037) (lf 123709890863261) (lf 3457393))) (node (node (node (lf 13356032135) (lf 138548935098396) (lf 13356032135) (lf 13356032135)) (lf 15637749897) (lf 13893214411) (lf 13577312604388730732592)) (node (node (lf 10035244958226898321416) (lf 15033172022) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 97318524526737) (lf 132506252353741) (lf 3244303)) (node (node (lf 1269787) (lf 138553095848026) (lf 1269787) (lf 1269787)) (lf 4362543157) (lf 119311240331416) (lf 3342661)) (node (lf 12953313425) (lf 175926223011896) (lf 1585320401323098192) (lf 3187075))) (node (node (node (lf 5033385995) (lf 10604134430) (lf 5033385995) (lf 5033385995)) (lf 3020251149) (lf 6241755149) (lf 7852679253)) (node (node (lf 5570256915) (lf 12483182650) (lf 5570256915) (lf 5570256915)) (lf 8855301943827363070096) (lf 102157552558725185994768402) (lf 3408159)) (node (lf 87421711769747) (lf 1414163272302936090) (lf 120410617757850) (lf 3539287)) (node (lf 1008911880117485712) (lf 1859779) (lf 15638225063) (lf 102264245534736))) (node (node (node (lf 17043571204107) (lf 1335382) (lf 17043571204107) (lf 17043571204107)) (lf 1433647) (lf 12322785372643846045710) (lf 206715971371064)) (node (node (lf 99516071190675) (lf 1597526) (lf 99516071190675) (lf 99516071190675)) (lf 4094074931) (lf 7852433429) (lf 3309867)) (node (lf 6862900449933387776138) (lf 33539064438813) (lf 68725718556701) (lf 3228003)) (node (lf 1482915) (lf 43435608825863) (lf 1080992018976014504) (lf 10939990040))))) (node (node (node (node (node (lf 1204359) (lf 10201096216) (lf 1204359) (lf 1204359)) (lf 1876141) (lf 13490512007) (lf 15839543498)) (node (node (lf 43432789811215) (lf 16107044899) (lf 43432789811215) (lf 43432789811215)) (lf 3154468903) (lf 936862535504150670) (lf 1711436585663037532)) (node (node (lf 117110136348821) (lf 1876163) (lf 117110136348821) (lf 117110136348821)) (lf 4094074901) (lf 14832836821) (lf 3162419)) (node (lf 8043618172539877081226) (lf 68723839311917) (lf 123709890977997) (lf 3228009))) (node (node (node (lf 4764852231) (lf 105563585773596) (lf 4764852231) (lf 4764852231)) (lf 7046832169) (lf 15638012103) (lf 925775)) (node (node (lf 113811198697611) (lf 15369355310) (lf 113811198697611) (lf 113811198697611)) (lf 35737416622097) (lf 62128917192721) (lf 3227907)) (node (node (lf 87421443301523) (lf 15033172054) (lf 87421443301523) (lf 87421443301523)) (lf 1396146674501730326) (lf 53332287348761) (lf 3408193)) (node (lf 1288046537603203086) (lf 139101174472861) (lf 9298167940976811344028) (lf 3506547))) (node (node (node (lf 40133852274697) (lf 102265185058846) (lf 40133852274697) (lf 40133852274697)) (lf 10994466657705893576714) (lf 14698504331) (lf 132506990739664)) (node (node (lf 14026940559) (lf 16912449590) (lf 14026940559) (lf 14026940559)) (lf 106114751783057) (lf 8265082710607389065360) (lf 3326229)) (node (node (lf 32437539397643) (lf 138553498501216) (lf 32437539397643) (lf 32437539397643)) (lf 94298575369917379513745432) (lf 1558296054712647754) (lf 3162443)) (node (lf 15100780697) (lf 12953559217) (lf 1594329250314862626) (lf 3441021))) (node (node (node (lf 13624270987) (lf 1335350) (lf 13624270987) (lf 13624270987)) (lf 4094009357) (lf 14832771277) (lf 8389566517)) (node (node (lf 10403111059) (lf 12885606464) (lf 10403111059) (lf 10403111059)) (lf 32439284424723) (lf 119860928987282) (lf 3178789)) (node (lf 120407060603027) (lf 846779546229620890) (lf 53332555816989) (lf 3539291)) (node (lf 811043) (lf 1679555) (lf 1859751) (lf 9664380944)))) (node (node (node (node (lf 1335435) (lf 119856968712216) (lf 1335435) (lf 1335435)) (lf 30239724216359) (lf 5436416071) (lf 1941613)) (node (node (lf 25840603750407) (lf 16912449571) (lf 25840603750407) (lf 25840603750407)) (lf 97318524510375) (lf 1712209) (lf 139104664527069)) (node (node (lf 30238650343447) (lf 1597554) (lf 30238650343447) (lf 30238650343447)) (lf 12148170901) (lf 16443416725) (lf 3408183)) (node (lf 10478164998020038606868) (lf 106115557187765) (lf 121510733455517) (lf 3309933))) (node (node (node (lf 9597689991) (lf 10469687324) (lf 9597689991) (lf 9597689991)) (lf 12416524455) (lf 15638143177) (lf 1974385)) (node (node (lf 113811198828687) (lf 12482723894) (lf 113811198828687) (lf 113811198828687)) (lf 62126769446957) (lf 114912858316945) (lf 3449251)) (node (node (lf 86871620378758) (lf 933974) (lf 86871620378758) (lf 86871620378758)) (lf 3825655861) (lf 6510288969) (lf 3522881)) (node (lf 10671595673) (lf 9298023808194401697948) (lf 1843297) (lf 3252619))) (node (node (node (lf 1006739467) (lf 113260301500446) (lf 1006739467) (lf 1006739467)) (lf 102816082649227) (lf 6241755211) (lf 64329148424243)) (node (node (lf 1543675923) (lf 113262180548666) (lf 1543675923) (lf 1543675923)) (lf 132503030833297) (lf 8855446076609772716176) (lf 3490073)) (node (node (lf 50029859659795) (lf 1876082) (lf 50029859659795) (lf 50029859659795)) (lf 101716906541208) (lf 121510733439179) (lf 3162451)) (node (lf 12953264273) (lf 581699) (lf 958565) (lf 83572547584016))) (node (node (node (lf 15944059559947) (lf 12886237248) (lf 15944059559947) (lf 15944059559947)) (lf 12684992683) (lf 1695823) (lf 138554908639412)) (node (node (lf 14161240211) (lf 15369502784) (lf 14161240211) (lf 14161240211)) (lf 92487031301390908245950482) (lf 7852433491) (lf 3309861)) (node (lf 102815008776339) (lf 102816283967642) (lf 51133398229021) (lf 3408225)) (node (lf 1859747) (lf 1876169) (lf 1908841) (lf 15369109520)))) (node (node (node (node (lf 873787397950750854) (lf 10201481240) (lf 873787397950750854) (lf 873787397950750854)) (lf 11745435815) (lf 7047094345) (lf 16980517101)) (node (node (lf 113809185431691) (lf 105564793733166) (lf 113809185431691) (lf 113809185431691)) (lf 96768768688294) (lf 44535523123217) (lf 139104597410012)) (node (node (lf 30238650327059) (lf 119860592590926) (lf 30238650327059) (lf 30238650327059)) (lf 12685058197) (lf 1540279456911474710) (lf 3211577)) (node (lf 14832607389) (lf 103916399665309) (lf 139103322218709) (lf 3285391))) (node (node (node (lf 13355835527) (lf 15369207836) (lf 13355835527) (lf 13355835527)) (lf 11879653513) (lf 50033081278475) (lf 7584161873)) (node (node (lf 1187857) (lf 13825065014) (lf 1187857) (lf 1187857)) (lf 91882494649641645491191848) (lf 132506252353743) (lf 3383707)) (node (node (lf 10330573028832560988168) (lf 15369715802) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 3825655849) (lf 123709622395033) (lf 3227973)) (node (lf 10671562897) (lf 1581121) (lf 193520556802136) (lf 3449251))) (node (node (node (lf 2885804043) (lf 10604027934) (lf 2885804043) (lf 2885804043)) (lf 6862972516324592599178) (lf 7315529805) (lf 1666395090623021106)) (node (node (lf 3422740499) (lf 12483076154) (lf 3422740499) (lf 3422740499)) (lf 132504104607889) (lf 63228026216531) (lf 3490077)) (node (node (lf 50031738707979) (lf 138554572243056) (lf 50031738707979) (lf 50031738707979)) (lf 32439015923739) (lf 120960977617098) (lf 3408215)) (node (lf 864778000343957648) (lf 1630403) (lf 2007269) (lf 10939924496))) (node (node (node (lf 918820095555379338) (lf 13825064995) (lf 918820095555379338) (lf 918820095555379338)) (lf 15906349229) (lf 5302214727) (lf 7852466233)) (node (node (lf 29139004497941) (lf 13825065027) (lf 29139004497941) (lf 29139004497941)) (lf 98968060313746) (lf 5973385237) (lf 3309863)) (node (lf 120409073901723) (lf 35738222026781) (lf 68725987057741) (lf 3539297)) (node (lf 10773348927599370633250) (lf 1026937276964864194) (lf 13282160193960214593576) (lf 85772107743256)))) (node (node (node (node (lf 2617319431) (lf 10940022812) (lf 2617319431) (lf 2617319431)) (lf 3288670247) (lf 7047028745) (lf 16980484269)) (node (node (lf 113810124972175) (lf 11677646894) (lf 113810124972175) (lf 113810124972175)) (lf 96218677297294) (lf 62128917192781) (lf 1139544861982818492)) (node (node (lf 47830836371463) (lf 131955220676686) (lf 47830836371463) (lf 47830836371463)) (lf 31339772796951) (lf 53332287348821) (lf 3506491)) (node (lf 1288046537603203086) (lf 139100906021021) (lf 139103322218653) (lf 3482023))) (node (node (node (lf 7305658333200028598407) (lf 10603487262) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8560118009301034123400) (lf 14698520779) (lf 132507057856721)) (node (node (lf 10035389090457605750796) (lf 827446) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 132503030849709) (lf 132505178579089) (lf 3457297)) (node (node (lf 17044376608779) (lf 15033213024) (lf 17044376608779) (lf 17044376608779)) (lf 35737953443865) (lf 123159866572952) (lf 3162439)) (node (lf 15100797073) (lf 175926223011888) (lf 15101305041) (lf 3219847))) (node (node (node (lf 5033517067) (lf 138549069316126) (lf 5033517067) (lf 5033517067)) (lf 7315234859) (lf 7315496973) (lf 7852679221)) (node (node (lf 5570453523) (lf 138550948364346) (lf 5570453523) (lf 5570453523)) (lf 1466419) (lf 102158438020455122562727954) (lf 3440927)) (node (lf 87421711769739) (lf 1414162721943142426) (lf 1810525) (lf 3359067)) (node (lf 1335331) (lf 630857) (lf 1908935) (lf 105562780467216))) (node (node (node (lf 43431850270731) (lf 14630469667) (lf 43431850270731) (lf 43431850270731)) (lf 26941189349415) (lf 114912858300615) (lf 206715166064696)) (node (node (lf 117108257235091) (lf 14630469699) (lf 117108257235091) (lf 117108257235091)) (lf 3557187605) (lf 14564368595) (lf 3326251)) (node (lf 8043492070650799079562) (lf 68723570860077) (lf 68725718491165) (lf 3309923)) (node (lf 1417385) (lf 47834057990151) (lf 15906660555) (lf 95667712540696))))) (node (node (node (node (node (lf 1335431) (lf 13087473688) (lf 1335431) (lf 1335431)) (lf 1876149) (lf 13893165191) (lf 15839543466)) (node (node (lf 43433863553039) (lf 16107462768) (lf 43433863553039) (lf 43433863553039)) (lf 3154468879) (lf 114363102478478) (lf 1711436585663037500)) (node (node (lf 1237015) (lf 16107044931) (lf 1237015) (lf 1237015)) (lf 7852236853) (lf 16443449557) (lf 3309875)) (node (lf 1286173) (lf 68723839311901) (lf 139103322218715) (lf 3309929))) (node (node (node (lf 2617434119) (lf 10469531676) (lf 2617434119) (lf 2617434119)) (lf 3825541129) (lf 13490512009) (lf 925743)) (node (node (lf 96217938911367) (lf 131953073193006) (lf 96217938911367) (lf 96217938911367)) (lf 62126769446959) (lf 101553901350691461298487368) (lf 3293443)) (node (node (lf 87421443301511) (lf 827478) (lf 87421443301511) (lf 87421443301511)) (lf 1396146124410372118) (lf 5973401673) (lf 3440961)) (node (lf 10671579279) (lf 139100905971869) (lf 9298167940976811278492) (lf 3539315))) (node (node (node (lf 92919001325703) (lf 105563719991326) (lf 92919001325703) (lf 92919001325703)) (lf 102816082665643) (lf 8043708269824413548682) (lf 132506990739632)) (node (node (lf 11879456905) (lf 105565599039546) (lf 11879456905) (lf 11879456905)) (lf 132504104607919) (lf 8855378520966094717072) (lf 3211543)) (node (node (lf 50029725442059) (lf 16107044965) (lf 50029725442059) (lf 50029725442059)) (lf 106115288703129) (lf 1558296054712647706) (lf 3342667)) (node (lf 12953297041) (lf 12953526449) (lf 827491) (lf 3506557))) (node (node (node (lf 11476885643) (lf 12482723875) (lf 11476885643) (lf 11476885643)) (lf 7315365933) (lf 15906513101) (lf 112434676543674628493180980)) (node (node (lf 12013723795) (lf 119859653066816) (lf 12013723795) (lf 12013723795)) (lf 63225878470707) (lf 1744981) (lf 3195173)) (node (lf 102814874558603) (lf 103366643826858) (lf 68725718605909) (lf 3244381)) (node (lf 1368227) (lf 1745091) (lf 15235342503) (lf 119856431841296)))) (node (node (node (node (lf 1597579) (lf 123155503644696) (lf 1597579) (lf 1597579)) (lf 30239724199943) (lf 5973286983) (lf 68727060930637)) (node (node (lf 43432789794823) (lf 16912769148) (lf 43432789794823) (lf 43432789794823)) (lf 97318524510351) (lf 53331750412365) (lf 139104664527037)) (node (node (lf 47830836387863) (lf 16912449603) (lf 47830836387863) (lf 47830836387863)) (lf 16443154611) (lf 9003002018649834406036) (lf 3424567)) (node (lf 10478164998020038606860) (lf 106115557187757) (lf 139103053766861) (lf 3342701))) (node (node (node (lf 11208302727) (lf 119857237147676) (lf 11208302727) (lf 11208302727)) (lf 11342766217) (lf 15638012041) (lf 7584194665)) (node (node (lf 6420178585566483398790) (lf 12885426230) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 35737416572945) (lf 123709085573321) (lf 3482023)) (node (node (lf 1253401) (lf 16912449622) (lf 1253401) (lf 1253401)) (lf 35737953558569) (lf 6510288921) (lf 3547567)) (node (lf 10671595665) (lf 9298023808194401632412) (lf 53332555800657) (lf 3375481))) (node (node (node (lf 1812045835) (lf 10603905054) (lf 1812045835) (lf 1812045835)) (lf 12550791339) (lf 7315497035) (lf 1666395641519816786)) (node (node (lf 1812111379) (lf 12482953274) (lf 1812111379) (lf 1812111379)) (lf 106114751733905) (lf 1728595) (lf 3522841)) (node (node (lf 32437673615371) (lf 16912449637) (lf 32437673615371) (lf 32437673615371)) (lf 1531963) (lf 121510733439131) (lf 3277139)) (node (lf 15100747921) (lf 614467) (lf 1876195) (lf 85771570872336))) (node (node (node (lf 24740957921293) (lf 1597475) (lf 24740957921293) (lf 24740957921293)) (lf 15906218155) (lf 5436465227) (lf 134705476960436)) (node (node (lf 14161436819) (lf 131954281152576) (lf 14161436819) (lf 14161436819)) (lf 92487031319405306755432466) (lf 5704933397) (lf 3326245)) (node (lf 120407194820755) (lf 1548349) (lf 68725718605853) (lf 3440993)) (node (lf 368675) (lf 1745101) (lf 7584161865) (lf 131951059927056)))) (node (node (node (node (lf 1105927) (lf 138548666662936) (lf 1105927) (lf 1105927)) (lf 11745419399) (lf 5436416009) (lf 16175177933)) (node (node (lf 96216999387271) (lf 11677491246) (lf 96216999387271) (lf 96216999387271)) (lf 792729753094504590) (lf 62128917192783) (lf 139104597409980)) (node (node (lf 47830836371475) (lf 123159127523406) (lf 47830836371475) (lf 47830836371475)) (lf 16443220149) (lf 1540279456911376406) (lf 3359035)) (node (lf 8117414155484147122316) (lf 139100906021045) (lf 123709890928797) (lf 3309935))) (node (node (node (lf 11208417415) (lf 131951865233436) (lf 11208417415) (lf 11208417415)) (lf 15637815465) (lf 12175202411205714526218) (lf 7584161841)) (node (node (lf 44533509398541) (lf 704566) (lf 44533509398541) (lf 44533509398541)) (lf 91882494582086001678942224) (lf 123709085573265) (lf 3391755)) (node (node (lf 10330573028832560971784) (lf 131956025983066) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 3825655833) (lf 123159866671304) (lf 3260741)) (node (lf 12953313433) (lf 35738222010417) (lf 193520556802128) (lf 3506553))) (node (node (node (lf 5033287691) (lf 15369224222) (lf 5033287691) (lf 5033287691)) (lf 3288703019) (lf 5436448781) (lf 2007157)) (node (node (lf 5570224147) (lf 15369453626) (lf 5570224147) (lf 5570224147)) (lf 7084346957107568115856) (lf 63227757748243) (lf 3522845)) (node (node (lf 85231410240267290920763402) (lf 16912449650) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 1414163272303001642) (lf 120960977617050) (lf 3424599)) (node (lf 1008893188419813520) (lf 1663171) (lf 1908963) (lf 95667175669776))) (node (node (node (lf 918828891648401546) (lf 13825761358) (lf 918828891648401546) (lf 918828891648401546)) (lf 15906218125) (lf 5302214671) (lf 206715971502168)) (node (node (lf 10182981059645284720658) (lf 13826023502) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 1482805) (lf 7852499029) (lf 3326247)) (node (lf 120409073868947) (lf 68723839311931) (lf 53332555702301) (lf 3162467)) (node (lf 1384611) (lf 1630279) (lf 16175145161) (lf 86871619387416)))) (node (node (node (node (lf 4764803079) (lf 95667980976156) (lf 4764803079) (lf 4764803079)) (lf 3825541159) (lf 99135754527527676485877768) (lf 139104396091597)) (node (node (lf 113811198713999) (lf 119858445107246) (lf 113811198713999) (lf 113811198713999)) (lf 1450033) (lf 53331750395921) (lf 3162371)) (node (node (lf 47832447049751) (lf 13825359950) (lf 47832447049751) (lf 47832447049751)) (lf 11437233557518980268054) (lf 5973401685) (lf 3522875)) (node (lf 157232243359766) (lf 139101174472885) (lf 139103053717661) (lf 3359091))) (node (node (node (lf 1122313) (lf 10940039198) (lf 1122313) (lf 1122313)) (lf 1400875) (lf 14698537163) (lf 132507057856689)) (node (node (lf 10035389090457605750792) (lf 1876022) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 106114751783081) (lf 132506252353737) (lf 3522833)) (node (node (lf 32437673631771) (lf 15369764960) (lf 32437673631771) (lf 32437673631771)) (lf 4362543145) (lf 1794139) (lf 3211591)) (node (lf 15101075615) (lf 175926222979120) (lf 15101272273) (lf 3375485))) (node (node (node (lf 80396297311661228071944203) (lf 11677319203) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 4094042157) (lf 14027432139) (lf 68727329415253)) (node (node (lf 10403094675) (lf 12885450816) (lf 10403094675) (lf 10403094675)) (lf 32439284441139) (lf 120410819158163) (lf 3473695)) (node (lf 102815008792731) (lf 103916399648939) (lf 53332555817045) (lf 3391835)) (node (lf 319523) (lf 696393) (lf 1908903) (lf 9664225296))) (node (node (node (lf 17043571204103) (lf 14631067738) (lf 17043571204103) (lf 17043571204103)) (lf 3288719403) (lf 114912858300559) (lf 2072701)) (node (node (lf 99516339658901) (lf 14631329882) (lf 99516339658901) (lf 99516339658901)) (lf 7852171315) (lf 14832804051) (lf 3359023)) (node (lf 8043618172539944263826) (lf 68723570860061) (lf 105180088500219139439820828) (lf 3342691)) (node (lf 1482921) (lf 12027628456416746422278) (lf 15906660523) (lf 10200989720))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaa615482b31129 0xaa43eb82a70fb9 0x256621483f48553 0x256e2458421090d) (w 0x1c8c36cc7cb0db1 0x1c8a4afc19f12bb 0x25741de49618f96 0x2596297881292c7)) (q (w 0x54c0cf49679282 0x25ae03180ae92d3 0x121a4b6c0e506d1 0x25c604f896f895a) (w 0xefc396c6b30e59 0xefc358872a92e7 0x1ed43d949758dc2 0x19e44bcc72712ef))) (q (q (w 0x1ee24bec3bf12f7 0x25fe371867b0d66 0x1dba37fc7cb0dfd 0x1ece3d989818f6a) (w 0x261633d89838b72 0x1eba4c3c6d90ed5 0x1f2c3b549898f96 0x26364c385b89317)) (q (w 0x1dac38bc7cb0e2d 0x12943e8498f86b6 0x1da4376499190b2 0x264e1f081f50e72) (w 0x265633d8979077d 0x22724cbc98d033d 0x262438549998c4e 0x266e21f85549313)))) (q (q (q (w 0x26761eb83db0c09 0x12244cfc45f12b1 0x12b425983f49343 0x1b8e35986e29347) (w 0x20da4d2c24f0539 0x16e24d3c9370aca 0x122a4d4c3bf0c72 0x47c4b449ab87ee)) (q (w 0x26be1ba8836935b 0x6824d8c4a50b71 0x268424549b382a6 0x15940d6882c9343) (w 0x148c29789231016 0x12224dac5b90b6e 0x1eec38249b7896e 0x7d417686e50e0b))) (q (q (w 0x26e6199832085db 0x18224ddc3770771 0xaf430c829900ca 0x4340d149bd8492) (w 0x270638b8722937f 0xddc1dd89c386ae 0x271e36e81a2938b 0x27260e181c511d1)) (q (w 0x239c474858711e5 0x273630a86449397 0x273e417843f1055 0x1fd24e8c1d11049) (w 0x1eb439a49d38396 0x15fe2bf83e10ece 0x68a4eac6150c09 0x27661de89d792ba))))) (q (q (q (q (w 0x1cda4edc3470411 0x1db24eec6c30f2a 0x16dc4efc7c10f86 0x23ec43d801493c3) (w 0x224405688b493c7 0x279e050801493cb 0x27a644888b310ca 0x223c48889e71155)) (q (w 0x27ae35a87be93cf 0x1cac4f6c7730ee1 0x1c3a4f8c5b713df 0x27ce19286ad8d5a) (w 0x1c924fac9870b6d 0xef44fbc7c10f86 0x5940b4801493f3 0x27f63e5875c93f7))) (q (q (w 0x1ac438e49ff8ed6 0x1c663e187189403 0x28043b14a038db6 0x21a44fd88d09403) (w 0x21fc00a49fb9196 0x58c0b3887f91fe 0x1efa4fdc9fb02d6 0x164c4a24a0593fa)) (q (w 0x28264f883bc940f 0x244644789110029 0x21b6470886d0029 0x220e44189030029) (w 0x21a646588690029 0x3de1f089dd01ed 0x27762c284af07e9 0x282e2cc859507e9)))) (q (q (q (w 0xef24edc34913b5 0x2c0bf4a0d93de 0x12a41fa417f8302 0x3c009817a8303) (w 0xf5c1ec85548953 0x28463e5870a941f 0x1c8a509c9790cf5 0x285e1928a159422)) (q (w 0xc9450cc6b10e21 0x175434a4a1b8dc2 0x1ed43ab4a1d8ba6 0x145c510c6dd143f) (w 0x28963e587529447 0x1ab436e4a278f5e 0x1b8450c83269453 0x22cc43280149457))) (q (q (w 0x239419988b690cb 0x28be2c783f4945b 0x28c645d8523116d 0x145c519ca250ed5) (w 0x1f0c3e04a358b6e 0x1b8635886e0946f 0x23a23a9c9610ea5 0x16da51cc8bb0666)) (q (w 0x822358c6b10ee2 0x21ec44e838d057e 0x1dc613888cf1252 0x82251dc0ad0531) (w 0xf8243dc92910f6 0x7ac1b34a3d8e62 0x175434b4a3f83d2 0x28fc4ed8a418ba6)))))) (q (q (q (q (q (w 0x2544447820893b7 0x2164312884c911f 0x290e31385f4947f 0x2916477862511c5) (w 0x1aae0fa86ab0ddd 0xda2377c0e90aad 0x5d40d54a478726 0x5c40b6887e9493)) (q (w 0x93c14a4a4b82ea 0x293e05081aa949b 0x93c3044a5182e2 0x295605681aa94a7) (w 0x1c3252bc2c70791 0xc9c1ac8a598e32 0x1d263e5874894b7 0x1d7a52ec4bf1415))) (q (q (w 0x29863aa8a5f8f86 0x28a40ce4a638a8e 0x217452e8858833b 0x13542a34a5d90ae) (w 0x1c3c3da89c694cb 0x120c03280ae8e1f 0x288c0d149c78912 0xddc1ba883a94cf)) (q (w 0x20e41ba88da94d3 0x207c1c388aa94d7 0x29be31488e294db 0x25d40d14a71912a) (w 0x218444c801494e7 0x23dc43b801490c3 0x20c40a0893090ef 0x10a4216864a94eb)))) (q (q (q (w 0x1abe357879a94ef 0x22723cdc0690c11 0x15bc4984a798a46 0x182253dc831128a) (w 0x188a53ec26d04ea 0x133253fc5d308ce 0x1222540c3eb07de 0x80c1a64a83880e)) (q (w 0xa941df4a8583fa 0x1e8e3da87a2950f 0x1f2c3cf4a898e36 0xd2a545c7230f97) (w 0xb5a1a5c1fd0406 0x27dc1dd4a8d8466 0x2a464fb8688951f 0x1e84549c7c30e19))) (q (q (w 0x27ae4f5879e952b 0x16aa54bc7b30b75 0xf9c507855b02c2 0xf9e1eb83d907ca) (w 0xda254cc48d0911 0x1ec254dc3090622 0x27041ac4a9d946e 0x2a863dd869e953f)) (q (w 0x2a8e0fa80010dca 0x19ea552c5ed0cf1 0x14bc33d4aa78cb6 0x1e863e187a09553) (w 0x24ba555c7cb0f5d 0x1942556c92d0cb2 0xb7435ac6b50f3e 0x203a557c7230f3f))))) (q (q (q (q (w 0x2ac651c81b7066e 0x2172559c1b71015 0x1a7c0004ab58cb2 0x2c095469f8d42) (w 0x14bc2dd46a18006 0x2ade19b83248b77 0x122255cc6a10355 0x1bbc0d54abb8072)) (q (w 0x5cc55c46ef82de 0x2af632c86529573 0x2afe1ab8a59064d 0xeea560c4ff0b55) (w 0x27041ad4ac386de 0x224419988949383 0x2b1e0ba8556958b 0x1c7a564c4b107e9))) (q (q (w 0x183434546b38d66 0x2aa619b8aa88e3f 0x1efa54bc52f152e 0x1a43054acb8e2e) (w 0x10fc2454acd80ce 0x192421584c4959f 0x1943054ad18c8e 0xccc1df4ad380c6)) (q (w 0x2b5e30a860695ab 0x168a56cc03b0535 0xa6256dc69b0a16 0x2b6c34b4add849e) (w 0x195c1b7869895b7 0x2b8630a869495bf 0x2382571c333108d 0xb9c32a4ae58666)))) (q (q (q (w 0x28be2c58a2e95cf 0x141c3374ae98aaa 0x4340ce832295d7 0xc3c34c419d866e) (w 0x2bbe32b869895db 0xd5a578c1770aad 0x2bce55b8a5994b2 0x2bd634d83170d29)) (q (w 0x2bde13782730531 0x2be613682710531 0xa6257dcaf70d36 0xb9c1ac4afd8456) (w 0x28b419b8ab295ff 0x2c0628084e29567 0x1f92581c4b10911 0x17dc3224b05836a))) (q (q (w 0x2c260ba836c960f 0x1a6a585c60d0c89 0xf642ad4b0d8a16 0x1eec3a64b0f87ae) (w 0x136c588c7310e9b 0x1eec3a24b1387c2 0x2c5632c89208e8b 0x17024eec58313b9)) (q (w 0x2b44304b17896a 0x17b42f54b198152 0x2c761c986989637 0x109e21384250479) (w 0x2c7e45382a50fdd 0x2c7a590c27b054e 0xdc0d54b1f8552 0x16141fa4b238152))))))) (q (q (q (q (q (q (w 0x2c9e2c28554964b 0x121a594c37f1049 0x80c16d4b2b815a 0x2cbe13883aa965b) (w 0x1d7a598c4b50c91 0x160c5924a939526 0x2cce294867a964b 0x94414e4b358cb2)) (q (w 0x6062578180966f 0x120a59cc0ad0915 0x1fec00a4b3b896a 0x2a8439847fb900e) (w 0x2a8a550c3e10002 0x5259ec2df05ca 0x12fc1fa41f783ee 0x2d061b7869a967f))) (q (q (w 0x20b25a1c5070d29 0x16d25a2c9230292 0xfbc2d34a0d941a 0x10f42ac45a58b4a) (w 0x10fc24145a78b1e 0x2d262c38698968f 0x22445a5c0830fb1 0x2d3e34c88aa969b)) (q (w 0x16d25a8ca210a29 0x43c0cf4b53930e 0x2d5e3e186da96ab 0xd0e02183430269) (w 0xb9c2a38a930645 0x10d45504a9389aa 0x280c1ad44358866 0x2d6e09f8b5516b3)))) (q (q (q (w 0xeea5aec70f0645 0xc3c3374b5f870e 0x2d8e50983ba96c3 0xdb25b2c17506d1) (w 0x2d9e0ba855b0c06 0x16e25b4c2d10c8d 0x2db628b8b6b9466 0x25a43afcb570ebd)) (q (w 0xfd25abc1530a92 0x192a5b7c5350a66 0x19f45b8c29f0bda 0x2cfa5b9c341077e) (w 0xc5c1b34b3f8976 0x26340d04b75861e 0x2de6042849916ef 0x15225bdc13f033d))) (q (q (w 0x2bf414e4b7d8ac6 0x1a4030848695fb 0x2e064ff85b496ff 0x1dcc3d24b838a8e) (w 0x1d1a5c2c7630c9e 0x421b86a90e42 0x2e2630d8604970f 0x1d625c5c625114d)) (q (w 0xda44494a199432 0x2e3e16e8322971b 0x67c5c8ca290645 0x1d5c4c085b49727) (w 0x260651081a28eaf 0x288c0cf4b958a2a 0x16e25cbc11f1447 0x14bc2da4b998926))))) (q (q (q (q (w 0x1f0c3b685b49737 0xe7440f47c18f82 0x2e762b185651156 0x2d3e2ae8563169e) (w 0xf82081c1030271 0x15742da473b8e76 0x1c2e4c5870a973f 0x1a2a4c5c0a30355)) (q (w 0x12342db49f793ee 0x2e8e0e185a49743 0x1d625d2c9df0d09 0x6e409547598ee6) (w 0x1cb45af412b8356 0x1cbc3894ba78eea 0xfdc24684828e27 0x121c01a84829753))) (q (q (w 0x2eb61bb88949757 0x16d25d7c72b16bd 0xdfc1ac4ba7974e 0x2ece25a8baa9763) (w 0x2ed62db89870341 0x2ede40f81af1081 0x16da5dcc4a50b6d 0x27843454bbb93fe)) (q (w 0x2ef608f819e93c3 0x2efe23584670b81 0xf843bb87bb0e61 0x2f0650f85148e63) (w 0x189444d4bc38ede 0x1cd639a83e0978b 0x1ff25c0cb810a89 0x2b1419b8bc783a2)))) (q (q (q (w 0x10f45934bc99122 0x2f2e0a98548964f 0xeea39cc73907c1 0x1ecc33b4bcd8682) (w 0x157432b85b1179f 0xf825e8c69b0d2e 0xef444a4b119622 0x1d8e3b9876297a7)) (q (w 0xc8a3aec9610eb9 0x4042874961823e 0x2f5604e84cc8203 0x2f1a5ebc9790775) (w 0xdbc1e44bc78a52 0x2f6e2c1899a97b3 0x191a5eec39106d1 0x17b433b4bdf8bda))) (q (q (w 0x2f165e288a697c3 0x2d8a5f1c48d0b71 0x2140d04be58682 0x2fa619883be97cf) (w 0x19aa10cc1e70431 0xf64270466b8baa 0x19be2ea866e89c3 0x1022338c5d50ce1)) (q (w 0x7ac17a440987aa 0x9560f4825485eb 0x138a223c3d7088d 0xf6427244e387b2) (w 0x19b62ea866c89cb 0x267a179c1eb05e5 0x17442fd499f87ae 0x188e2e986228bf7)))))) (q (q (q (q (q (w 0x2c6258fc3b5163d 0xf645804b198146 0x2bae2ea8aea9603 0x9125b0c5d516c1) (w 0x17242fa424583c2 0x199e2e686668beb 0xbba21bc3cf086d 0x78c17542ef83c6)) (q (w 0x184e2e5861285d7 0x136a26ec3d109b9 0x77c10944db87a2 0x8460ef82108427) (w 0x17121ffc3cd07fd 0x172452145c583ca 0x2fae0508b369487 0x2ae252ec84b14b9))) (q (q (w 0x78c1764ab98146 0x2e1e1e78b8685db 0x221ac3cf0869 0x1aa400046a78d4e) (w 0x1a8e35180008d53 0x17a000c6a50001 0x1b940fa405f8d6e 0x1ade37381f48d4b)) (q (w 0x7d2372c6e903e9 0x1bb40fa46e78dd6 0x1ba639983e083eb 0x107a1f0c73707c1) (w 0x1e4c315441f8e86 0x1bb63c8862a8dd7 0x18aa399c7970c55 0x1f0c369462b8f32)))) (q (q (q (w 0x17e3e1805e8da7 0x1af2365c7b50d95 0x1e7420f46bd8f3a 0x1b363b986cc883f) (w 0x1afa36ac7730da9 0x1cbc36746bf8e5e 0x1b5e39786d68d9f 0x1cf2397c7bb0eed)) (q (w 0x1eec37847378f76 0x1cf63de87788de3 0x1ada351c7bd0d45 0x1ef437446b78f7a) (w 0x1d0e3d6877a8dd3 0x23b9c7ad0f09 0x1eb437240018f5a 0x1cd63d687348dcb))) (q (q (w 0xf82373c7950dcd 0x1da43a543e18f2a 0x1a9e3b486a68e97 0x1ae239cc7690e71) (w 0x1c8436246b98e42 0x1bde39086f68d8b 0x1c2237ec7210df9 0x1c8435447098e42)) (q (w 0x79e0f380148d53 0x520fdc1fb0029 0x77400a41ed83da 0x7a60f4801483bb) (w 0x520f5c1eb0029 0x21c400a41f983f2 0x1da641f80148e43 0x523bbc88b0029))))) (q (q (q (q (w 0x207400a4779910e 0x563ea80148ef7 0x822003c0070411 0x44104400d801a) (w 0x82643982088023 0x17162e383d30b89 0x7b23c2c50116c1 0x21bc0ee41ed87b6)) (q (w 0x1c861e5872083bb 0x1da2104c9050411 0x24343bb47699096 0x1de648487788eef) (w 0x523bdc8290ef5 0xe4c4ed40158fc2 0x1e4e033879a8f23 0x147e293851f0e71))) (q (q (w 0xd623cac3f70905 0x5245d847978e32 0x3400381ea8f33 0x1e761ba83ba8f37) (w 0xefa3d6c34116bd 0x1cb41de47b58682 0x1ef63af81a08f77 0x14523e1c6a70e0d)) (q (w 0x47c3eac67b144e 0x1b6a3f0c8911792 0x5045de47978f2e 0x20fe530854a903b) (w 0x152a437c1a11081 0x45c35448718ebe 0x1aaa439c1a3023a 0x28142a44887870a)))) (q (q (q (w 0x15bc0a4888b8d16 0xddc5e6490586fe 0x276e354877e9213 0x2ec61df89790cf9) (w 0x1924322829f0bda 0x440038860979b 0x5045aa4bed801a 0x72c3fe881f17df)) (q (w 0x14a45e04bf183a2 0xe4c34d4bc18dba 0x2f661948bd897e7 0x207c1bb816b1125) (w 0xd045facb5f0776 0x2fe6306868497ef 0x14525fdca050a8d 0x14a4087854714c2))) (q (q (w 0x19e25ffc4d517fb 0x14a43f04c018c5e 0x6fc0e888410ffa 0x29b45488b5e8fc3) (w 0x2f2426a87e1112a 0x165c40f855d113a 0x22ac32c8583113e 0x22941fa88a90b2a)) (q (w 0x44c3ea45959132 0x1f563af85468b2f 0x21043fe814117f9 0x1a223f0c1bf03a2) (w 0x2fee1bf814917f6 0x1e645fec64d0a8d 0x25741dd4c038d12 0x14543a983be980b)))))))) (q (q (q (q (q (q (q (w 0x21042948341021e 0x6cc15488950ffa 0x1d4e0e481cb038a 0x21043fe814117fd) (w 0x2e1a603c1bd039e 0x18343024c0980f6 0x1a62606c5c31817 0xb9c5c94c0f8a02)) (q (w 0xe1c4fc86889823 0x188a4fcc6590ade 0x18143058c1384de 0x1cb43d687fc982b) (w 0x1a2415487c9039e 0x22542b7838713f2 0x43c5e047ad8cb2 0x210426a8bf11783))) (q (q (w 0x2fc60e887fd037e 0x44c28a4c17913a 0x6e43fe85291833 0x1b64512881d1082) (w 0x22445e483bf0e46 0x207c5e284b70552 0x305c44a84d50ea6 0x170444e88a9114e)) (q (w 0xcc0f34c1b8b2a 0x165e19b8596983b 0x44c4484c1f9122 0x1c8c5128c218a2a) (w 0xd0434c836f0776 0x305c3d688951156 0x1ff426a8753103e 0x146c2998507113a)))) (q (q (q (w 0x22941fa88a71836 0x305e45485951132 0x2e5260dc7390f0d 0x22aa611c529021e) (w 0x196460f4c2595c2 0x47408b8434984f 0x287c2a584750a32 0x68436d86dd14be)) (q (w 0x210440f80850282 0x73c0dc81c50fae 0x228c29485270ffa 0x11d42894c2990be) (w 0x1b7452f8a1f0a96 0x2140a081a10db6 0x7143eb8841103e 0x30ae61481cf0372))) (q (q (w 0x1ebc1dd8adf0cf5 0x2b7e3ad8a250e5a 0x309c4558c2d9842 0x30a461587fd0682) (w 0x226c26a8bf1112a 0x1ce43c64c29962e 0x30be1338c2b8c26 0x16542738c291139)) (q (w 0x226445283f51152 0x30c604281a29853 0x30ce35b87830be9 0x2a424edc9db0b89) (w 0x3092548cb5f0ade 0x18544554c35984e 0x22541a08bcd184e 0x22743fe84d517e2))))) (q (q (q (q (w 0x30a428d85330b7e 0x226445283f5182e 0x10fc2ac4c179152 0x193c60686869853) (w 0x1c8c39287cb146e 0x19641c383bd087e 0x45c03d89da981b 0x67c0d0864f023a)) (q (w 0x156431d813b0ce6 0x10fc36c87cb0d5e 0x18341de87230e52 0x22ac5a4869506de) (w 0x266c2678501181a 0x1f5c2638841103e 0x6e40e288950552 0x14a43fe81d1039e))) (q (q (w 0x22941fa885f112e 0x229c45485951132 0x1e4245463b891a 0x144c09d83f70342) (w 0x10fc36c8a250ab2 0x2d241b783bd0e46 0xaa44208c0d1156 0x12dc0e881b9112a)) (q (w 0x266c2678753103e 0x4ec6144673914e 0x14543ad86e316aa 0xfdc56746af821e) (w 0x30344558adf0a26 0x2c6444a82a90682 0x1ff43578841037e 0x137c3a9881f0ce6)))) (q (q (q (w 0x12dc4cd84cf0a02 0x170444e863b178a 0x165444c88a507ea 0x218231dc8a71152) (w 0x154e2a98b7f1756 0x18ee60b863b113d 0x19ce191864d0cf5 0x25dc357c8911792)) (q (w 0x2d5461186dd0d5a 0x2104294810f010a 0x1d4e0e881bf0ffa 0x2fd2606c0490271) (w 0x30de36c87231792 0x30e63fe852917c9 0x21040d981b914da 0x19fc32c8c3717ce))) (q (q (w 0x2f241dd4c378276 0x1f5c5f386d90e46 0x6e461c4c3b8986 0xdbc32b8c3b1082) (w 0x22ac30a869b0d2a 0x4ec3a98895186e 0x2c5c44d88a90aae 0x16542e084c30fae)) (q (w 0x30e60428c22986f 0x7440df87fd1082 0x1ff42948c349877 0x47c4eb8b5e987b) (w 0x30ec44a88911792 0x210404281c5103e 0x130c3eb889b0372 0x133c2808c3d184a)))))) (q (q (q (q (q (w 0x226445283f5186e 0x16542e08b171152 0x305c44f863b113a 0x275e4cd8bc48c77) (w 0x4ec0e987530fad 0xd045098bf68ea7 0x22ac32c8753112a 0x1d4e2ab889b15c2)) (q (w 0x287c4bb86af0a29 0x43c5aa86dd0d5a 0x2dca357c1bf1082 0x1b7436c89770e46) (w 0x2c6454188609427 0x284c5aa884102de 0x1d4c25a86af112a 0x1ff409d806913ae))) (q (q (w 0x141c44e85550aae 0x18ec28d84fd0a66 0x22941fa8c17113e 0x165645485951132) (w 0x218231dc56f17f5 0x1a1a357c17302de 0x4ec2ab49d7946e 0x2f1621f8c149427)) (q (w 0x191a5fbc13b1779 0x5246014bfb8c32 0x15bc2a34c038ade 0x1ed43fe4c158282) (w 0x72c0e288950552 0x309618b869a982f 0x30de2ca84bb1715 0x7143eb8c390ff9)))) (q (q (q (w 0xc5c3374c398392 0x305e0e48c169877 0x27e444e8bf11129 0x166c324881f053e) (w 0x229c25d85c108d6 0x30f645485950c4a 0x22ac2cc8c370b81 0x227c44d8595187a)) (q (w 0x2e165c28544986f 0x25dc33b85ed0c89 0x159c39c4c3d8ec2 0xfe42e285450efa) (w 0x1f2c289864f08ea 0x17b433b87af144a 0x112430b8c3d0c8a 0x1a6a224c4d50cb2))) (q (q (w 0x18122b3c6951876 0x27b42dc4c3b88c2 0x2fb261fc72b187b 0x2e7434d4bed914a) (w 0xb4c2624b9d8aba 0x31062fc86470c8a 0x1db428984710b61 0x310e3b08a5f143e)) (q (w 0x11d42d88a330a25 0x310e621854508de 0xfbc1d48c4117d9 0x8a42fa4c418cd2) (w 0x311e5b48bec988b 0xfd2621c4d51885 0x1a6c624c59f0b42 0x2d0e2828b429897))))) (q (q (q (q (w 0xb4c626c2cd17d9 0x1a241338612989f 0x1e2c3094c518d0a 0x1a142f68b0a98a7) (w 0x310c44e4c558cee 0xf746284c5794f2 0x1aac3c4878f0bea 0x19ec13382290602)) (q (w 0x25dc34286890cee 0x16c43b6876f146e 0x316e2e2865098b3 0x1a5434d83eb1881) (w 0x22ac40f86150ace 0x315c2ae85630aca 0x16b42368625114e 0x109421086449883))) (q (q (w 0x1924215864698af 0x317e16a864a98bb 0x199a620cc411151 0x318633b867d0606) (w 0x6c43fe810f1081 0x313c2624c638386 0xfac1f786450c8e 0xc5c33b85ed0ace)) (q (w 0x313e34d86950cae 0xbdc1c1833f03e9 0x22545f683bd077e 0x228c14f82d505a6) (w 0x35c26e438390be 0x16e2632c5130a2e 0xb341c14c6788a6 0x123424c86490fae)))) (q (q (q (w 0x1ce43b385810b72 0x319c44b88a30e6a 0x1edc39689ed1732 0x22ac30a8c4f0f72) (w 0x29e42ae85ad08da 0x19dc622867a8707 0xefc18e82ea8b03 0xa7c16a889506ee)) (q (w 0x2eb4175476785f6 0xbee17d831d18c6 0xdbc1bb8bf51719 0x2e340e38894971b) (w 0x145c26b82dd05f6 0x11c424c87d70a26 0x1a1c2dc8579103e 0x1f2c51b89ed0ca2))) (q (q (w 0x1ec43db872d144a 0x17142c087b90f5e 0x1ce43c1877d0e0e 0x18b444b88a30dd2) (w 0xbee30686590aea 0x19ec5c6cc631589 0x29e444e876f12ee 0x227428b8a790b72)) (q (w 0x124c1fc8b6b14f2 0x196453c889d05f6 0xe0c2bc881f1152 0x194217dcc41113e) (w 0x1cb43e583bd0ece 0x171444a87b90f5e 0x1df438382d50cee 0x1f5c2f6829f09ae))))))) (q (q (q (q (q (q (w 0x192428985170e72 0x11c424984990c8a 0x15d444b88a3091a 0x260c2c047078cb2) (w 0x228c3b3c6e90f06 0x260e32c862d112e 0x29e433d8b8d1139 0x16e43b789770cb2)) (q (w 0x260c1fc851714f2 0x15d453c889d0e0e 0xe0c2bc881f1152 0x160217dc2fb1882) (w 0x2e64383c6e90f06 0x287c512876f0f5e 0xe0c2ba865905f6 0x29e444b88a31152))) (q (q (w 0x159a17dcc410c5a 0x15c445583838c2a 0xbee2ae82fb09ce 0xc76329831d1121) (w 0x136a17dc2fb1715 0x260e328864f01ba 0x2eb630b843d0c09 0x31425fac1c31129)) (q (w 0x1c1c3c587b1146e 0x1e2a383c6590e6a 0x1ebc62885810ee6 0x144c3aa8a25146e) (w 0x124c247870709a2 0x1602383c65908e2 0x1c1c62c473587ba 0x17e462647078cb2)))) (q (q (q (w 0x12644e686490fae 0x1edc4f685b1091a 0x2b8462785670cd2 0x228c38388ab0c2a) (w 0x16b4236885f112e 0xbec312889d114e 0x22541cf8c468ee7 0xa7c1b78271141a)) (q (w 0xc7618e85148f17 0x2f4040807d0d51 0x1aac18e806f09ae 0x160417b82290f12) (w 0x1a5c32b866f0cf6 0x1f2c4bb878b17a2 0x1dac3b786bf144a 0x13042d887d70eea))) (q (q (w 0x207c4e6829f091a 0x164c20585f718ba 0x22ac30a858b145e 0x228c45288990e0e) (w 0x310444f885f112e 0xbec31288a7113a 0x1a2203ec8a90ee6 0x27bc2da42fb8f82)) (q (w 0x2c444c147078776 0x1f653c807c8ee7 0x1e2e0bc84450ab1 0xda2588c6f50421) (w 0xe4c1b54bd18aa2 0x2f0e5e185b49883 0xbd2622c5790b69 0x31361b58c478616))))) (q (q (q (q (w 0x27d40cf4c4f86da 0x10a421689cc98a3 0x318e0b3836a98b3 0x319e2ac80ed09c5) (w 0xfbc2c2843d164e 0x14d43a987fc964f 0x226459f85c10a36 0x1ff23a9c3eb114a)) (q (w 0x170428d8535184e 0x22744528899167e 0x309e1f5807d1142 0x12ec61b851b0891) (w 0x227c23688971146 0x112603e88a10b2a 0x30de0d98c391081 0x1122613c4cf184d))) (q (q (w 0x1654454889d164e 0x1d4a224c07d1142 0x1f4450846d184e 0x22523a9c8a9113a) (w 0x2f245af867b178e 0x1f243e2872d12ee 0x17dc322860d0d0a 0x15742c4881f097e)) (q (w 0x1f4450889d0ea6 0xfac33588a90cb2 0x1ff23a9c8ab0892 0x170428d8535186a) (w 0x135403e88a1097e 0x2f1c61b85a8978f 0x22743a9889f09aa 0x1f445083e91152)))) (q (q (q (w 0x22ac22483eb0cd6 0x1d4e26785128893 0x2e2a5e3c24b0c45 0x28943a944498892) (w 0x182c5e386048ea7 0xe3c125836a978f 0x12fc25d8594984f 0x25dc62a4c358b82)) (q (w 0x297c60a4c37946e 0x186c2b34c398db6 0x31a61f7844918ab 0x1652635c61f0acd) (w 0x31a603e88a118d2 0x22842248c591869 0x30d66348b8b00fa 0x2e2c634c5f71399))) (q (q (w 0x226461a8a0b0b7a 0x1f44508449114a 0x16442c683f480fb 0x182c2358c128893) (w 0x1be4122458d8c0a 0xdfc4f04b8b8dca 0x185c3024c138af2 0x133c5098bbc986b)) (q (w 0x141423289589427 0x319e633855492b3 0xef2636c3770775 0x10f45c44c6f86ee) (w 0x18741cd869a9713 0xdac07582f498e3 0xc5c3384c7386ce 0x19c61d4869a862f)))))) (q (q (q (q (q (w 0x17b44e64c758c3a 0xfac1f7859498ef 0x31ee59f89cc98f3 0xea61d383a917d9) (w 0x207a5f6c3771419 0x31f62ae856518ea 0x192263fc9fd0a89 0x2a3c3444c81891a)) (q (w 0x3216086819e9907 0xdaa643c46507e9 0x12345854c8982ea 0x1dac3df85b10d0a) (w 0xe041dd4b0b8ac6 0x323631086969917 0x1e52647c38f0791 0xdfc60147958862))) (q (q (w 0x54c0a48bb69807 0x144c3ca8544976f 0x319a3caca2513fa 0x32465e2858d07de) (w 0x21ba649c4fd1335 0x319a58cc0791632 0x10ec1fa4c958872 0x1d041ee83fe992f)) (q (w 0x16c06986a9170e 0x144c2a285470052 0x1abc43743dd8a2a 0x144c267855b0276) (w 0x121c5d583f700f2 0x9bc12a46af8906 0x326610e899290df 0x326e15b86b70e01)))) (q (q (q (w 0x218604c809510c1 0x1d1651e8745086d 0x2e0264ec61d0d2d 0x14044cd4c9f89aa) (w 0x149460c4ca18a16 0x324621f8c909833 0xffa651c4490ab1 0x329628a85130052)) (q (w 0x196433b862f0d09 0x315662a83f4994f 0x2c2a1eec4d507b9 0x30dc3b74b0b97c2) (w 0x32a62da8c378eda 0x182c655c063090d 0x2d0c29b4cad8886 0x2c2a657c61518b2))) (q (q (w 0x14146494b0b8f5e 0x32c620084829927 0x324c633853712b2 0x25dc6534cb3887e) (w 0x16c43b6876f146e 0x144c43089aa994f 0x315426780ed1502 0x2264517899b0ab2)) (q (w 0xefa65ac43f114a 0x30d265bc67d0c6e 0x18c45d24c358876 0x2e9632c8ca70b6a) (w 0x266c2ac80ed0aa5 0x277c3444553887e 0x144c58c89aa93bf 0x1564267813b01da))))) (q (q (q (q (w 0x1a224d5c43f1336 0x1ecc2da4b198cb2 0x329e1f585a28f67 0x1aaa5fccbf91155) (w 0x2aa2156c2ad0562 0x4ec0d042b18f66 0x1e40db855b1082 0x100418e848b099e)) (q (w 0x10fc45486af196a 0xf7433d889f158a 0x28944fe87cb12ee 0x1dd43b5876f0dc6) (w 0x1f444d885f112e 0xac43fe8ba51156 0x227453c88a71122 0x28ba18ec8a11152))) (q (q (w 0x10fc2a984830802 0x28944fe83dd113e 0x123431a86770f5e 0x229444c831d0b62) (w 0x1f444d885f112e 0x229c44e8ba51156 0xc7645088a914f2 0x306465cc64d0645)) (q (w 0x1dd43898113066e 0x68a65dc76b144a 0x6dc4208cbd823e 0x32d4200848b00f2) (w 0x2b1465ac43f0d5e 0x32d444a4ac59122 0x18dc03e889b077e 0x32ec3fe8ac50cfa)))) (q (q (q (w 0x27f44bb83dd113e 0x1dbc39686e3144a 0x217c44b87750ed6 0x2274454807d1136) (w 0x224445388a114f2 0x32d626a8794958b 0x22ac18e8ac50b69 0x29e445488a7174a)) (q (w 0x2fe4322431d9142 0x19dc24685ed139a 0x1dac3d787bf0b62 0xc04355862a958b) (w 0x228c342868904ce 0x1db451b862d10be 0x25dc33d86770452 0x32845704bf98ede))) (q (q (w 0xf7444f4cbb945e 0x12ac25883f51976 0x17b45fc88ab139a 0x22643b789770cee) (w 0x226c42f8897114a 0x22a456289fd144a 0xf72562c07d0b6a 0x1aba1eec9fd144a)) (q (w 0x227c21f8a2f0962 0x1dac3718a2507ba 0x225c45288990eea 0x16d4454889b10be) (w 0x195c32c88ab15c2 0x22a403e831d158a 0xc764508a79113a 0x121a357c2f905d9))))))))) (q (q (q (q (q (q (q (q (w 0x10ec4b7485f8886 0x2b1621d848292df 0xfd2564c4ab1591 0x2fe630a8c591686) (w 0x14da65fc9730ee9 0x122a660c3e907de 0x17e45b44cc38862 0x331e1fb8516998b)) (q (w 0x1daa664c7b30cf9 0x151a665c5b507ba 0x18c434547bd8f7a 0x333e39c87aa999b) (w 0x2a62668c5230b71 0x101c2454a9987ee 0x1b8c51289aa99a7 0x22842dc87750ed6))) (q (q (w 0xc742ae8553091a 0x26ae53c807d1136 0xc742b1889f113a 0x137c2ab4cd59142) (w 0x335666a88aa99af 0x95266cc66d0a1d 0x2e7430286070886 0xaa25cec61518fa)) (q (w 0x27f41de854b176e 0x22543ba876b0e5a 0xbac5db87d698fb 0x26c419d833301b2) (w 0x1dbc4d4854b0caa 0x287c3968a5f0f42 0x1714652875b0eaa 0x28f4384872f0e6e)))) (q (q (q (w 0x1f444b88a30e76 0x12842dc47d789aa 0x224c44a8c7d0fae 0x1a645a7836f074a) (w 0x207c2af85610aba 0x1354450831d0aca 0x2f3c2dc49a999aa 0x2fd25a7c4a10bde)) (q (w 0x307c3fe8b4f0fae 0x120c21889a90cae 0x159440f855f0ac2 0x227426a88a1063a) (w 0x1f444d889f1152 0x1cdc65247d7914e 0x2e3440f49a9947a 0x17bc33e85150aca))) (q (q (w 0x15842af8a251352 0x228c44b807d063a 0x227426a876b114e 0x1dbc4bb88a9113e) (w 0x22843eb848d0b72 0xdbc1d28bd28faf 0x19dc32b86991147 0x1ebc2dc86350c72)) (q (w 0x287c512872d0ede 0x1f5c1fb85130eb6 0xc742b2881f0aba 0x22a444e84d51142) (w 0x1f5e4538cd5113e 0x228a5a7c7590f49 0x1e9c323872d053e 0x195c1d4864f0bf2))))) (q (q (q (q (w 0x185457085c30d36 0x207c2ae87d7173a 0x1354450831d0aca 0x226c44f88a9113a) (w 0x31aa18eccd500fa 0x29e418e43a987de 0x26ac450431d9142 0x86218ec89d063a)) (q (w 0x119c1fa42198456 0x228e26a85148faf 0x2d8a4d5c4d50a25 0x108c29d4a798cb2) (w 0xc7463c81810912 0x1f444d8899114a 0x43c26a8b94971b 0x22a428d889d173b))) (q (q (w 0x1ff444f8b8d00f2 0x10e453b8594971b 0xefc2ac88a7053e 0x224c396816b182e) (w 0x29e433d83770f72 0x170428d83410cb2 0x7143fe81cb112a 0x22644528c790302)) (q (w 0x7144208b8d1152 0x31e40c085c10366 0x229403e889b063a 0x1222449c8ab1132) (w 0x226c63c81810802 0x165444c88a500fa 0x13546114b8d863a 0x1e4420889f113a)))) (q (q (q (w 0x7143fe8b8d1152 0x224c2cd85890366 0xd044ca459b863a 0x1efc5368b189127) (w 0x13543f08795112a 0x31e40c0851b113a 0x229403e889b063a 0x22ac44f856f1132)) (q (w 0xd6a3cac59b103e 0x1eb44534a6d9402 0x227c2b784d50fc2 0xc7444e881f1156) (w 0xa7c4fc47ad8b36 0x1f8444a87ad0c92 0x16a45df889d09aa 0x227c2b787950b82))) (q (q (w 0x226c18e8c790302 0x207c44c88a500fa 0x2d1a2cdc8ab0b36 0x1eb62ca87958846) (w 0x6043d68b270639 0x1f444d831d18f2 0x1eb62cd8899114a 0x2d1a3f0c5851929)) (q (w 0x16142ca88ab8802 0x31e40c087ad0b82 0x1f444d8899114a 0x1616454831d0b36) (w 0x30b22caca0b18a9 0x16145f888950682 0x135429a87fd0a36 0x30822cdc31d113a)))))) (q (q (q (q (q (w 0x15742a28761143e 0x120c26a84310b36 0x14d4211889d0ffa 0x226c63c81810b2a) (w 0x161444c88a500fa 0x227c454851b063a 0x1cb45e483be8b2b 0x120c21885450eca)) (q (w 0x301c44a82a90802 0x227c44e84d517e2 0x207c4548a0b0aba 0x6042ca85c10b3a) (w 0x226c44c88a518f2 0x229c2c2831d00fa 0x282c2fb8c7a8b37 0x31e40c085950b82))) (q (q (w 0xc7444c88a50b0a 0x165603e889b0b36 0x16142ca85870aa5 0x22644528c790302) (w 0x1f603e889b063a 0x2a4a18ec10d16b9 0x3bc27145538226 0xbee2bc82fa8b0b)) (q (w 0x16da2cac1490a8d 0x1894460459b999a 0x23141ce88208f5b 0x1f623fec5630aca) (w 0x22664108895835e 0x2fb244dc6291169 0x94430448a58ac6 0x2a4e65f85b8914f)))) (q (q (q (w 0x22425c6c15b10c9 0x2efe45a8bb78c52 0x28325d3c579174d 0x27925e4c3870af2) (w 0xdb24f2c6250c4e 0xdd41de4bcf849e 0x2fb624488b497a7 0x26c25f8c23f0531)) (q (w 0x5745c64bf593da 0x27de4fb8c6e971b 0xef2603c6271121 0x94c1b64c17870e) (w 0x15940d78820983f 0x149445b4c218fb2 0x315609287ff185b 0x31ae29783410e0d))) (q (q (w 0x31e60a5814f0d51 0x322a63dc6271181 0xc0c3444c7d8676 0x1a92645c3810776) (w 0x31ba64ac2a10546 0xeea65fc3771382 0x7d219cc3710672 0x25c266ac2a10546)) (q (w 0x5d42ad49718876 0x3376185836c99b7 0x344324cdf86d6 0x181a670c8bf0022) (w 0x2082671c2990c82 0xe1c1b5856313f6 0xef44568c3706de 0x23143968c6f0cb2))))) (q (q (q (q (w 0x12642dc89cd0eea 0x22bc6718489116a 0xa7c16482c70fb2 0x2fb24fdc8bb0532) (w 0x193a671c62513ca 0x25cc3e44ce58cb2 0x183445786850682 0x191432c829f058e)) (q (w 0x224429a87ff14ee 0x273446288c30c52 0x10b421486251182 0x16c424c87d892e7) (w 0x146c53b8c370592 0x25cc45d86291122 0x23044e688c50cb2 0x10b446184290c4a))) (q (q (w 0x15c424c876692e7 0x1ffa3b3c6250aea 0x1d9c45d85351126 0xb1c16488af0fb2) (w 0x146c45e88b1053e 0x25cc31488910816 0x23044e688c50cb2 0x10b446184290c4a)) (q (w 0x10b431288c10c96 0x2d1c45c47678852 0x10a4211856312e7 0x26a253bc767116a) (w 0x157c2b089b11466 0x27c45c87d909aa 0x22cc4d088b71966 0x146c45e88b1117e)))) (q (q (q (w 0x1d9c45a840b07d6 0x230c31388910b5a 0x29dc4628c591182 0xa4410c4a778846) (w 0x127446042198066 0x196c46289a9139a 0x1cf42e28b850cb2 0x1d8450f8ca50e7e)) (q (w 0x13543b585450b62 0x10c465988b9196a 0x22cc24188c3116e 0x146c45e88b1117e) (w 0x10a4211842d0816 0x29dc2d68767116a 0x8642fe85ea8cb7 0x22d4241864b0c8a))) (q (q (w 0x210c5ce88c28e7b 0x22e439e88c113ca 0x1e445a8483087e 0x14d43ff88b71342) (w 0x1d9c45a865b1176 0xfac21684230852 0x108e28d88bf1166 0x10b632c85631951)) (q (w 0x338229ac5651705 0x146c216465b800e 0x151423a88b4885b 0x28944fe8cb51356) (w 0x1cf626a86850f7e 0x2e7403c808517d9 0x7240d987d91086 0x22dc39e856f1042))))))) (q (q (q (q (q (q (w 0x10b445d8b6f0ffe 0x185c30a88c50cb2 0x146c45f88b30c1a 0x6cc42147679186) (w 0x15bc0a888bb1042 0x1a9c2a2854b0ac6 0x354302877d0862 0x194c01485c30b8a)) (q (w 0x13544d585150c9e 0x1f2c45b88631162 0x19dc3d78a2513fa 0x17b4461851b0cb2) (w 0x32ba3b3c7670c8a 0x23145fc83a91416 0x108c45f88b30ece 0x155c09d835a8ecf))) (q (q (w 0x22b428284fd06ee 0x2eb411f824f07ea 0xb1c45785d70c0e 0x108c45f88b30c92) (w 0xa524d4c6291122 0x13f42aa86010bbe 0x18fc34283f50aba 0x28dc4d4860d0c2e)) (q (w 0x19dc3dc87b10d66 0x146c45f88b30cb2 0x17b431488910846 0x2fe451783a89353) (w 0x5945b781d494ef 0x85c43289fb0dde 0x17f430085eb0432 0x13f42aa8557088a)))) (q (q (q (w 0xb2430b83f50a0a 0x26a43258645058e 0x230c28d86291122 0x1d9c45c8a77118a) (w 0x22d445988bf0846 0x1d9e3b388b9168e 0x22d24d4c28f0c11 0x22b24fdc625158a)) (q (w 0x23144d986990ffa 0x29de3ba85630dc6 0x18041d38afd0cb5 0x20845a1869918ea) (w 0x22fc2b18565118a 0x324c45c85070a0a 0x332c53b89b0970b 0x308c3ff8b6f1176))) (q (q (w 0x210c3ec88b709aa 0x12246718079013e 0x14142838c931172 0x218c45889fb07ea) (w 0x230c31388910a36 0x1d9c4608625116a 0x1d9e45988bf0846 0xa6a4fdc5631995)) (q (w 0x310c45b4a77812e 0x22e45f6c8c30ac6 0x22fc4ac83ef18ce 0x12ec45d845f1166) (w 0x146c3b386251182 0x12ec1d488c48977 0x230445988bf12b2 0x2fb225dc7670c4a))))) (q (q (q (q (w 0x230457088c50a36 0x12ec1fa85070c4a 0x22fc3b389590846 0x16fc45d4bed9166) (w 0x155445c8bed186f 0xfd427e876712b2 0x22cc45f84230976 0x310e2b18c4297db)) (q (w 0x22b262cc2c90989 0x5940bb88211826 0x17f42f5821710ca 0xb2422286470c1a) (w 0x1b8c0d088429953 0xa6c3dc80790136 0x32a42f685df0cee 0x155c09d82c90cb2))) (q (q (w 0x18a444886251182 0x231445d846d098a 0x2304461850715c2 0xfd427e8bed0c4a) (w 0x22fc4ac84230976 0x146c3b3848d1166 0x3162654c7670b7e 0x94403282990b7e)) (q (w 0x12ec5f68ca9088e 0x189431488c11122 0x12ee3b3842308da 0x2c2a5f6c24f06d5) (w 0x158c45b865907ba 0x218c4588ae1118a 0x146c585c8c307bb 0x141c25a88bb12b2)))) (q (q (q (w 0x12ac1fa8c931172 0x22cc45f84230ece 0x31fa62cc4bb116a 0x16c445b876b09aa) (w 0x22e4218851b170a 0x12345c2c8c31926 0x189c448848b0ece 0x316446089e51342)) (q (w 0x12ec45a88b3117e 0x1d9a62cc767186e 0x27ec4624c7f8b7e 0x22dc31388c115c2) (w 0x22c423f8b851122 0x2564246851b10c6 0x141c45a88b3117e 0x27c44849fb9186))) (q (q (w 0xf7446084cd0c4e 0x146c46189fb0916 0x22fc3b389590846 0x22ec25d88b51166) (w 0xf7628383ef18fe 0x27ee26a8b870a95 0x22b44d980791341 0x22443ba8a530dc6)) (q (w 0x23043ec86271362 0x267c2558467095a 0x146c45f88b307ea 0x12ec45a87670846) (w 0x22ec1ee8c591086 0x2ac60343dd98fe 0x3b425588651182 0x15644d083f500c2)))))) (q (q (q (q (q (w 0x108c649843f1336 0x22cc45f876712b2 0x25a2233c4bb116a 0x22b4256c4d516a2) (w 0x119c1ee88b88977 0x119e321829a87bb 0x1d9e0b781250355 0x122a233c5df08cd)) (q (w 0x179c14e499f814a 0x94430583dd1343 0x17a414e4b51814a 0x2dae5b589aa970b) (w 0x26843054c599186 0x20fa63fc2511343 0x2e141ee483f89aa 0x2d460528b5100d6))) (q (q (w 0x13543aa87a119c9 0x231464988b91356 0x185c30a88c307ea 0x22cc65686090b86) (w 0x110c1fb8423117e 0x189c46083dd116e 0x32ac28d8b511122 0x146c62c4ca98886)) (q (w 0x324c45c83dd07ee 0x12d425588bb07ea 0x230445b8ca9091a 0x22cc5a888910c4e) (w 0x16c25a8c423117e 0x123461b8c598ac6 0x22ba61bc76b0a36 0x72c484c7ff1212)))) (q (q (q (w 0x128c44a45338a66 0x55422587451086 0x31642a3854502a6 0x139c29988bb0ac6) (w 0x135423688bd1162 0x2084512876b0e5a 0x28dc3ad86b31806 0x146c4d5875514be)) (q (w 0x19120aac3dd07ee 0x30d425586170bb2 0x22562f186048957 0x298e4d584d514c5) (w 0x1cf40e2856f1041 0x230c64886591172 0x23142f185370a76 0xfbc44a860d0c36))) (q (q (w 0x108c25588b70876 0x22e2255c3dd0a36 0x22ec4618c6716d6 0x12ac24689590302) (w 0x22cc1f7843b116e 0xf741fb851b117e 0x151421888948957 0x72c45745378ac6)) (q (w 0x1ffc32c867b0682 0x135429b88bb16de 0x28943d7875514be 0x146c64988b91356) (w 0x2d0c46283dd07ee 0x22fc21184ab07ea 0x231460a88211166 0x1d5452f84d51686))))) (q (q (q (q (w 0xfd464988b91356 0x22cc45f84230956 0xf741fb88c30a36 0x14ee300829c8a6f) (w 0x1dfc299870905d5 0x19ec45d85c505f2 0x196421686530c9e 0x2d4420388650196)) (q (w 0x1ebc3d0875b0e5a 0x135460a8821144a 0x22dc4d5875514be 0xf741fb88c30a36) (w 0x12ac1fa8c931172 0xbae45988bf0846 0x123425a8c591175 0x26ac512876b05d6))) (q (q (w 0xfd464988b9116e 0x22cc45f84230956 0xf741fb88c30a36 0x47402b8b8685d7) (w 0x67c0d080cb0ad6 0x4ec4328a630a96 0x9dc13a8197080e 0x305441082eb0c46)) (q (w 0x2d4423688630cfe 0x1b8c26a85090a0a 0x26ac3aa8a5f0eb6 0x12ac1fa8c931172) (w 0x146c45988bf0846 0x14dc1ee83f71186 0x4744b44277916e 0xd6c226805d170e)))) (q (q (q (w 0x22b40a98a630a96 0x1b8c26a8863073a 0x1d5452f875b0d66 0xbae1b788c51356) (w 0x22ec5b78b550ffd 0x20840a08a630aca 0x101c43280cb05d6 0x1b8c13b88c50d32)) (q (w 0x146c45b89ab0eb6 0x2d4423683dd07ee 0x324c45c85070a0a 0x22fc21184ab07ea) (w 0x22ea13bc8c31166 0x52441081b3136a 0xdbc243835b091a 0x23145a186990a76))) (q (q (w 0x8fc12788ad02aa 0x141405685e9053a 0x1dac3ad86b30a0e 0x210c45b89ab144a) (w 0xfd464988b904ee 0x22cc45f84230956 0xf741fb88c30a36 0x1ffc5b988ae82ab)) (q (w 0x30dc45d8b6f037e 0x141c282846d1616 0x28943d7875b0e5a 0x9dc42188b71356) (w 0x108c1fa8c931172 0xf741fb88c30a36 0x189c4608bf9118a 0x22fc25581551122)))))))) (q (q (q (q (q (q (q (w 0x158c2da41559166 0xbae32c89de84ef 0x10b62ac80ed0aa9 0x210a255c10f14cd) (w 0xdac09d815f16f2 0xe1c4568821049e 0x1cb41de8c6f06de 0x1f6424c85b90eea)) (q (w 0xa7c16382c9115e 0x14262b186848a0b 0x273446285050c95 0x224431288c10a36) (w 0x14160aa88b50c52 0xf74204803515b1 0x18a444882c90846 0x55445a86251182))) (q (q (w 0x5542d68423098a 0xddc53c45058a0a 0xf742ee85048a67 0x1912282c5ad1982) (w 0x141445d85dd0b7e 0x55445a86251182 0x224c457453787ba 0x196414d829f058e)) (q (w 0x1ffc46180350076 0x18545b788c50812 0x141445d85370c2e 0x189431488c11122) (w 0x108c1ee8155116a 0x55628d88bf1166 0x144a1eec0ad0911 0x2192211c54b14c2)))) (q (q (q (w 0x111a282c17102da 0x14de305860708c6 0x14e629c83eb0a79 0x196a29dcccf18c1) (w 0x27c14d453d917e 0x196e10a82948b7f 0x1c261b580eb06cd 0x68239ec2710c91)) (q (w 0x140433748938282 0x25665178556912b 0x120a4efc2e70ca1 0xc3c17a4a638962) (w 0x39c01881ea94cf 0x2aae555864e95b3 0xeca585c9c10779 0x2d461388b438616))) (q (q (w 0x7aa5b5ca17077d 0x13fc6434c0381ce 0x108461bc55b0ab2 0x31661268c4e8843) (w 0x31860f481e70539 0x321e1ea83d71671 0x1fa25b5c33116d5 0xa9c15289410972)) (q (w 0x182c4378604854f 0x32a625287e490df 0x121a655c5931059 0x182a210c48b0842) (w 0x11ac2d14cb3887e 0x194a667c6990d2e 0x11942664ce185ce 0x339e173832099c7))))) (q (q (q (q (w 0x33a61e985c71545 0xc82647c2cb191d 0xc5a675c7231422 0x9d431143178d22) (w 0x2aae55586768d23 0x6aa676c4a512a5 0x1a1a677c16f01d2 0x13fc2714a9d953a)) (q (w 0x100e2018b0299e3 0xfac2c58c0f12b1 0x2a4541458b961e 0x303e32c893a9607) (w 0x33ce036806f1545 0x33d630384630c15 0x21e04380910fa1 0x21c42680830fc5))) (q (q (w 0x1f4608f8514810f 0x2334426813f1055 0x216409f883699ef 0x189448b4cf991b2) (w 0x1eb445a4cfb9282 0x33fe30c860699fb 0x2d72680c62711dd 0x1a441b54d03823e)) (q (w 0x211a348ccf50c0e 0x1bea682c8e30122 0xb144784d078d4e 0x1c3bb4d098fe2) (w 0x1a685c94d001a 0x21a2686c2bf0572 0x343e46b800d000e 0x1c0f481e70529)))) (q (q (q (w 0x3072688c209001a 0x307614c829500c2 0x343a689c4d51705 0x1a6c4624d0f8022) (w 0xdaa68ac55d0ade 0x1c2460e4d1782e2 0x34460088d109a33 0x138268ccd1906d5)) (q (w 0x1da2270c54f09fe 0x4442b8007001a 0x142c337454f90ae 0x347634d8d1b8d2e) (w 0x21b254eca9d0cf1 0x23b4003800d0022 0x4940b681aa9a3f 0x28405381fa9a43))) (q (q (w 0x18ee32c863a9a47 0x21b23d9c7b30cf5 0x156a692c16d02e2 0xc441b34d2781de) (w 0x8cc11682949a53 0x187468d8c709a57 0xe6c6394c718736 0x2c36586866e9a37)) (q (w 0x34b6124861d0c0d 0x34be1238af906d5 0x19b2694c3091a51 0x129448e4b0d961a) (w 0x159441d4d318932 0x5b44414d338ac6 0x203269ac8d302e2 0x2cfc3254d378a5e)))))) (q (q (q (q (q (w 0x234c2b288229a73 0x34f630a86469a77 0x2a5a69fc0a70355 0x35062bc84990cb2) (w 0x350e54d82f506d1 0x34cc41785791275 0x2c5658a891e9a8b 0x351e3f986590fe1)) (q (w 0x228a6a4c6591271 0x28dc38f47578eae 0xe3417883648e3f 0xa3c15c82bf0022) (w 0x353612785369a97 0x16a26a7c24f0c15 0x29ea2d4c3e907d6 0x85c14d4a7b9a8a))) (q (q (w 0x33ae67583b89aa3 0x354e01880370535 0x355616182bd0a9d 0x11945058a2f0b45) (w 0x33fa232c50b1892 0x5a42ac4d578492 0xfa42654d59888a 0xfbc26244c98992)) (q (w 0x356e1c983c88997 0x309630a8c2515c1 0x119634b84650d35 0x5ea6aec6291099) (w 0x2cfc2e04d5f80d2 0x358630a8696967f 0x155a6b1c4c107e9 0x189c42c4d6582d6)))) (q (q (q (w 0x165e29485969acf 0x35a630b85f707e9 0x264a420cd671081 0x121a6b5c0450086) (w 0x10b43b44d6d887e 0x60405280ab0b06 0x215c4258b470916 0x27c2434857887e)) (q (w 0x80c1d74d6f896e 0x14a440043ad875a 0x35c60df88ba875f 0x17ea6b9c5290ffd) (w 0x14a44074d758856 0x14bc4054d778a46 0xfbc2634d79924a 0x5cc0f34d7b87d6))) (q (q (w 0x35dc6bc4d7d82de 0x202429289129af3 0x27ae4f586869aff 0x360640a85251285) (w 0x18e14d80630529 0x8c611b82310535 0x360e0b682f106d1 0x36160f38c8710ed)) (q (w 0x361e2ae855714f5 0x2dd23a3c6fd0e8d 0x195c18d4d89849e 0xd6434480f305ba) (w 0x1b4c38c8a37031a 0x19a41fa4d8b86fe 0x28261ba8a089b1b 0x363e092812710c9))))) (q (q (q (q (w 0x138218bc50b062d 0x27c43044e181da 0x1e6e008879a90c3 0x31c20f2c1e519d1) (w 0x174c6b44c718406 0x1d161e7874499d3 0x162a61bcb0f186d 0x1409643f387e6)) (q (w 0x1ac22341298252 0x1e6a096c6050c0e 0x2c62c458b8412 0x435d80928f37) (w 0x1aee46b8d0e8127 0x3166001800502f5 0x320a687c43f1add 0x161c2164d69870e))) (q (q (w 0x15940a48d129adf 0x364e21f84209b23 0x365649084990fe5 0x365e3e784991055) (w 0x36662e885d30c8d 0x121c1fb84310845 0x366e0338c1c8847 0xd1635b87150689)) (q (w 0xbea38aca051631 0x367e1bf8d9d8cb2 0xfbc27f84c70b81 0x1ac12a44c787d6) (w 0x2fa035c6070c0a 0x2a420140818102 0x1fa424d891684ab 0x2ac05287688807)))) (q (q (q (w 0x36860558aba8937 0x188a6d1c37f1631 0x31826d2c60719ea 0x34340068da78022) (w 0x36a615c82bf0412 0x36ae49888a31249 0x6fc4a14dad9286 0x36c6072817c9b5f)) (q (w 0x1a226d9c2490529 0x75a502cc15140a 0x12226dac4b9096a 0x2c26dbc29b0bc2) (w 0xe346884db980c2 0x161c5f94dbb871e 0x36fe30a8bf29b7b 0x32326e0c4d50c9d))) (q (q (w 0x2ffa646c621161a 0x25426e1c1410ade 0x342a4a8c94d0cb2 0x3400889110cb2) (w 0x7b24a8c951000e 0x173c003800d0022 0x371e00881e69b8b 0x37264aa865912a5)) (q (w 0x372e41c856f1271 0x140e28185010635 0x5f26e6c6591185 0x373e384836b00d2) (w 0xda26e8cd73116d 0x334a693c1771a4e 0x93c68c4cd38156 0xf5c1f28bc69ba7))))))) (q (q (q (q (q (q (w 0x179c2424bc787b6 0x5ac2ac4dd594fe 0x16c036818e9baf 0x3766164829880db) (w 0x228a04bc0970539 0x12944c24ddb8a52 0x2c6e1fb8b1a9bbb 0x2be26efc5511b9d)) (q (w 0x37861b3836d00c2 0x181a6f1cad31349 0x376a6f2cda504e6 0xbac2da4de7944a) (w 0x37a61688b3085d7 0x30726f5c2bf0cb5 0x93c6f54ded82ee 0x37c617383229bdf))) (q (q (w 0x37126f9c9eb0ca1 0xda26facd291a56 0x2b46db4df7872e 0x3400887fa9b6f) (w 0x1fee40880071022 0x1c226fcc2271325 0x1c0f44dfb848e 0x1c43b4dfd8022)) (q (w 0x37fe48d8011001a 0x1b72700c13f105d 0x54c7004e038f46 0x38161c983669c03) (w 0xa52703c3930d2d 0x16ca704c20b047e 0x44c29288a31466 0x202c18e88b69c17)))) (q (q (q (w 0x47c086880a9c1b 0x4400388829c1f 0x54c40c4e11801a 0x5044114e138292) (w 0x1ffc08788b69c2b 0x3400a4e179c1e 0x384649f8e109c33 0x26ca685c0111a15)) (q (w 0x12e43254e1b8106 0x25fe4bf8c849c3b 0xc9270fc2a50779 0x4fc6424e21823e) (w 0x38960898b6a9c47 0x912713c3310775 0x38a61ab835900b2 0x1ab41ad82850649))) (q (q (w 0x38ae36d86dd0e32 0x17d2716c629122d 0x20c5394e2f8832 0x13546704e31854a) (w 0x19ac56489cc99c3 0x30d42ec8ac49c67 0x38cc30a8b0707ea 0x23ba562c66b1592)) (q (w 0x2812154cb210552 0x3762502c3870ade 0x29b42a44b218136 0x22dc70b8c1094db) (w 0x38de57e807c9c6b 0x213a71cc0830341 0x10fc4894e3b8106 0x1e363c686129c7b))))) (q (q (q (q (w 0x248a71fc5710e71 0xe044434e41887e 0xaec160887a910f 0x15d42b8873a8577) (w 0x3916222860a9c87 0x38fa5ccc52d1731 0x8741084e3f8aea 0x392651683ba9c8f)) (q (w 0x842725c1c10fc9 0x339c0138e2903e2 0x1c5c5088df105ce 0x393e01382109c9b) (w 0x1aae19a832d0d55 0x278a6f0c24d1bc1 0x5ac6144e5182c6 0x395621689e29ca7))) (q (q (w 0x1a1a72bc0e5179d 0x300651b89771802 0x21ea72cc23f06b9 0x277a72dc39b072e) (w 0x2a0a4efc92d155a 0x2a3c3434e5d8132 0x397e3788210951f 0x398e0138e618d4a)) (q (w 0x244a732c21713c5 0x70c4164e678c4a 0x39ae21f842c9cd3 0x244a736c6a91c85) (w 0x2944f14e6f8c52 0x194454483569ce3 0x39ce3a68c949513 0x1dca5d5c43f1755)))) (q (q (q (w 0x14b42b185750f96 0x29e464187230a56 0x110424347738776 0x10fc5d94e75812a) (w 0x314e3728c529767 0x21ea73bc4c30c91 0x320a73cc2c3057a 0x10ec3044e7b8aba)) (q (w 0x21ea73fc6171cfb 0x18944954e818c32 0x1bd437d8e4c9d07 0x1822726c0590d4e) (w 0x2c5a742c617087a 0x320c743c51b0aba 0x24b433f8aad14f2 0x3a2e09d8a549d13))) (q (q (w 0xd5c06980271c99 0x1c5c6f88ce706b2 0xb9c1dd87231422 0x393643c88f9145a) (w 0x24b44728377116e 0x33cc05e4e8d84f6 0x3a462ae85c09d1f 0x1b6a746ce8d119d)) (q (w 0x944305471f8e3e 0x25a40e18e169d27 0x3a5e0e5882c9d2b 0x25a474cc1d11c2d) (w 0xd6c03c8bf09d37 0x4fc74b4bf18342 0x2140e387e49d3b 0x3a8671f81f49d3f)))))) (q (q (q (q (q (w 0x2fc637186b317e1 0x11dc02b844b170d 0x2df42db81150236 0x1d8c4f689691366) (w 0x54c1ac871d0dc2 0x104c3a24ea38ac6 0x174237844b09a6 0x2df42a385b50b6e)) (q (w 0x1c6452f876b06ba 0x20b474a86db0db2 0x249c2b18ea306fe 0x54c45b82e710f2) (w 0x1c743708e9a89a7 0x54c45b82e706b2 0x3a5646784d3124a 0x249474a837f1d2d))) (q (q (w 0x26a2269c8cf09a6 0x2ab46f9848b0c1a 0x324421f85c30bc6 0xb1c49586251226) (w 0x244a6f9c92d0cfe 0x24a403c8e9f1b26 0x382455b4e9591f6 0x1b7438c86ad06ae)) (q (w 0x82c5794e9b8db6 0x1e414c829b047e 0x202c70b8e9b137e 0x33407b4af3916e) (w 0x104c32f866108aa 0x1a24345818d033e 0x1b5437085b70b6a 0x2fc438e87750f92)))) (q (q (q (w 0x20b409f857906b2 0x249c47c812f0386 0x3de45b82e715e6 0x1c743708e99033d) (w 0x3dc4928e9d06b2 0x233c45b82e71be6 0x3de49684d31246 0x197e6bc83371309)) (q (w 0x12940e1880b155a 0xb1c162892b0fca 0x4ec74a4661924a 0x70c1948e351c1a) (w 0x22dc49682e70792 0x72c3304af3919e 0xdbc1bf882d15e6 0x233c269892301ee))) (q (q (w 0x3de45b892d0cfe 0x213a269c3ef0fc1 0x82c55f40f781ee 0x198614c829b047e) (w 0x69207bc0f71d19 0x35e46ee47e19406 0xcdc0df8abf924a 0x22dc55681b71016)) (q (w 0xb1c07b892b0cfe 0x2bce74682c50fca 0x2a5a6eec56f1245 0x2b44898499155a) (w 0x16d40988ce69be7 0x1c7438d89ed0d5a 0x198411f820b06ae 0xdfc6f982990536))))) (q (q (q (q (w 0x1f94416880b0af2 0x6ec0d881b7124a 0x24b4173867f037e 0x3dc74688b7119e) (w 0x46c34f40f795e6 0x842098aa08cc3 0x115c02684fb019a 0x67c2da85b70d12)) (q (w 0x1efc0c7818d0342 0x1c5c36a86e113da 0x4fc2bc83590e3a 0x17e469e4af386fe) (w 0x12944f883be9be7 0x3a5662e8a2e9d1b 0x321436c87231c4d 0x3a6e0c085c09d33))) (q (q (w 0x239274ec5650b29 0x9ec49688b71c9a 0xdbc34c892e9c9b 0x37c41108e629d3f) (w 0x249c51686791372 0x22dc49682e710f2 0x195c472837106e6 0x28444bb8e9f1cc7)) (q (w 0xefa74fc7230e4e 0xa7c13d8e9f145a 0x339a74fce4d11ca 0x8fc14a820b145a) (w 0xb9c508871706ae 0x3922751c8b7125a 0x23944678ea30e46 0x133c2ab89229c93)))) (q (w 0xd64329813b02a6 0x1a62751c7170f96 0x1c9c50889771cc6 0x3dc497827b0e46) (w 0x731c36f119e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(47,126033247002113479417102347),(49,96768768655499),(53,1062973769357050028),(54,85837127731351193309552651),(62,1425454),(64,82209907568657337390530567),(67,927828394320977935),(73,1582191371073917348503010435743750),(75,788223404419457159),(123,102266326458454),(128,73752592536779443454320793),(129,65289853400927223210492040),(148,10604445847),(149,8301750990182244532358),(150,1062973771504795852),(170,1777718),(191,981886983952629915),(192,8412728724089973891266),(206,2029367045133594468366),(238,80273610948643),(242,29922832695026112912244742),(243,873790146729820294),(244,873792345753075846),(245,873796743799586950),(246,124804368777350),(250,14905419600110310195234),(251,873791246241448070),(252,873793445264703622),(253,873797843311214726),(260,107214464712872),(264,1324083581899038726),(265,1324087979945549830),(268,11879637135),(280,128104850071694),(290,1342097980676988938),(298,1085481323139948679),(315,1585335794821455960),(339,67707557569739948162424879),(340,8855301942176215605295),(342,123616834470152191827386402),(344,4280081524847911821337),(349,810745251450986582),(373,4612203985717024194620),(374,282280554095039643588122443794),(375,11289920815357093109778),(377,12483723443),(378,12081062034),(381,4612208489316382900253),(395,16443482301),(398,2066283061724846432270),(412,1441187618846318617),(417,10330573020586223779857),(418,2028399433919380983149711151349784),(421,12886417581),(449,139104395952340),(468,139104395952333),(470,1135012671898730652),(471,837753099548024890),(494,936862535235526815),(496,14794739153262386675778),(499,1135030266098114719),(505,1139531116543705242),(511,1468216364308684806),(513,8265069165717538734161),(516,113263121064070),(527,128452205653182433972502536),(528,68916852324294334302339214),(529,4219253764885110406635521900691482),(531,7416487435123968778406),(534,120960977551507),(538,2028466290842674116885172300431366),(539,1486230763086635018),(547,981897982156300426),(548,8412710713539151020189),(562,76473265980763713637466300),(563,1085495617328111758),(589,7637740263321761865758),(596,878304192523108507),(597,3247018808625449869326),(598,34759975017706603835285526),(605,460548454589179168865973952534),(611,72543851184605551442641040),(612,1080987069898670224),(613,8265100726655300206736),(617,123709756661965),(621,12470404365078758055954),(622,12470512453668838203410),(624,14832787611),(625,14228807826),(626,14631461010),(641,7859263338288086687922),(642,842260551895662646),(644,14020088509751603503195),(655,14942313108601580388418),(665,4612203980767409692728),(666,3579078226249758515226),(667,1017933376378978442),(668,15034163352),(669,62476231102963663551733362021586501698),(670,98967590600758),(679,810742502202261534),(681,2332704912893443004169322554933273),(691,139104060408020),(703,2028478672963555933725056765018140),(704,13873572903074627518536),(706,14228807859),(709,1026919683100868776),(710,1135039062661112010),(714,12765561280206010277917),(715,522465391034163225),(717,114860939934229745460019260),(722,1135030266232520860),(723,139102919434394),(724,1135028616763613340),(733,1585320401323032601),(735,932341891634348177),(738,2900067),(762,1621357445551554600),(765,131957033337000),(777,1639371844329504812),(785,1135039063399170220),(789,224307888898094),(797,4612203982417817985053),(813,96768768688297),(815,67705454231088529945321497),(816,963137299869344482792256454666),(819,13724936101522781667380),(821,16913440980),(822,16913440948),(823,16443408564),(824,1139540462862180509),(825,931024605536773599839077720086),(840,9298240001317547622554),(847,14351864145614343323654),(848,10201784459),(849,14499438098204019736582),(850,14315123789751604543522),(851,14942159955973048975366),(852,15089733908562725388294),(853,15089887043596923011106),(854,3449143),(855,282280554205729115229634494482),(856,235851754471504),(857,3547451),(858,1860050425496748082),(859,14499591230488700059682),(860,3350797),(861,837768498281513018),(862,3481873),(863,3547409),(866,3350805),(869,3449113),(870,3514649),(871,3547417),(873,3416349),(874,3514653),(875,3547421),(876,3383583),(880,3514655),(881,3547423),(882,14647165183078376472610),(883,14794739135668052885538),(884,14499591248083033849922),(885,217710819131438),(886,215511795875886),(887,990912325216264334),(888,3186983),(891,3350823),(894,3350827),(895,3383599),(898,3186995),(899,3579082729848245289016),(900,103366643761299),(901,2892087),(903,170976138674190),(905,3547447),(906,1562817797892571196),(907,3383611),(908,3416379),(911,1292663393572585532),(912,80273610948675),(918,3547457),(919,3187043),(920,13097638698481107927106),(921,222108865642542),(922,13873572903074627518541),(923,3187015),(924,14942313105852063088706),(925,15052993570294320398402),(926,1085497266528559277),(929,3252579),(930,30226244894692669982834698),(931,2711851),(932,3383631),(933,3318097),(934,3187027),(937,1860102650487038022),(939,34760196396652087829258262),(940,3514711),(942,2842945),(943,2842911),(945,3514715),(947,986375739837407374),(948,711649014735487006),(952,7121294490094010843182),(953,170160459599132835061905219981742526922808),(955,80273610948722),(956,1080944184179867760),(957,702641815480746012),(962,16443400371),(965,120960977428619),(966,1819515829424324652),(968,9334921798841869369497),(969,15838961803),(970,986407629366091977),(971,1292566082363998234),(972,11585118278274758623261),(973,102816082509963),(974,1441187618846343197),(975,1860085060180271202),(976,3416435),(977,3449203),(982,16106774582),(985,522470889263661112),(986,175926222913561),(989,238048629981232),(990,3394610782210705539086),(992,209463475404888),(993,11326598117525976858630),(997,3383667),(1000,12617969311018801094687),(1002,1292583676697788442),(1003,8744783628215627874498),(1008,1418650926796947470),(1021,810742502202212376),(1022,6973711486325084610614),(1038,10551947485560401289245),(1055,12654984398555518156826),(1056,131953073569822),(1067,68010157959581162123018270),(1071,114363101986955),(1072,932325396946477102),(1074,80273610948662),(1076,837749804301860922),(1078,864771402066083904),(1079,1017924578943811722),(1080,1292583126337929242),(1081,1012721393541574235948121702410),(1083,927821796849270862),(1085,98967590600790),(1087,981864992377716826),(1089,1008886590141939808),(1091,123617277192009961460531234),(1093,37782916774058281436413978),(1095,1135006073687965820),(1097,1288079523287638030),(1098,16443400372),(1100,87414798516240),(1101,13824868399),(1105,12618090910408166268950),(1106,37782510941183410327478320),(1107,129755929501835),(1109,120410483581129),(1154,4612172457219889520669),(1156,11806780981873840971830),(1160,1134987379708313724),(1192,1135006073687965813),(1196,76472970792326687394119834),(1197,113813011112078),(1198,2629919),(1199,176473696845846),(1200,11437373169657520209951),(1201,157784281153584),(1202,1080947480969617497),(1203,1080987066072694873),(1204,1288079525166702614),(1205,6420237140058287759494),(1206,846779546229465235),(1207,113813211979918),(1208,113813212225681),(1209,936862535234830390),(1210,157784281120816),(1211,3449209),(1212,3088705),(1213,176479401738296),(1214,522474735742156848),(1215,35062095648013036730662937),(1216,188568324718606),(1217,916177787583101432530488442964),(1218,522470888995160120),(1219,2892063),(1220,3088695),(1221,932332544376094859),(1222,157786428866640),(1223,1589803657770385434),(1224,8855148803293056737310),(1225,2028448957264014187371642338213922),(1226,522465939649134640),(1227,3579064711049407315990),(1228,11677868118),(1229,120960977617103),(1230,1933507),(1231,932356186829086859),(1232,909836537881247886),(1233,8412670175645416308881),(1234,102816082608270),(1235,8855419025868775497821),(1236,1062960574613545103),(1237,12618090910408166268998),(1238,10551947485560669921311),(1239,8855139778499468304443),(1240,1585329197751664657),(1241,1288079525166702606),(1242,1585386926272946256),(1243,1013423728900579470),(1244,1396151622304153638),(1245,11806479192865622130736),(1246,132502896615563),(1247,1288059732078305294),(1248,1445688469694529562),(1249,1445688469694595114),(1250,4611978784842518511658),(1251,62871780463815627174445190),(1252,86321931223104),(1253,8154325639884241059904),(1254,139104396050640),(1255,914316492303613980),(1256,1013395688333508636),(1257,1013416029231218712),(1258,139104396001482),(1259,1878069771875745852),(1260,2398346971950243561486),(1261,3652752582862803386374),(1262,68917073748282960456048834),(1263,13651725575533007167543),(1264,4612172460519632535612),(1265,80273610948694),(1266,87420771901494),(1267,76168193357941247314985006),(1268,5866722219609307922478),(1269,1670904189016703036),(1270,3514721),(1271,2892097),(1272,176478126571600),(1273,1896046233139855382),(1274,157786428899408),(1275,37782916774043986845720624),(1276,4612203982416677044253),(1277,470969905316932940674978654380245997666310),(1278,3383643),(1279,2892123),(1280,2842939),(1281,2580767),(1282,37783211917454912755327005),(1283,8265136760946588352608),(1284,29319845686888028321480733),(1285,9335079445721964413122),(1286,3579082729848245289008),(1287,14765744323),(1288,3383607),(1289,86446313656174570914635807),(1290,2629943),(1291,1445686270402805782),(1292,2810167),(1293,1292563883072208918),(1294,16980418780),(1295,3449175),(1296,2810143),(1297,3247018808625449877526),(1298,3383639),(1299,3088727),(1300,2547999),(1301,1292563332980850710),(1302,12885606457),(1303,9335079443522806939842),(1304,15033114678),(1305,2892119),(1306,29319845722928921377816598),(1307,3416445),(1308,123158187999289),(1309,932341891634380959),(1310,14315123807345938333762),(1311,131955221053470),(1312,16980418748),(1313,1621353595046060072),(1314,131955221332032),(1315,1139516821147631770),(1316,986391133402873998),(1317,842260551895662682),(1318,102816149790886),(1319,788217356300238987),(1320,842269348257251467),(1321,129755929600175),(1322,932341340804694166),(1323,1085473625686343855),(1324,1400652473420890154),(1325,18136064257745605194104854),(1326,68010231755542662560481310),(1327,3416411),(1328,2842967),(1329,1085481323207401670),(1330,12765664863547799822362),(1331,16443138194),(1332,1134992872366907451),(1333,837755300248821821),(1334,27808651491857247890653210),(1335,113262583087151),(1336,113262583988288),(1337,2398328957551734079502),(1338,8265123215508995563547),(1339,792729752825897095),(1340,4612203980767409700920),(1341,1135030266030686301),(1342,13557538989),(1343,1135039063399211180),(1344,1080987070167130256),(1345,114363101986951),(1346,12416557208),(1347,1441187618644942865),(1348,35063091961346952054325290),(1349,3039553),(1350,7084382987553988771984),(1351,4612208495362153349176),(1352,37783211917445566571151389),(1353,3579064711051689263152),(1354,3039543),(1355,4280081524847374950425),(1356,113808983597127),(1357,102816753819802),(1358,4612208495364770594872),(1359,1445688469694595098),(1360,2028448957264014187361744988487686),(1361,2028404384168011861222355525255174),(1362,206723823337528),(1363,1693416687716180024),(1364,1693417238075727897),(1365,4280162596238945615954),(1366,16912392278),(1367,1445753894462185570),(1368,1008893734148317239),(1369,87416946237495),(1370,1134993975368638494),(1371,1396146123604959254),(1372,986402128519168139),(1373,936862532081139847),(1374,1666400589322010674),(1375,67705454231097326441005073),(1376,9298167940976341516444),(1377,175934544551992),(1378,9039990088986430922946),(1379,990912328639144095),(1380,8892357580805304344770),(1381,3121467),(1382,15167873163),(1383,120410416398478),(1384,72846488503903778604712080),(1385,15167774859),(1386,175926222970928),(1387,139104396001450),(1388,873796744135172234),(1389,76473265962754263198695580),(1390,102816149790862),(1391,12655605966222662311992),(1392,139104597450972),(1393,864777993699385374),(1394,107215269077047),(1395,13651108582383788974135),(1396,76472970792326687528386754),(1397,16443449524),(1398,1139531664621740211),(1399,139102986403957),(1400,990912328639144083),(1401,2535548817783202240660741470543901),(1402,139104060407989),(1403,130303873360014),(1404,103915594293390),(1405,1139531663749259406),(1406,96218677321870),(1407,11585073225236054728730),(1408,16443400338),(1409,114363102126215),(1410,87421442768912),(1411,132506990543049),(1412,986391134678106271),(1413,2398346977998698528794),(1414,134706013634740),(1415,14698438810),(1416,1819479540909793286),(1417,2028463815567242959403672777801746),(1418,138552290484302),(1419,1085491220020134095),(1420,1711436585595797564),(1421,124255954870343),(1422,1139544860908855483),(1423,1080959577744744497),(1424,1085463728873529489),(1425,932336942758183047),(1426,8412728729038447247554),(1427,15101288653),(1428,7084252354570109820987),(1429,936862535503962271),(1430,8855301946026721869968),(1431,7084401006900703273116),(1432,1085497267669557424),(1433,1693417237404647449),(1434,13872514556610761654297),(1435,96218408665227),(1436,932356186829086879),(1437,1085491219147604166),(1438,16616688732438838669006218255830958086),(1439,72846193360509896266252482),(1440,139104060407869),(1441,9298023808193931870364),(1442,981870486445580315),(1443,120410483581126),(1444,1139544861244612796),(1445,648548036309671951),(1446,783705503623798799),(1447,3039575),(1448,9298023808193931911324),(1449,157786428899416),(1450,1288077324264357913),(1451,3394610777814538117142),(1452,1292566082363932698),(1453,26296350451642499535708185),(1454,2066283061724846407694),(1455,1441220604597829661),(1456,16443408563),(1457,522465939649167416),(1458,986391685037965471),(1459,8375808213243802304671),(1460,1085497268139204777),(1461,2398324453952576495638),(1462,3579064714900986707990),(1463,8412728726838417309849),(1464,132505110650929),(1465,113650834045464181847105561),(1466,134702725243050),(1467,3579064711049407315982),(1468,3579064710499651502097),(1469,1288061931101593622),(1470,12765709902292852490266),(1471,114363102093451),(1472,3579082731499056414794),(1473,3579082731499056414746),(1474,109413152407694),(1475,23576857725373137717116934),(1476,139103389311181),(1477,247603725590029681966163705866),(1478,716158662817660982),(1479,1396214294534086678),(1480,1292563883072307222),(1481,2066283061724846440470),(1482,3247018815222519611406),(1483,3247018808627060531226),(1484,193520556695625),(1485,193520556802073),(1486,34759975017706601956188174),(1487,193528878342232),(1488,193528073035868),(1489,9298167940976811188377),(1490,4612203994513452793944),(1491,4612122915974116999197),(1492,113813010128967),(1493,120410483581063),(1494,132506319544525),(1495,1927609364353843229),(1496,468422744120688688),(1497,1085491219952951431),(1498,3579082725447916797966),(1499,11677589558),(1500,1585329197751697425),(1501,190771777732688),(1502,1288077325875011610),(1503,13825851446),(1504,1292580927314321433),(1505,3579082729849721864214),(1506,9298240001319695409356),(1507,138554572824763),(1508,4612122915974116933661),(1509,12765561280205473407007),(1510,8892393607395178717240),(1511,102816284008602),(1512,8154447280511064170674),(1513,1441187618846277661),(1514,594278926414552331282430550159),(1515,207262304403512),(1516,106114683740217),(1517,1013430326977511631),(1518,869297544366366874),(1519,132506990280809),(1520,206723823337560),(1521,193528073035864),(1522,522465939649167385),(1523,1288072926217846801),(1524,1441187618577842201),(1525,96218408804491),(1526,103366643802266),(1527,10551947485558790660121),(1528,130872714015360478022459418),(1529,1139540462862344379),(1530,1932106369059192849),(1531,1288114711418036255),(1532,9335137994166119268546),(1533,132506721845421),(1534,104576400452743212436971546),(1535,34760011924705548257411097),(1536,127254827662010927083388984),(1537,873796744135131270),(1538,157784281153592),(1539,11677868086),(1540,1582216138639415306862464736550918),(1541,15168258157),(1542,4381495706021261461097490666356870),(1543,1135026960717471834),(1544,34758794281953104282992662),(1545,4612172460518827057181),(1546,12765709898993713274909),(1547,1441220604597764125),(1548,12618009843415447429145),(1549,13318999627365622546498),(1550,7158129430352400441490),(1551,102816283836555),(1552,5866501515736890392592),(1553,391858249638551566),(1554,139104395952309),(1555,106115422855322),(1556,120960977592474),(1557,277331515718236839119298248748),(1558,53332287078425),(1559,277331515718236839119298248765),(1560,1288072926217814033),(1561,277330306792363168098576302114),(1562,132506319446221),(1563,8412701700842472407194),(1564,10588994098295986184221),(1565,129757540491469),(1566,235851754438736),(1567,176478126538832),(1568,1139516821147566234),(1569,37783175050993312446734415),(1570,1585335794821431325),(1571,12685041810),(1572,9335079443521531822237),(1573,76473265980758765432438941),(1574,842271548018737298),(1575,102815746965650),(1576,3579082725447916797974),(1577,277331515718200797126260490274),(1578,5866744739803985289270),(1579,132506990485703),(1580,837756402579759239),(1581,1666526483470770226),(1582,132506990485680),(1583,1085495067505336465),(1584,7158124910807975280774),(1585,846779545692643467),(1586,846853145309220565352855535686),(1587,120960977633482),(1588,139104395854025),(1589,436899745752383513),(1590,1441220604597854264),(1591,1441220604597854256),(1592,16980074669),(1593,103366643843242),(1594,139102986281117),(1595,139104395853929),(1596,123615100291544634567647238),(1597,16106569775),(1598,175930249584693),(1599,909836537881018507),(1600,132506990280785),(1601,4612208486566060326968),(1602,1288059732078313497),(1603,113812541137055),(1604,986391685037899935),(1605,14020966716625669070901),(1606,1139543209493823661),(1607,1085473625619234989),(1608,1135039062661095631),(1609,120411087610063),(1610,117269494144196338226946082),(1611,8412670174545636294850),(1612,16617053857906804222948496783695994914),(1613,2271877479334687806636249575604240),(1614,139104597016749),(1615,34760196396652087829258314),(1616,134704872988879),(1617,68916852301775236653883546),(1618,103375185250551454533009480),(1619,8265136760399987286172),(1620,648580475258585169),(1621,1139532216457150492),(1622,124258774278283),(1623,139104395985113),(1624,114363102478537),(1625,124259512475818),(1626,1022601344229814078840305811543),(1627,13873392757438654455864),(1628,93696068076206599713513494),(1629,626470506071735903548564111554),(1630,1288077325875011598),(1631,4611978784841981575194),(1632,15034163405),(1633,113812742193227),(1634,132506990420137),(1635,1540340479873966102),(1636,468427693735215160),(1637,2332717292596215017449751684071458),(1638,14020088508101262188604),(1639,76473561110659443088392348),(1640,193520556761168),(1641,113813010899079),(1642,122105197422654854925770786),(1643,990912328840200339),(1644,76170444176008701803921556),(1645,986403780672577695),(1646,851283146058317978),(1647,102816485294234),(1648,111829918476942290041921591),(1649,8855446083207178027152),(1650,1666400589322141778),(1651,11437499272096421175334),(1652,1085497817962283202),(1653,19647258430258388293517350),(1654,1080926589241925649),(1655,986404327542382734),(1656,14832787602),(1657,16616688715103144019930474951534026758),(1658,15168282794),(1659,7600896314770914394139),(1660,8855274911783164182555),(1661,131956429406304),(1662,16107814966),(1663,132506319167658),(1664,131954280759343),(1665,3209985700644520189966),(1666,7600923336362504347663),(1667,11031450212346624032774),(1668,797233348962942992),(1669,1026919682631073906),(1670,8412584591307564245127),(1671,1013430326574571665),(1672,8412526042313250930856),(1673,34760196396652087829258266),(1674,8707709930654252056605),(1675,846779545692659851),(1676,7158183480145401471146),(1677,1139513522142945450),(1678,139104060145844),(1679,864790096045736000),(1680,842260551761551502),(1681,7158151948349799022735),(1682,7084391984856363483200),(1683,986399381686542483),(1684,102816753819818),(1685,101716571013289),(1686,139103388950701),(1687,842269349196808334),(1688,1080977166776803345),(1689,1134992874514653275),(1690,8264857502583775559738),(1691,981868288160776281),(1692,72846340947976033335263408),(1693,8264979100320718872634),(1694,139104396050608),(1695,788217356300238983),(1696,309519770017683154222285266961),(1697,846779546699251858),(1698,1135026963334570077),(1699,138548129734672),(1700,119855156994138),(1701,564558995484809328130700501135),(1702,8338910219297732550794),(1703,124258371461295),(1704,96768768458887),(1705,96768768532615),(1706,8892141388779454971934),(1707,132506319184045),(1708,120960977182859),(1709,1139516821147680944),(1710,113260301246494),(1711,7490215850328657715346),(1712,139104597450940),(1713,72846193301957052991029393),(1714,990912328639144093),(1715,131951998918686),(1716,4612208486566060294173),(1717,16617053857904990317674203731435069449),(1718,120410483581070),(1719,1139534415481356435),(1720,106113543176246),(1721,83568857112630),(1722,131957033410728),(1723,123155503587415),(1724,15033630809),(1725,1080981022584717456),(1726,8080547694432385982598),(1727,927825092632322126),(1728,1008889887065841751),(1729,846779546430857363),(1730,52896666536813259746492494),(1731,9298167934925336166493),(1732,134702725243055),(1733,8458230325794783856397525666996250),(1734,76473598022154291630325941),(1735,716156463526002742),(1736,34760196392146838867107869),(1737,8412701699742423531662),(1738,9298086833846011830353),(1739,7600761199081552486428),(1740,16175112368),(1741,7158129430351393734795),(1742,4612203985716755529757),(1743,4612203985716755521565),(1744,936862533691826311),(1745,14020088509200773636125),(1746,1135039062660710570),(1747,4624869764775942602002249773301894),(1748,8412584591307564245134),(1749,103371422700243763445039126),(1750,12618581872587074895894),(1751,106113543323744),(1752,8043492070650799120522),(1753,96768768712870),(1754,8892272009660182266008),(1755,8597119600882410184863),(1756,7600770212331275804806),(1757,68915893012529460567990440),(1758,9335115474518849102011),(1759,1139543211641413819),(1760,13651113095330339184727),(1761,37783175023969511833575449),(1762,124806650757288),(1763,564559297457987292910505246854),(1764,138554572185712),(1765,981870489063276637),(1766,8389566518),(1767,65893947393870761792094364),(1768,10201276470),(1769,873801694353686703),(1770,5111761502976308495699086725669006),(1771,990912328102273181),(1772,1085463728873414798),(1773,12618090910408098652182),(1774,981853444485333021),(1775,547230857286301562250231775387),(1776,842270998598623371),(1777,1017916331868340363),(1778,1135039062660751530),(1779,15237528568874854981654),(1780,8892393616749014556841),(1781,106114617524393),(1782,66195846802871445708161179),(1783,106115422871721),(1784,11437499272096421175318),(1785,139104395591849),(1786,8375664084311025746090),(1787,1139513522210095258),(1788,16617053857906804222971016431100248073),(1789,846779546028318867),(1790,68915929865476964667949194),(1791,927840490828922958),(1792,981870484633411611),(1793,3039519),(1794,1139516821147631786),(1795,1139544861982597307),(1796,96768767647783),(1797,284755528881373902947058376729),(1798,5608197538765338828814),(1799,83566574952471),(1800,1008905284121591904),(1801,711654509138894875),(1802,6862891406993494630427),(1803,10200801303),(1804,564555065922452710034360025104),(1805,10551947470166701629457),(1806,1085495067438088337),(1807,1441187618913378321),(1808,11437373169657520111647),(1809,10551803352778528759833),(1810,3210026233041032364057),(1811,1441187618913443865),(1812,94911671369464737698267180),(1813,710595718614070529746301829142),(1814,123159127523375),(1815,1621357445551693864),(1816,2398328957001978265617),(1817,74055598827000037058928834),(1818,45943424283834869140938778),(1819,93469830922286),(1820,1288055334031802385),(1821,711616023278788623),(1822,120410147045454),(1823,122408351372412926619615298),(1824,113813077311574),(1825,123315045737123898500644930),(1826,124259512172683),(1827,1324085231569133574),(1828,7084387490603926732860),(1829,86321931141136),(1830,864787341494419515),(1831,1324083581899038743),(1832,6899789433930282745942),(1833,990912328437817501),(1834,8117553791810533376086),(1835,842270998598443155),(1836,1414224295198343194),(1837,1139514622124294230),(1838,114363102011527),(1839,1751925546499235846),(1840,247603725590029680316829155334),(1841,97024414456259818254155837),(1842,788221753809780822),(1843,13825351766),(1844,106113140441116),(1845,120960977592467),(1846,20771215915288153484462596383238602758),(1847,13825130543),(1848,7637740256724490698838),(1849,102460152853917130836795426),(1850,986402681496150155),(1851,1085497267669303441),(1852,1085466478122491990),(1853,8154023894309080105016),(1854,129756265291946),(1855,132505044361386),(1856,1085497814405152854),(1857,16106831951),(1858,132505849667754),(1859,1085491219146711129),(1860,596755108650421659144993341496),(1861,932341340804661275),(1862,34155733486830477442940945),(1863,24846642980786600741089406530492738447876611489798),(1864,123709555343453),(1865,124258371362955),(1866,626470506366924345523415040176),(1867,123708010840092),(1868,2398346975798534291481),(1869,68917073743777711762563266),(1870,12765583798204147130397),(1871,66498004425762258710872123),(1872,20771215915288153484462606280588328994),(1873,8377179894988517359714926921662495)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574920,get4 s2574920 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574920 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dfc3d785c50d69 0xefc31b82ad0cf2 0x239443c8927145a 0x3dc49786151256) (w 0x233c45b892d05ce 0x398c34c869b0cae 0xdc41b780f7125e 0xab646788e51c92)) (q (w 0x37c4013821d1cc1 0xdc41b982e71372 0x233c74f82ac8c6f 0x38241ab42ad81ee) (w 0x2bb61858aec9c13 0x233c724c2e71259 0x1e5c7114e61916e 0x112c5504797827e))) (q (q (w 0x46c02b8e6389d2 0x151c2da85b7022a 0x27b44b489b31796 0xd6438e86e10ec6) (w 0x248c205892502a6 0x23e42c98c490b3a 0x23ec43c8929124e 0x2a7a74fc55d109e)) (q (w 0x13434f4a9f827e 0x2dec0d081150236 0x984352804d827e 0x1c7436a86e1031e) (w 0xeec197832b06b2 0x21e449388f9077a 0x4fc2ae88e5116e 0x22dc74f882d153e)))) (q (q (q (w 0x1547314a9f909e 0x16d42db81150236 0x6841ae8bcb0a8e 0x1c5c4fe89ed033e) (w 0x54c391872b0db2 0xd745008bca9cc7 0x46c34f805500ae 0x54c0cf81a1022a)) (q (w 0x1a941578e4a80ab 0x21e449388f900aa 0x1ce437d82449403 0x16dc02e84e90896) (w 0xd745e585470b6a 0x1b6438c8a5f0ed6 0x28b41df8a010db6 0x102c49281531cc6))) (q (q (w 0x164c624859d1246 0xdcc1ba8371105a 0x24a449388f9153e 0x9ec45b88fb10f2) (w 0x28062ae884f11ca 0x16d41b984e91931 0xefc2258547063e 0x1ab43b58e270672)) (q (w 0x1b647318c5114be 0x25a45ab86db0dba 0x248c205892502a6 0x23e42c98c490b3a) (w 0x23ec43c8929124e 0x1e5a18fc3310aba 0x385c18f882d06ea 0x39841568a011016))))) (q (q (q (q (w 0x3dc49788b7119e 0x396218fc84f11ca 0xdd472647978276 0x38246734a01905a) (w 0x16dc2528b04953f 0xeec405872b13da 0x2c164728a2d18d6 0x1cac4f68d790b69)) (q (w 0x24942ae829f077e 0x31725abc1ad0b3a 0x23ec6248c998c2a 0x202c1988b571252) (w 0xc7c15688b7035a 0x2d5e07b892f11ca 0x1cb43898637077d 0x35e42da8775125a))) (q (q (w 0x9ec43c8927160a 0x23944058331124a 0x6b45ab892b116e 0x3dc49788cf0b3a) (w 0x2804156855d063e 0x2bfa156c8e5119e 0x37c218fc7230e2e 0x24b419b89b10e16)) (q (w 0x70c4058e171af2 0x1f94163892b116e 0x28f231bc925058a 0x1542a480c108a2) (w 0x1b8c35f89fd007e 0x41c3ba876b0272 0x4fc2b28c510b6e 0x319c3128e3c88a3)))) (q (q (q (w 0xb9c2288a019246 0x24b428d852d0a56 0xc641898985157e 0x23e434c86570cd2) (w 0x24942528879124e 0xdec35243199256 0x1dac3718ea300aa 0x23e42b285b70eea)) (q (w 0x28041738879124e 0x195c3348335125a 0x18dc41686990632 0xe7c17b829f116e) (w 0x129415c82bf10f6 0x24ac16287e5124a 0x25a44914055858e 0xc660e185931c2e))) (q (q (w 0x11464ad8ce3090d 0x11442188bcb1c81 0x6845f380791226 0x27f418c882d027e) (w 0x16dc3ba876b0dc6 0x249425280550aba 0xb1c49582c50fca 0x24b40e88e3480ab)) (q (w 0xcdc0e8880a8633 0x20b409f83188c6f 0x213c02a86370396 0x38d44964055916e) (w 0x6dc5598abe8633 0x1f941cf86990cae 0x2c1605684509403 0x152431284311226)))))) (q (q (q (q (q (w 0x1dac4fe8923168a 0x1f94252855d0b6e 0x2c125abc9251256 0x24ac3128913087e) (w 0x28040d88b0596ae 0xb1415c82bf10f6 0x1540df82c71256 0x3dc49788b7119e)) (q (w 0xc4c34c4055855a 0x2d5e11c8d3c9403 0x2d5c4958aef157d 0x1f94500887b157f) (w 0xf240e38329150a 0x3dc49783a50386 0x28041e44a85855a 0x2e843244a01873e))) (q (q (w 0x15945f886150eea 0x2b42577c8cf027e 0x8c422f847f018a 0x22545b486490aaa) (w 0x2bbc4918ae10d1e 0xe8c43d836f124a 0x16fc65485b6818b 0x189410a87751226)) (q (w 0x24942b28b5797e2 0x2ac72a4b69827e 0x244c031829b087e 0x2da44918625042a) (w 0xdbc50083a310f6 0x20b450080c51256 0x24bc1568055150a 0x21ea031c8cf01ee)))) (q (q (q (w 0x35e44bf40c58c3a 0x195c06283491016 0x280445b86990d36 0x24bc542882d027e) (w 0xf2419488cf01ee 0x18e02a8063055a 0x25fe07b8ae1125d 0x195c3478c811309)) (q (w 0x6dc5598d7912fe 0x3dc49782ad124a 0x180432d468f916e 0x15642ab88950d2a) (w 0x225643d813b168a 0x24b43ba86b315fd 0x6dc3f28d791362 0x22dc44a89250376))) (q (q (w 0x24ac1d183a506de 0x213c50088cf0d1e 0x3dc497805500c6 0x2afc1a6468f855a) (w 0x6ec0db8ab30fca 0x213c500868f0792 0x3dc49788b700c6 0xc62031c055055a)) (q (w 0x4fc0e888b70c6e 0x18c15681cb105a 0x18c0df88cf109e 0x28bc4914063855a) (w 0x23ec4948c5d15de 0x249409f8b568d1f 0x21ec416868f1256 0xe7c1d183a50d26))))) (q (q (q (q (w 0x3dc49788cf06de 0x2494031855d00aa 0x32ac491468f855a 0x1dd437189691c46) (w 0x202c70b8d790b6a 0x2256492855d116e 0xd1c1a480c51a39 0x233c34783c9112a)) (q (w 0x15415680f7125e 0x34f458240c580c6 0x1dbc4bb867d0bda 0x6dc5598d790b6a) (w 0x31442781bb0362 0x24bc45b88cf124a 0x157402a82ad01ee 0xc64427405580c6))) (q (q (w 0x2d1431b81bf03a2 0x18c02a859d0b0e 0x3dc49788b7119e 0xe8c43d4055855a) (w 0x115c2098a3c80c7 0x16d42db84f5009a 0x1b844f6818d031e 0x1cc2026c13f0daa)) (q (w 0x14b429585c50aea 0x2ab453c87731906 0x24bc49388f9125a 0x233c4978377124a) (w 0x3a22062c8e5145a 0x244c49788e5145a 0x227431386291256 0x1544728377018a)))) (q (q (q (w 0x1c72062c8cf125e 0x4fc2bc835b009a 0xc94041870e809b 0x70c0e38e170fca) (w 0x249c47c804d105a 0x13649288b710f2 0x24ba07bca590641 0x25dc552404d809a)) (q (w 0x1e042968a42831b 0x25dc397867b0cf2 0xd5c544871b0b8a 0x834556892d05ce) (w 0x31446788b7009a 0x13602a889d124a 0xb9c5798e691c19 0x21e449388f9125a))) (q (q (w 0x1341438925116e 0x227449780c5119e 0x3924579404d80aa 0x249c47c81c3105a) (w 0x13419b880b10f2 0x213c06288cf116e 0x2d72026c92f124a 0x1f9419b80831c92)) (q (w 0x70c0e3880b1c2e 0x46c4ed42ad916e 0x1e840d289df022a 0x23e4388870d0dc2) (w 0xab4416431990f2 0x24bc467804d06fe 0x15444e884f018a 0xab616a8e1c809b))))))) (q (q (q (q (q (q (w 0x115e19a820d0641 0x2f8227ac1c31015 0x183458b86450a36 0x1efc58c86870aba) (w 0xd5c38d871712ee 0xcd40f24637896a 0x45408d89df065a 0xc6452d87a319ce)) (q (w 0xa1412182410e36 0x4fc31b8aff050e 0x24bc5568e9706fe 0x244c313892b109e) (w 0x24b4173889d0c52 0x45433041e5916e 0x233c0f2804c8483 0x16c2026c0c500aa))) (q (q (w 0xdfc17d41e58a5a 0x6c40db882d1af2 0x1344678aad124a 0x1a22121c92f018a) (w 0x1cbc2e243198ac6 0x6fc12143358d4a 0x3da026c0c5009a 0x24b41738ceb04fe)) (q (w 0x15444e88b7119e 0xa144e183b8818b 0x31449682e70502 0x15444e88b7119e) (w 0x38ca062c8e5145a 0x1a5c2cf8c490bee 0x24ac48986150d36 0x23ec49486270c52)))) (q (q (q (w 0xdbc0268055113a 0x233c0628375105a 0xe7c03140c591ca 0x1a5c2858ac480c7) (w 0x185466280630d36 0x189c314892b1226 0x15444e88fb1252 0x1942026c0c5009a)) (q (w 0x1df40fa85c50cba 0x18e30a864880ab 0x1702062ce17109d 0x12d432540f78a36) (w 0xa7c11f8cbe8487 0x19c210459f8536 0x18222d8c60b15a6 0x358a31bc26b04e6))) (q (q (w 0xb3443d44bd897a 0x364357466185a6 0x1e1a347c35b06ae 0xc4434b46af9c7e) (w 0x1304583470f8626 0x17dc260864a8e63 0x1dce3988c4a8983 0x225641c86591075)) (q (w 0x23ba4bfc3330775 0xccc41049df8c4a 0x296631489209403 0x4e23e1c7c305dd) (w 0xe6429e4a5b805e 0xa9456a4a85872a 0x2a9626a86529513 0x318a55fc62900f9))))) (q (q (q (q (w 0x1e44ec4ac5849a 0x2bbe34085b495ab 0x16d2514ca291c41 0x17e470e4af38a46) (w 0xdb413683b2960b 0x1b440ac4b4586d2 0x115434541598002 0x2d5e1958cd50e72)) (q (w 0x682348ccff0d21 0xf4428c4b6992ba 0x3643e14ba1879a 0x2ac6a840d983c6) (w 0x2f2e60e807c8f87 0xefa5f0c29500f9 0x2e445de4bf1855e 0x29457e4c4b823e))) (q (q (w 0x318e1c3882a98bb 0xdb2640cd2f00f9 0x32a6127836b1686 0x25a655c4730b71) (w 0x82c4d24097849e 0x14842498b6c99ab 0x2ac14e4ce387f2 0x33fe6cb8cd099d7)) (q (w 0x33fc2bc8d9519a1 0x10bc0244cff95e6 0x1f8c24b87ee8093 0x189c03e442f9a62) (w 0x354626a8c149a63 0xc8a6b1c6251281 0x158c3ab470b8e16 0x1ffc68187f69c13)))) (q (q (q (w 0xccc1a087fe9c1b 0xccc19b88029c3b 0x33262b18cc89c4f 0x38ce70b81130fed) (w 0x37f271ac283077d 0x2a926fec209001a 0x186c73e4e3d8f42 0x20742b28b529c93)) (q (w 0x44006817c96a7 0x18141eb8c969c97 0xe6c1cb8e10992f 0x395639f83fe9c9b) (w 0x216272cc6150fdd 0x26aa730c6270c2a 0x288465e4e6387ee 0x342e4a68d0a9cfb))) (q (q (w 0x3a266e28dfd0c0d 0x3a5e31486271239 0x1f274fc3330fb1 0xa9474f4ea39d2e) (w 0xdbc752c3bd0776 0x2d062ae8b409d4f 0x1f9a754c2d31be5 0x244a755c7f30ac6)) (q (w 0xe1c4aa4ead957e 0x1840be4eaf906e 0x20dc0a089369d63 0x37f4725836c9d67) (w 0x15dc2b9873a9c97 0xd722bbc6a90ae7 0xef275ac327050a 0x1c64391835b04fe)))))) (q (q (q (q (q (w 0x2f3213fc6db0db2 0x1c1a75bc5b9091a 0x3ada383c5230666 0x172433b4eb78a46) (w 0x8ac3234eb98b9a 0x31de63b88ee9d77 0x3af6491811f1171 0x3afe34f82270d49)) (q (w 0x1a143448455185d 0x30be50a8e2088ab 0x185403182cd1d11 0x30be61783be9d13) (w 0x27ce36e828113e5 0x5f2728c1671ca1 0x392a760c003000a 0x221c7214e4b8b16))) (q (q (w 0x1c0088e189d87 0xc00281849c33 0x3b160a988ac830b 0x162a763cc791c85) (w 0x17e43254ec98732 0x48e36381229d97 0x55a363c2d31609 0x792000c0010da2)) (q (w 0x148c33e41578926 0xe5443d41e58666 0x2c1619988b48da3 0x1dea766c3330a79) (w 0x3b3e00680070022 0x3400380110ef1 0xb9c26a86549da3 0x251c48389929da7)))) (q (q (q (w 0x15944124993910a 0x3b5e1358dfc9dab 0xe8c6464ed9846e 0x3b760db885a9db7) (w 0x68276fc1c31061 0xe7c6e24ee1827e 0x27d44494ee38746 0x80c16c4ee58aca)) (q (w 0x2444224ee783fe 0x189446c4ee9919a 0x1b8c0d08d5c9dd7 0x1c643568eb49ddb) (w 0x1de275ac6db0dba 0x189c4a04eef8c4e 0x3bce30a8cc49de3 0x3b425cfc76b173d))) (q (q (w 0x14bc3e64ed19292 0x16d42db8d7f0932 0x3bd66fe8e049aff 0x205a3f6c7ed1c31) (w 0x14bc4004e198a5e 0x20ac2bc89209def 0x1f9471c884e9df3 0x24bc55686889df7)) (q (w 0x3bfe21f886e9dfb 0x3b6a780c62712a9 0x18540354edb8406 0xda41f9858480d7) (w 0x16160b585931aca 0x20c3f381530fb5 0x1fc26b2c1a3033e 0x192a781c91f0932))))) (q (q (q (q (w 0x71c53d4f058bc2 0x8240038dc69e0f 0x54c48a4dc7801a 0x68c0cf80911dd2) (w 0x32761d18c9c9dd3 0x3272784c15311b5 0xe8e1d1861d161a 0x228a30ecd3b11a1)) (q (w 0x5044684c9d8eb2 0x2dec4b4882e9a77 0x3c360f4860a9e17 0x156a767c8351d9d) (w 0x319a560c5591582 0x16361f7843d0b1a 0xaa224dc0ad0935 0x80c1d142a984f6))) (q (q (w 0x25b6073896c8747 0x131a646c2031919 0x172c61544c789fa 0x30ae2e58c5289fb) (w 0x2cf2629cb0f1945 0xe742c24b3d83c6 0x328e6ef836a8b0b 0x163229dceb90a75)) (q (w 0xfac265458d975a 0x242c4d588f88997 0x37245994ddf879a 0x1f3a787c8131256) (w 0x37f2788c7e70aca 0x162c77a426f84de 0x14d60a485349deb 0x363634c83a91b19)))) (q (q (q (w 0x1f32789c25d06ad 0x32846bd4f158a52 0x2d24575866f0b82 0xebc4674aeb8b0e) (w 0x3c5e0a4883a9af7 0x3c66468856f1045 0x20e478dc0831125 0x3c7642d87f11272)) (q (w 0x3c7e1c7838d1a15 0x3692790cba111f1 0x148c469427584ea 0x2f1c68c48cf919e) (w 0x15bc44a4bc7849e 0x1a1c6a4868b0d0e 0x35262168776912b 0x3c8e4a28523125d))) (q (q (w 0xf22792c23f06b5 0x1d21d0c3a10572 0x4fc1ac407588d2 0x368a793c37f08d3) (w 0x3c6c3ed4da38ade 0x21da78dc8d11046 0x3cae3bc8f298c4a 0x3c1eb80af0915)) (q (w 0xd5a796c00907aa 0x148c7084f2f847e 0x1e45674f3190f6 0x133c2ae899a9e67) (w 0x24ac29189409e6b 0x384c70088509e6f 0x3c6e78d88449e73 0xc6279dc1e91b49)))))))) (q (q (q (q (q (q (q (w 0x1d5a18cc5630f82 0x321c63047c18aca 0x3cfe04d81da9e7b 0x3d060b6815f0ef5) (w 0x1564267855d1785 0x25442f4bc38ab6 0x39161288e44812b 0x1dbc3968977196d)) (q (w 0x18d45d84cb78eea 0x2ec665b85b90c72 0x155a65bced511cd 0x7043f74ed58b26) (w 0x3d16291892c9e87 0x32325f8c33f17e1 0x1ae0358ad704da 0x3a527a3c8711365))) (q (q (w 0xddc1754e958d26 0x3d2e56484829e93 0x3d3647985791049 0x3c327a7c52305d5) (w 0x11fc2234f0d941e 0x25625c80949ea3 0x39d27a9c09f1bb1 0x30dc5a34e758972)) (q (w 0x6e44044f55887e 0x3d664e08bd29eaf 0x262a7adc407159d 0x2b479e498b82e6) (w 0xf541eb84829e7b 0x335e0b78cd69ebb 0x118e1f7846318cd 0x3d7e2e885d30c89)))) (q (q (q (w 0x312051c0a310bd 0xa3c05740c59c66 0x38ce1658dfc90bf 0x217e656885f0c15) (w 0x182a7b0c9891be1 0x1145504f639b9e 0x3d9e29488089ecb 0x320a79dc1f91e75)) (q (w 0x3cea7b4c3870cb2 0x3d46b54f3b83da 0x233207ac133026a 0x5c43bc4d6b9dd6) (w 0x18540964eeb82da 0x389e71388ae9ed7 0x151a78bcf171275 0x2143f94f6d82a6))) (q (q (w 0x25a43af8f6c9edf 0x5241bf8a6c8ebf 0x12644fa8be69ee3 0x3dd60e387d89ee7) (w 0x3dde49b86251229 0x67a7bcc62512a9 0xb242604a1b9436 0x329e1f48ca69ef7)) (q (w 0x3df6426849710b1 0x2dea7bfc33b0d49 0x23ba602c375180a 0x38741df49af935e) (w 0x318e63189209f03 0x208c4228c391e35 0x213261cc8d111ba 0x29da78dc82b182a))))) (q (q (q (q (w 0x7a460e4a77842e 0x1aea7c1c16702c6 0x17ea169c2cd05a6 0x58c0f64f858462) (w 0x70c1a64f8782ce 0xa7c1b78d189f13 0x4345b54f8b8776 0x3e3e36587269f1b)) (q (w 0x2daa7c5cf8b077d 0xb447194f91853e 0x3cfe79f81aa9c67 0x3e4e4718a731099) (w 0x1e666d18acb0f31 0x11be23b846f1769 0x1dac0d084730b6d 0x15243b289fd0dc6))) (q (q (w 0x82c14b446f88de 0x68c192829f00f2 0x1cb43718713077e 0x11de0df885a852f) (w 0x210a565ccbd10b5 0x1f2062ce17018a 0x15bc7b84bb5858e 0x29b60a48a6c9ee3)) (q (w 0x2c3a510ca210a31 0x135478d4f958952 0x3c6e4898921122a 0x38560cf89691c29) (w 0x3d8a71dce3b0fc9 0x25746364f63849e 0x6cc41c4f979366 0x4fc5b48bd29f33)))) (q (q (q (w 0x123c2b085b696d3 0x3e7615987f09f37 0x2a827cfc485123d 0x2a8206dc4eb01b6) (w 0x3afa550c4f9019e 0x188439e4ebf8036 0x3e862bc8d688e7b 0x2a1a7d1c1af1e05)) (q (w 0x33c0cf4c3f987e 0x1dda067c1090266 0x22a27d2c127024a 0xd1c6854fa78c4e) (w 0x5c460f4fa98692 0x3eae0a98938983f 0x366a7d6c3331185 0x284c3e84d9b8016))) (q (q (w 0x36be6d788f09f5f 0x1e527a8c45f1ea1 0x27fc2a444298852 0x27fe45188e68f2b) (w 0x7aa7d8c7cb0ca9 0x2cca7d9cceb014a 0x3ec43b54fb5944e 0x376c32c8fb49f63)) (q (w 0x34bc57e800c9f6b 0x28840d24fb7849a 0x3eee09f8c4a9f73 0xb9c6254fbd85ce) (w 0x3f0650c85169f7f 0x14627e1c4d50a95 0xb0c03e4b4f969e 0x3f1e0e288169f8b)))))) (q (q (q (q (q (w 0x111a7e4ccef09c5 0x1c6d34fcb88c2 0x34a4639400d801a 0x3f3617388d89b4f) (w 0x3f3e0a088711039 0x3f464018113115d 0x3f4e133825d06b5 0xea2713ce1d1c4d)) (q (w 0x269403e45998b32 0x1a345838a0a9fab 0x16f46344fd78b82 0x18843384c699416) (w 0x3d1e0a98f468ce3 0x335e1fa8a2f19ad 0x3c2e7858e1511a1 0x3f6630a899d08c9))) (q (q (w 0x3f6e302845f0259 0x238a7c5c24f1f15 0x7144044fdd960a 0x3f8616e83669fbf) (w 0x9127f1c1d11011 0x113421bc4370e8e 0x3db42a5825900ba 0x1acc3b1835d06b2)) (q (w 0x54c32a87a70f4a 0x1d1e2ae854680bb 0x222a7f2c1411909 0x181c305860d0862) (w 0x24bc09d856f0bca 0x34185839706da 0x24a447d822b0522 0x222e138824f06de)))) (q (q (q (w 0xc2c741ce791d05 0x244c4f1816d06da 0x213c5f580ad014e 0xef439186d91126) (w 0xdbc445829d00f2 0x1dc4472829f049e 0xa52445c34f04f6 0x244c1b6830b1d06)) (q (w 0x278c026816d015a 0x278c38480a1014e 0x3a0e02680a1014e 0xaee05882bb0529) (w 0xaec7f3c43f0ab5 0xc2c002800b01de 0x4ec026836b06da 0x1c8c36c884f0342))) (q (q (w 0xaee03c88e5077a 0x1f27f4c4b90c91 0x3fb65438feb9f16 0x15f420c82e91625) (w 0x19e4328864f0af6 0x2ab44458efd14f2 0x24bc47c8927125a 0x1c9451b87230f96)) (q (w 0xdbc1dc872712ee 0xe541cb882d053e 0x23942e1824f06ce 0x3fa2589ce79058e) (w 0x198636386611d02 0x90c24685b71249 0xb446e24e818c96 0x2a244728e81071e))))) (q (q (q (q (w 0x18a448988b70bae 0x18a448986610fca 0x176c5fd887a8cc3 0x93c73c82950cb6) (w 0x176c330889c8bb7 0x1b461cc86d08cc3 0x91c1c782b91a31 0xe341c7887a97f7)) (q (w 0x39e645583f4871f 0x294a740c0ef05e9 0x3f827f7c61b087a 0x3f865088321049e) (w 0x3f847f8c7231f15 0x15227f9c8fb073a 0x23ec7f84ff58aca 0x1344cc88e5145a))) (q (q (w 0x93c445865a9fe3 0x68403c89a49fef 0x5d46f6884f0456 0x2f3c09d8ff71246) (w 0xe6c1cb82dd10f6 0x28447f08321049e 0x3fcc4168ff10db2 0x1344cc88b711f6)) (q (w 0x278a7f0ca2d11ca 0x5dc0bc843f19a6 0x3fce10b8cea9fe3 0x20b42b78bfd1ad1) (w 0x3fc44918ff31ca2 0xb744898bcf0276 0x28444fe83210c4a 0x23ec1278f8b0e46)))) (q (q (q (w 0x24b45168fe1125e 0x1344cc88b711ca 0x39466f7838e97fb 0x1b8c7f0c1a1109d) (w 0x26943d380791a46 0x23ec55685e50ca2 0x2fb409d87090b86 0x18b46d2836705ba)) (q (w 0x24b447d8bfb049e 0x2664728824f18e6 0xa72691cbfd009a 0x36960b881a71cca) (w 0x2492732c5e51349 0x1b642c3876b1772 0x1e403081a102fa 0x3fc6427855d0276))) (q (q (w 0x3fc46518e650c15 0xb143f287091b4a 0x2fb40c988fb1a32 0x31cc6918aed049e) (w 0x2ff41278e5106ce 0x399a5fec04d1332 0x1c2403089e319d6 0x269414a877117da)) (q (w 0x266413d834f049e 0x1dc65fe820b009a 0x222c74182bb1245 0xdbc1ce8c47105a) (w 0xa5414f89a50ee2 0x2ff4105804d049e 0x25c16d42bb9332 0x1844f181ff0406))))))) (q (q (q (q (q (q (w 0x18b45f6870918e6 0x93c14a89a50ee2 0x26645fe820b009a 0x278c053884e9117) (w 0x2f3c09d80610342 0x82c4d28079188e 0x3e2c39186d917fa 0x26643b888e5145a)) (q (w 0x348e445804d11f6 0x369609d816d1fc1 0xb7415d8aad0ca1 0x222c6918da5179e) (w 0x82c4d28079125a 0x1c8c3e586d917fa 0x1dc44728a2d1f16 0x170c02688fb1332))) (q (q (w 0xaec6d28bce9ca3 0x39446f2888b1a46 0x28b47c587230db2 0x93c4d2829500f2) (w 0x2ff4105877111ca 0x23ec026862d1332 0xb7412683668577 0x82c10b89b913c6)) (q (w 0xa746758e70849b 0xe5c5ba86968ee3 0x26661278ad69117 0x30ca5bac70f1a39) (w 0x26644954bfd844a 0x2a724ccc04d0576 0x34641b7838f145a 0x23ec02685ed0c7e)))) (q (q (q (w 0x30ce30682bb1256 0x2f3c076855115e1 0x11fc18589e3088e 0x293468c803315a6) (w 0x182c47d864115ba 0x348e127860719ea 0x9340b587711a99 0x2fb4384882d159a)) (q (w 0x28dc343836f070e 0xefc39187251422 0xa7c16388e5145a 0x93c303860d116e) (w 0x93615d892b009a 0x21ec6198d230c95 0x93c303824d0cb6 0xaec495804d1aae))) (q (q (w 0x28b44bd8b5e849b 0x2ab4126477191ca 0x248a126c999125e 0x2c4a284c9250a12) (w 0x239451683bf155e 0x24ac45b829f058e 0x25ee02685c30576 0x2f3c6418ded1bb9)) (q (w 0xc2c4728a2d105a 0x34641b7838f0da2 0x23ec4978aad12f6 0x24ac2ed81ff125a) (w 0x134126824f0576 0x25ec30a888a92f7 0x13412685db049e 0x1522126c2bb1256))))) (q (q (q (q (w 0x136c39c813b0ada 0xb7417484e906da 0x1e1c3a686510c9e 0x19e420c85f50f02) (w 0x10c447c89270cf6 0x16dc2de892489b7 0x136c32b8ae10aba 0x1f2c4bb89ed145a)) (q (w 0x1c8c393872b13fa 0x2394416848d077a 0xdbc1ce89cd053e 0x86c2fc8df3198a) (w 0x222c68d887b18e6 0x18242e1892d116e 0xaec4958615009a 0x12f416b8c9889b7))) (q (q (w 0x17b44be44bd88ca 0x13a63248645053e 0x24a447d8a2d097a 0x1a6c285865711ca) (w 0xaec49586150d2e 0x7fc30a8d1c897b 0x2b8465089228bb7 0x24942db855d0aca)) (q (w 0x244c4f684b51592 0xef4314882d0e56 0x12342ed836f073a 0x24a447d85f9139a) (w 0x12f22edc29f11ca 0x12f6026887b072e 0x227425e85db1be5 0x92c15d892b049a)))) (q (q (q (w 0x213a25ec04d09b6 0x24944898b671ee6 0x11942de8ac9194e 0x157430a892911f6) (w 0x176e2eb864489b7 0x4ec270819309b6 0xc3c16a8df70fca 0x2dd468e850b1ab6)) (q (w 0x12f41c98bf31c0e 0xaec495804d0c2a 0xd9c3cf87be897b 0x170c30685ff0d0a) (w 0xaec2ed892a89b7 0x32240df8a7a89c3 0x1e9c3718efb0362 0xb54556865109b6))) (q (q (w 0xd9c1e4813b05ba 0x24ac2ff8da706d6 0x93444e892d0576 0x13425e892f0b86) (w 0x70c32f880a89b7 0x176e4928579105a 0x3bea32fc4b51cdd 0xb740db83690276)) (q (w 0x1b8c3e581cd0ca2 0x2a5c3ba876b1016 0x197c49285db0b6e 0x1234497892d155a) (w 0x227445b84db09c2 0xaec49585c3049a 0x249226dc04d097a 0x244c33082430af2)))))) (q (q (q (q (q (w 0x1f1c39689ed0c52 0x183455686870f92 0x17e466282d1105a 0xdbc1c7838d0722) (w 0x93444e804d09b6 0x12f449782bb1256 0xccc5568a8e89b7 0x239430684e1925e)) (q (w 0x4046bc45db86de 0x266c25a8ac914f6 0x193c31484cf1226 0x146c391855d0f96) (w 0x29e427483bb1906 0x176c1998aad0cda 0x24b449488fb06de 0x239449785c3113a))) (q (q (w 0x150402781588203 0x3bec32780bd0b6e 0x1af44f6811b022a 0x1cac71886d90f96) (w 0x213c71d87230e52 0x1f940d682a51512 0x24944c28d790382 0x1341a788f910f2)) (q (w 0x170c126889d125a 0x136c47288b70666 0x3e8441684bd155a 0x24ac246865f124a) (w 0x24bc126889d0576 0x136c47288b70666 0x31ca2a0c4bd155a 0x2ab42a084e90bfe)))) (q (q (q (w 0x136c08088e50666 0xaec495824d097a 0x1c9a080c04d116e 0x1504544864b031a) (w 0x1f9416b8a2d155a 0x24ac126889d116e 0x136c47284bd0576 0x406080820303fe)) (q (w 0x28dc5a38b3b0a11 0x19e431487b11226 0xaec49585ed0bb2 0x146c58b8d78831b) (w 0x25dc342867b0aba 0x1c943938913146e 0x192c14f83bf0c52 0xe1c41681c1031a))) (q (q (w 0x13a430685fd09c2 0x22dc5168aad0a82 0xaec495824d113a 0x136c47284bd125e) (w 0x93475641018202 0x248c6eb882c831b 0x12f62ae85630af2 0x1a1226dc4491ca5)) (q (w 0x28dc497860d155a 0x249424685b70eda 0xaec495818d096a 0x2aa427a88e489c3) (w 0x1cb44bb8aad1512 0x158c2db87750ede 0x123445b84db1246 0x249425c87e511f6))))) (q (q (q (q (w 0x24a47ec892f096a 0x2274026818d0962 0x13d615d892b049a 0xda40838ab3171d) (w 0x4ec0a0884f0356 0x10fc23f89230a92 0x181438989fd0862 0x16dc27087750ed6)) (q (w 0x24bc27a882d0af2 0x40449488b71fb2 0x12d449284b1091a 0x13415d892b031a) (w 0x2a241c988e488ff 0x1db43968a371dfa 0xdbc2b285b70eea 0x17ac2708eba89eb))) (q (q (w 0x1b4449785f90ac6 0x248c27a882d073a 0x22dc026843f08fa 0x12e43f2848d0202) (w 0x24ac0c684b5124a 0x11fc126889d0576 0x138425e892e88fb 0x249423e86050c2a)) (q (w 0x24ac026818d096a 0x122223ec1010576 0x121a10cc5eb0432 0xda4300816d10be) (w 0x101c4f182f10e12 0x21ec1c78cad0432 0x9cc08082ad05a2 0xaec495864b0c8a)))) (q (q (q (w 0x158c7204219809a 0x146c58b8925097a 0x25dc342867b0aba 0xefc3928727146e) (w 0x24ac0268aad145a 0x9ce472892f0576 0x183414f89cd0432 0xaec49586450c96)) (q (w 0x1a5a10cc18d08fa 0x13a432b8aad1cb6 0x24940d980c488ff 0x1f942b183250382) (w 0x248c54486850502 0x1cb43898a3704e6 0x20b43dc87b109b6 0x24bc55687710cf2))) (q (q (w 0x28b423f860d0c2a 0x22dc47d804d11ca 0x11f4126889d1252 0x17dc2fc85ed031a) (w 0x9ce15d892b0432 0x24940e981bf1df5 0x180454d84bd0276 0x1a1430c8da710f6)) (q (w 0x1ee43d886e3146e 0x22744978aad0cf2 0x192430685ed049a 0xe3c1e4832908fa) (w 0xaec49582190bf2 0x24ac3248615009a 0x381a25ec47d0576 0x69c24444e18cd2))))))))) (q (q (q (q (q (q (q (q (w 0x1d9437185dd1df6 0x10c4491813b16fa 0x24943028ca106d2 0xc3c2858507162e) (w 0x24bc2fc838f113a 0x360c4f144f589c2 0x39a470b45079606 0x2e8a284c1a31126)) (q (w 0x146c405850f03a2 0x25dc33c8677066e 0xc3427285090dba 0x13445b836905e2) (w 0x2492284c923155a 0x2df42a486771d0e 0x1b6c36e8a5f12ee 0x38ec284813b1df6))) (q (q (w 0x110c4918507109e 0x22743028431087e 0x13d4497838f0bda 0xb2c43d84e1155a) (w 0x12f431f82d50bf2 0x11f40c6821904e6 0xaec495824d0202 0x18fc64b424d809a)) (q (w 0x6340808929097a 0xaec49582190bee 0x33a423f4101849a 0x93408088e5145a) (w 0x24ac47d804d0bf2 0x40610c847d0576 0x1c3a0c6c09d0911 0xe441e442198c2a)))) (q (q (q (w 0x5b4058424d8652 0x9ce14c8d9b183a 0x367215dc34714ad 0x23141c7c8bb1462) (w 0x344223ec8211186 0x338223fc399072a 0x47c3e88df10cea 0x1e8c50f87650e26)) (q (w 0x1cea25ec4d50ec2 0x2dca27ac51d0a42 0x22ba283c7230f5e 0x22ec14f82c7141a) (w 0x15742c3836f1d2a 0x224430a8ae10d2e 0x22fc31286291182 0xdc60145099166))) (q (q (w 0x22e22a0c9a5179e 0x231451285871146 0xdd43ce8a790e46 0x6cc4578e271042) (w 0x97c5fe45d9837e 0x31ac7c083390cfa 0x218c45e88af1c4e 0x25dc3ba872d0ffe)) (q (w 0x2b422edc5b50ede 0xb1c14c865f8c02 0x189446085db0376 0x10fc28b88b507f2) (w 0x1d5c3b588b9144a 0x4042ec88bb0b6a 0x11842ae88c31ba2 0x19863b589b08bb7))))) (q (q (q (q (w 0x1a5c2a086151dcd 0x350c17a8a671ab6 0xe4c1b480e71166 0x6dc0dd81a90d42) (w 0x150421f8bbe8da3 0x145445c84cf0ab6 0x41c45981010eae 0x1dac3508a250352)) (q (w 0x15e43ff8c2d188a 0x6c441081bf1176 0x230c0db86d1118a 0x22e40a485488da3) (w 0xfdc2458acf0862 0x22b451289fd0a2e 0x1dc661685b48ec3 0x22423b0c7610201))) (q (q (w 0x18a42ad85570bb6 0x133c46187571172 0x1ffc61688b70a2a 0x1e7c3b088b48f3f) (w 0x6c441081a9020e 0x289436888ad185a 0x6dc3ff87710ed6 0xf020d4c1bf1176)) (q (w 0x15021e0c72d053e 0x141452a86d18f36 0xb6a3b0c0ad1166 0x15023cfc6430462) (w 0x28cc45147a39166 0x20823f2c5250b72 0x6c41e281a91a2a 0x6a43cf85ea8353)))) (q (q (q (w 0x2b3c30186011172 0x33ac245826b0192 0x2c8c01c8d531b42 0x35d20d4c0ad14aa) (w 0x9ae2f586430462 0x18544ad84cd1655 0x231434d861b0c02 0x22bc3ff8c2d114a)) (q (w 0x6bc0c881ad1176 0x60c0d981930362 0x6a400280031172 0x22b414d829f19d6) (w 0x3d623cfc0ad134a 0x217e457880b86ea 0x11445408fc90aa9 0x32442f82c7037e))) (q (q (w 0x10fc0b08d6d1042 0x8fc14f88ad0f3e 0x4ec675829b134a 0x333a0d4c0ad0352) (w 0x1e542db479f9502 0x6a610b81a88f2b 0x35c242fc0ad1709 0x3243ff82db0fca)) (q (w 0x2bf452a81071b1e 0x22e424681011186 0x181c3208af7159e 0x28ec1ee829d0bca) (w 0x2b442f848b0886 0xb6c4da8d7090f3 0x152c4fe80c90ed6 0x190426a88790276)))))) (q (q (q (q (q (w 0x10c424688b915ee 0x2b3c46181010c0e 0x217c2f2848b07ba 0x2b451d829d15fa) (w 0x22e42b28bba90f3 0x151c26a88c29123 0x40445c85651122 0x2e34410816f0276)) (q (w 0x6a443c825110ca 0x22bc159880a9123 0x12d40df87d91182 0x208444888bb037a) (w 0x1d84456813b171a 0x12340d48879047e 0x2f4c0a489c09123 0x22bc45c82b306ea))) (q (q (w 0x1f64410899b1182 0x6cc2de84b5037e 0x230a44ec8ad037a 0x41c45c87ff0fca) (w 0x227445d8d9311f7 0x29546c780e90202 0x22cc45f848d1122 0x219411f8761015a)) (q (w 0x22460d4887904a2 0x273244ec1491fe9 0x9dc46088c50bba 0x20840d787d9094a) (w 0x289452f876b113a 0x40428b88fb0eaa 0x22b40838d8f18aa 0x23ee45c83f710ca)))) (q (q (q (w 0x29b4462836f15b5 0x22e441085651ee2 0x23ec52a49239176 0x22b445d892302b6) (w 0x944432823f0ec2 0x10c46b684890352 0x224424386010876 0x3a4247dc879015a)) (q (w 0x20841ba8a6d02aa 0x23ec0df88af0366 0x35b424388b90862 0x22b443c823f1122) (w 0x6a605681a90ec2 0x6a414e85e50a6d 0x6e4713879c8ec3 0x8fc1ad87170e46))) (q (q (w 0x22b41ba81490ec2 0x22e40df88af0016 0x14142a081aa8ec3 0x141600588b30ec2) (w 0x41c2a085db1159 0x1d9c677855b0356 0x2c282816f0dde 0x179456645059166)) (q (w 0x21940958067053a 0xc3d1412b8a0a 0x176e61288c48a0b 0x389c76b8b350bb2) (w 0x230416188c31ba2 0x6a445a88bf0c4a 0x25dc08081b90ffe 0x14144568bd30e4e))))) (q (q (q (q (w 0x354c457829d053e 0x6ac0df8107006e 0xeac34d45058256 0x18944608615184a) (w 0xa722ecc58715f6 0x176446282170b3e 0x6a445a88ad0306 0x4ec09580050006)) (q (w 0x6fc45788210a0a 0x60c10b89a48307 0x69c095c8210256 0x23046348ae08307) (w 0x29e432b88c513ca 0x230c6e88e2716c6 0xdd40dc88b3117e 0x1e9a282c1bf115e))) (q (q (w 0x19547138a4d0782 0x13546a685c30bca 0xa521e0c2dd0a7e 0xecc5a886910bca) (w 0xf0445c85570b0e 0x2f3c1b782f101de 0x22bc0dc824f17da 0x14144568101037e)) (q (w 0x29c43281831042 0x230c0d4812b0142 0x126444c412b8366 0x228c51985b90f82) (w 0x159423a8b808307 0x13540d883c19042 0x157456186988a0b 0x231421a86570a8a)))) (q (q (q (w 0x42c59a8aa71666 0x218c45e87ff1c4e 0xf02085c8af09aa 0xff4282810b035a) (w 0x27f44bb89ab07f2 0x1dac3b7872d144a 0x42e0c184d50eea 0x16e42da84991841)) (q (w 0x6a445a8a310216 0x28c2085c12b1176 0x142423e41838256 0x3bc2ab8195062e) (w 0x2fb45e7836f188e 0x6a445a812b02ea 0xca452b88ae862f 0x2c644c2836f06ee))) (q (q (w 0x282445743c19b9a 0x208464c829f058e 0xf044628ed512b2 0x22cc45f85570aba) (w 0xff62dc876d146e 0x335c30a89a91931 0x15341e088c50b4e 0x28dc45988bf0aba)) (q (w 0x22ec1fe85b90eda 0x9ec05389e90256 0xf043578580886b 0x10d41c188c51b9a) (w 0x6ac05389e909be 0x1454289810707f2 0x22c445e83fd099e 0x1db451b8a2504f6))))))) (q (q (q (q (q (q (w 0x1894460876f12ee 0x16e43b58317115a 0x22d409588bb0932 0x42c45c81830352) (w 0xb1c5e988ae8783 0x219410b829b053e 0x69c0b0816f1042 0xc5c45683c102e6)) (q (w 0x1dd439686251182 0x6a445a84990b72 0x42c45c812b1176 0x195c28443178306) (w 0x20841ba847d16c6 0x5d43688a488783 0x22bc71383c087fb 0x26c0d783fd115a))) (q (q (w 0xc5c3ec81b50376 0x22cc08588b90306 0x22dc09581a9116a 0x1854529410b9186) (w 0x389c0628a728257 0xaac1578f7e8307 0x28f20d4c3bd0776 0xda218bc49f0946)) (q (w 0xe4c58e85570f0a 0x357c2ab43c18b0e 0x1cfc65243fd8aaa 0x45c08e81510d46) (w 0x26ac20884d50a2a 0x11f64af83ba886b 0x2142282c4d51781 0x14264d585171d7a)))) (q (q (q (w 0x230a2cfc333118d 0x1a4642d85d9972e 0x2362357cacb1185 0x30aa368c93702a6) (w 0x94c62646ef88b2 0x10142f54761983e 0x1d9e5018f26880b 0x37c23c2c2c30cb5)) (q (w 0x21e628b87a39432 0x226629488918226 0x23ee6f88a1518d9 0x254a491c4790a2d) (w 0x256603e892f8c4e 0x247a4afc629123d 0xdc40fa497b8c4a 0x26666c9893892fb))) (q (q (w 0x3a4a4d4c11f1259 0x47c28c49b58886 0x27960e388389383 0x2b224f4c40114c5) (w 0x16c250cc4b11976 0x71c3f845b1887e 0xb2c1688d0a945b 0x18c11b89cc8597)) (q (w 0x298e14e807c9467 0x381a54bc43f12b5 0x4345394aad94ce 0x2b43574aaf8662) (w 0x2b0e57e82da9567 0x93c14c822b1349 0xe740af836a9597 0x2bde7f9877695b7))))) (q (q (q (q (w 0x378c6a684810bd5 0x3ac2240c24f0c16 0x3b9c17a4afb81d6 0xc72556caad0c2a) (w 0x1947a84afd8662 0x2d9e1298d169627 0x32f25b9c24f00f9 0x162a5c0c11f1442)) (q (w 0x228c3f34b85857a 0x23964ff88e4971b 0x100e21784031281 0x24da217c24f0c0d) (w 0x196455249ff8eae 0x2e8e2918c44971f 0x2d525ddcf5d11ed 0x17fc2f54bbf8db2))) (q (q (w 0x331410a85f90cb6 0x1adc38082b49783 0x1c060898516856b 0x289428c4c218a4a) (w 0x10ec2f18f4a9867 0x109a21dc3ef186a 0x3d2c1fa864b0bc2 0x2be41b244279592)) (q (w 0x2bb40c98ca286cb 0x17861c98e051882 0x192e1ea83d70915 0x117e245845f0911) (w 0x38ea3b3c76716f5 0x1222576c0831e2a 0x12d47af4c4d813e 0x325e3968e1e98ab)))) (q (q (q (w 0x1c8c1dd8b331005 0x328636e86d912ee 0x328e258840107b9 0xea2656c2031a35) (w 0x5e43bb43a98b1e 0xe6c685458f82ee 0x33a605481aa9977 0x9ba4b6c96d0355)) (q (w 0x5c47a0426f8ba6 0x118e235846299d7 0x3a22232ca4108c9 0x664774446b9466) (w 0x16365c4858c9a23 0x2e2a006c2090019 0x17245fe420983c2 0x226619b88989713))) (q (q (w 0x2bb221dc3f10875 0xf4406d4aed8332 0x2e2e0b88fb681b7 0x1d82240c4811349) (w 0x17547eb47618016 0x2d5e1db8b5697fb 0x2e2a2d8c00f0b61 0x258c0d04b8b8142)) (q (w 0x1f24b1c083054a 0x49c69f4d158122 0x2b7e56f85149a2f 0x371268cc5230f65) (w 0x210a68dc39b072e 0x28544dc4ae395c6 0x34fe32b8b1c9a47 0x1f5e4ad87d7090d)))))) (q (q (q (q (q (w 0x3bd26a9c1491061 0x21426afc3931482 0x380469d4b8f971e 0x35c67b7885c9a77) (w 0x1b9e1518c8b0dcd 0x149470c85631019 0xeb26c1c5b90b6e 0x2e6c42943ad8366)) (q (w 0x35345698aca9737 0x26e450a8f8a95a7 0x3b643224d8f8666 0x33d430b8fdb0c92) (w 0x24540a988cc99eb 0x2c0584d9b909a 0x167c4564d9d800a 0x230419988ee8b3f))) (q (q (w 0x375e67a8f6a9b4b 0x24826eec33318d9 0xe1c46e4de38ac6 0x24526fbca691046) (w 0xb0c5c24de39bc6 0x387e7d9829c970b 0x156a71dc2a50fcd 0x27da678c55919e2)) (q (w 0x112c3a249f786ee 0x1e0639b87808e8b 0x2e1a720c2671855 0x394601480d500b6) (w 0x9be302826f0c15 0x36124c7c98f0b6d 0xee4d2816d0076 0xd741bb82e712ad)))) (q (q (q (w 0x18043234d8586b6 0x9aa72dca3b1ca7 0x181a733c603051a 0x1904733829d0bca) (w 0xf742338b391cb6 0x372c4ab4467815a 0x23bc24b88e28c83 0x16412b82089b97)) (q (w 0x1a6a72dc35906ae 0x187e62483f50c3e 0x1e622bfc4590afd 0x13542cb4e6985ce) (w 0x39c67b1807c9cdf 0xd9a741c33309d1 0x3f2a57dc36b15f6 0x384c411406580ca))) (q (q (w 0x47c3af4e878282 0x282a744c8231042 0x3a462ce88351052 0x38067008e8711a1) (w 0x238a3eac7d5033d 0x141a743c82b06ea 0xb4476545078a52 0x37c45ec8afe9d27)) (q (w 0x1b7435686db0e32 0x3a560e487e697b3 0x37ca756cec51171 0x3b046274eb18586) (w 0x2b2c03e4ebb800a 0x224c65e88209d8b 0x3b2e29487f69127 0x3e41ff87370d81))))) (q (q (q (q (w 0x4d427782fd008a 0x1b7406e86cb0266 0x37629481a31846 0x1b7400f86cb0269) (w 0x43418e81a301ba 0x208206ec3370a52 0x208217ecabd05ce 0x11c42dc44ef866e)) (q (w 0x1dac36e8a1f0a2e 0x29842ca4ed78db2 0x1fd22cac4d51146 0xf5c30544ef89de) (w 0x1452530c24f07b6 0x32e65128a111972 0x214c4748b6911a5 0x2eb467a4ed99062))) (q (q (w 0x22ec6258852975b 0x3ba61d48bf899eb 0x10a6649842907e9 0x324e03c8cd5118d) (w 0x1c4c4df8969064a 0x18d433e4cd58dc6 0x1dd43dc8ef58b72 0x200c4578e2719aa)) (q (w 0x23ca77dc62700fa 0x19f477d848d18ee 0x1dd43dc85b904ee 0x434713852f19aa) (w 0x56263bc803115e 0xc946f8802300a6 0x1c4c4df819f019e 0x19ec3dc86e30d9e)))) (q (q (q (w 0x27344798659188a 0x21ac46f85b9091a 0x324a067c10d0a5e 0x1c4c4df83251be2) (w 0x21820acc10d0dc6 0x10fc6b687dd085a 0x33c4778dcb1362 0x19f4246855d0bda)) (q (w 0x1dd43dc85b90b6a 0x9ec63b88e702b2 0x200c71388af0a5e 0x273431a88ee819f) (w 0x19f432c85ed11e6 0x123429787b91552 0x218620b8aa082b3 0x4cc19280230112))) (q (q (w 0x1c4c4df819f026a 0x114c0ac86e30d9e 0x237c47585b90b6a 0x566086852f10d6) (w 0x1c4c4df82890649 0x1f40ac87750dc6 0x22bc401810d019e 0xa3c03e40cf9c4e)) (q (w 0x18c51982d682b3 0x31de03c8b8091d7 0x30ee30a8c3b1ed5 0x93c3c283951d91) (w 0x23b45388bed179e 0x12611d804894e3 0x338211dc443133d 0x3f644e64c938cb2)))))))) (q (q (q (q (q (q (w 0x372e0e4882499ab 0x2052764c1530a95 0x3bee42d892d16aa 0x195432884d5181d) (w 0x252c6e08926981f 0x17362e685c71266 0x2162493c72d1fd9 0x250a6e0c7ef0106)) (q (w 0x236277ec85b132e 0xc455d4f418c4e 0x2f966bc8be49577 0x3f9a453c443114d) (w 0x20927a8c0e901ca 0x93c7f94f599aa2 0x189c312807d1056 0x2cb60ff8b2c9ebf))) (q (q (w 0x2ec263bc3f718ed 0x195c68c4f638a46 0x3dc60dc88189edf 0x1c94393836f1801) (w 0x30061278f8b0e12 0x1c8c28887cb1579 0x1aac4104f7f91f6 0x182479288229f43)) (q (w 0x1a0e306868314a6 0x20cc411837d1f41 0x3fcc3bd4a539036 0x2aaa3c5c78b049e) (w 0x390c2e2852d0bde 0x1a1a2f7c6590efe 0x1ec43598a370d06 0x27ac17e46838f72)))) (q (q (q (w 0x20b24f5c6590c5e 0x27ac33b4aab8a46 0x17bc5558a530d06 0x10b409d878b1046) (w 0x273c4cd84cf0ab2 0x189c312881f1056 0x157432c88271066 0x32422f7c67f1a66)) (q (w 0x266c267864f0b86 0x18943d7882b0f96 0x196433f862d0cf6 0x157453d85ef1556) (w 0x20c22f7c8310cfe 0x20c42f78ba51556 0x2f6c0c08e788bdf 0x32442e1864f099e))) (q (q (w 0x10d400044d389a6 0xbf402d80d50052 0x151445189ab0a8e 0x134c4178aa509aa) (w 0x28944fe87cb105a 0x18bc41586850f7e 0x20a441a86770c4a 0x19fc31688271036)) (q (w 0x39442a340018cb2 0x13542a288a31356 0x20b4269882f154a 0x20ac40d8829106a) (w 0x28dc31286850c1e 0x1ec451289fd0f96 0x19fc31680010f5e 0x3a22000c6590bde))))) (q (q (q (q (w 0x139407780ed179e 0x208a014c82d0a7e 0x1e9c3c5872d18de 0xa441784d309be) (w 0x74440c88250566 0x19fc31684ff0372 0x1f3c41a88290302 0x12f44104029896e)) (q (w 0x313a02dc8231eda 0x28043ea8c010276 0x189c40f824f1052 0x20b402d8821023e) (w 0x14a43fa89d10cb2 0x20bc00085ef105a 0xa45ed8f7100b7 0x207c41488350302))) (q (q (w 0x1fd4312882b0c4e 0x17bc32c882d0a52 0x100459240298002 0x6e440c805b168e) (w 0x20a441a80290b82 0x14a43fa86251056 0x42f7851b105a 0x2c944ee88aa8003)) (q (w 0x133c26a882f1336 0x1894415882d0002 0x62f78829106a 0xa62778b350fe9) (w 0x2064412833312c1 0x1ebc01481b903a2 0x16e3d387cb0e26 0x20d464984d3105d)))) (q (q (q (w 0x20b432c867f1052 0x208441682e700b6 0x18b4312882b1046 0x10d62f28e1e85fb) (w 0xd9c5e387091bca 0x16c55244bd849e 0x208432c82dd00b7 0x16e32c805a89a7)) (q (w 0x6947e1807f1811 0x1e9c3d286e30ec6 0x9d613a860689df 0x16c17484ef0c9d) (w 0x4ec6758819023e 0x73c3e784d3179e 0x15ac73784d50fea 0x16e41086591036))) (q (q (w 0x20bc4e7842d0f15 0x12f413a85c300b6 0x20b417e824f1ebe 0x189c312881f1056) (w 0x20a42f780010aba 0x2782000c67f0c5a 0x9da02dc6330c72 0x4344b442fd93da)) (q (w 0x134e0dc8d7a897b 0x202277c3c51b75 0x41c0d540418082 0x151e2978cc88103) (w 0x17be32c8d190201 0x183e2b18547102a 0x23c231cc11f0201 0x1a0e0e581c91f3a)))))) (q (q (q (q (q (w 0x44c5af8f8f01e9 0x24b44618e270a52 0xed44a5890b1112 0x12d459540f5825e) (w 0x15f407a478b887e 0x3d641c89570af6 0xc9428b802b0421 0x1adc5088a250de6)) (q (w 0x44c5af86650e46 0x230c713852916c6 0x20544a58889125a 0x255c13d88f1070e) (w 0x9d46f28bc68f63 0x3fcc4bd481f849e 0x3e7a416c24f1053 0x2cdc53f85e70c4a))) (q (q (w 0x7b403080690f26 0x3c7c384836b1052 0x254c4868bfb1bde 0x230a034c81f049e) (w 0xb7414e820b1b1e 0x93c486836715f6 0x26a4461479391e2 0x1c8c36c819f1053)) (q (w 0x22ae4788833877a 0x2b743f8809f12f5 0xdbc455829f0566 0x4ec478885b0f26) (w 0x273e0b687768f27 0x163c7c3879302e2 0x274652a897a8f27 0x2e2c4e88ad90a81)))) (q (q (q (w 0x25345e78bed0616 0x2843bb4541921a 0x10fc05949d1814e 0x342a4f0ccdb0376) (w 0x27ae5898c271d26 0xf0c213853919b1 0x182430b8c731a16 0xb2c486894d184e)) (q (w 0x169405989eb1882 0x31040db81b10376 0x6fc005800513c2 0x39c07081ab02da) (w 0xf0e74082f502da 0x169429c850f1591 0x247c55684e51606 0xdac0b887770c52))) (q (q (w 0xf240df81b70376 0xc3417881b11912 0xf0c1c6830f0612 0xf0e454890d129a) (w 0x1c4449c82fd12ad 0xd341918fe71be6 0x2cc4968d810226 0x1400580e70356)) (q (w 0xf1c1848d431d02 0x250c16e88c30652 0x20540dd8363037e 0xbf61e1835f036e) (w 0x44c62283370e15 0x2ab449689571aee 0x6fc4a182dd1186 0x20e40db88150376))))) (q (q (q (q (w 0xf2416582f10362 0x24bc1e1835f05fa 0xcdc18e42fd9152 0xd3646181d1102a) (w 0x4bc18e824d03ad 0xd7e579892c849b 0x26a40d186d90ed6 0x230c1948d5b1b0e)) (q (w 0x3ac07782f10596 0x26a45ae43c39286 0x20540e183c3084f 0x254c165834d049a) (w 0xbc416e88c31f4e 0xbf442d87f10106 0x3f9c49c424d9152 0x244370891f1fca))) (q (q (w 0x434191831d0e22 0x20540e38839066e 0x3ac077824d039a 0x216c16e88c31152) (w 0x364c48f424d85fa 0x20e47f289988597 0x1b8448f87f1038e 0x1c4403c80910106)) (q (w 0x24344a68323063a 0x216c19b88c3021a 0x230c45482dd05fa 0xf0e5d1892c869b) (w 0x1dac4a98d6112ae 0x13960d186d90c4e 0x20c41c88c31352 0x7340e1885b0fe2)))) (q (q (q (w 0x1c2e20387768c2f 0x20540e886171285 0x311c17e88a9069a 0x20521a6c24d14ce) (w 0xb541e44617839a 0x20524f0c62712a6 0x139441c81c3066e 0x20c496811f1896)) (q (w 0x230c45489e10fe2 0x311c17e885b05ba 0x93417a830914ce 0x672126c34d0276) (w 0x20540e987f10106 0x22a4126894303a2 0xbf442d82dd1186 0x2e420cec34d0276))) (q (q (w 0x9360868c85066e 0x7442ae835f1285 0xbd636c876b1b7e 0x24b40e88ba31285) (w 0x3e9c4a982f512ae 0x70c41c86d90ed6 0x664357892c85eb 0x73417a87f10106)) (q (w 0x2d9217acedd1152 0x15e449c89570726 0x74c4a142fd8aca 0x18544ab83370a8e) (w 0xab416a8fe90bda 0xc2649c88151186 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,702630269064978460),(3,1026919682631073927),(6,8412526041763293757582),(8,1026919682631073939),(10,657604719695413264),(20,113644783112542010357768220),(29,492756659374724916684545671246),(32,82209907568657337927475207),(36,128102769434758),(38,1523798),(42,1000367381624103139723830427682),(45,4612194978517769224241),(46,2332719768173730046861926101008415),(47,126033247002113479417102347),(49,139104395854000),(50,995415378242396303),(52,9298239983175605805170),(53,1139543212044009646),(54,85837127731351193309552651),(58,941338093692231818),(62,1425454),(64,87421510336535),(67,927828394320977935),(73,1582191371073917348503010435743750),(74,132505043869835),(75,842269348726972551),(81,114363102126219),(98,10604445719),(103,7084234334676256817183),(108,282270278373146871828672757766),(109,2028471242300489109506482273075206),(110,1764762775624286425841054316109838),(122,623968932113073148395176271889),(123,123709823778905),(128,86),(129,65289853400927223210492040),(133,11745353782),(145,118477903405421912725274630),(148,10604445847),(149,1139543210433405103),(150,1062973771504795852),(170,1777718),(171,1585320401323024457),(172,97318255845422),(191,981886983952629915),(192,8412728724089973891266),(193,58034269197212373313904654),(194,981886983952621703),(198,936862535235395729),(206,869297544433614962),(212,117277610869221904951296017),(238,80273610948643),(242,13872419971122982297655),(243,873790146729820294),(244,873792345753075846),(245,873796743799586950),(246,124804368777350),(250,14905419600110310195234),(251,873791246241448070),(252,873793445264703622),(253,873797843311214726),(260,30225064158939170161885194),(264,1324083581899038726),(265,1324087979945549830),(268,139104395665589),(280,128104850071694),(285,113812742463627),(288,117570471175457090184601610),(289,1085495068646301872),(290,1342097980676988938),(294,247725469376659481),(298,1085481323139948679),(309,68312020439059403707302030),(311,124258371403944),(313,4178656755611262944001057986052230),(314,1135039062660849834),(315,1585335794821455960),(319,10588723865274370351130),(331,1072108970797933207916078424086),(339,67707557569739948162424879),(340,1080969473349263407),(342,1085495067438227601),(344,4280081524847911821337),(346,2271877482961575959456478019256354),(349,8892199941622327533721),(357,68916852265721147377467470),(361,8892168412026620747834),(373,4612203985717024194620),(374,282280554095039643588122443794),(375,11289920815357093109778),(377,12483723443),(378,869297544097898610),(381,4612208489316382900253),(382,477901379013980795285004853277),(388,72845824344548781080060018),(395,117269494288329120636485649),(396,4612208489316584456252),(398,2066283061724846432270),(399,11843327642267988451354),(410,3689794699695275442210),(412,1441187618846318617),(417,10330573020586223779857),(418,2028399433919380983149711151349784),(421,12886417581),(434,56523849896099208473297038),(449,139104395952340),(455,8264704358201246007325),(464,869295894897729693),(465,16980123821),(468,139104395944141),(470,9298172428631573741727),(471,837753099548024890),(480,9335065931622668263578),(481,1585335795962355741),(494,936862535235526815),(496,14794739153262386675778),(499,1135030266098114719),(505,1139531116543705242),(510,66499000698567076326113426),(511,1468216364308684806),(513,1080987069696835665),(514,1044959371854135431),(516,113263121064070),(527,128452205653182433972502536),(528,68916852324294334302339214),(529,4219253764885110406635521900691482),(531,4206109880624835977230),(532,8412701705240854495426),(534,120960977551507),(535,129757540212911),(538,68614178088973467164950674),(539,23576857725379736531984394),(541,132505044361410),(547,981897982156300426),(548,8412710713539151020189),(552,72543814313632103021019278),(554,63140865388219903148654454255768895554),(555,1396146124410445865),(559,113813212414094),(561,15906595021),(562,9335115465721481019580),(563,1085481322938753183),(564,11584825526706189361181),(565,9335137994165515092113),(567,3579082731498452017178),(571,123708011069470),(574,2398346976348290105366),(575,68915745429563624255717533),(576,8560307183576335900838),(589,932341339932188702),(596,878304192523108507),(597,3247018808625449869326),(598,34759975017706603835285526),(605,460548454589179168865973952534),(606,10551947470167238500377),(608,132504641470609),(611,8855450582408893153424),(612,1080987069898670224),(613,1008923428546789520),(617,1013412181410783290),(621,68916852324293234790981789),(622,12470512453668838203410),(624,9335115467920034455733),(625,14228807826),(628,8892393607397057765432),(631,8412584596256037658792),(634,123314123386405015691821122),(638,33853944717761840547381292),(641,7859263338288086687922),(642,10588949062300048023577),(643,15201202598601915113497),(644,103371201069098900751310918),(655,14942313108601580388418),(665,4612203980767409692728),(666,3579078226249758760989),(667,1017933376378978442),(668,15034163352),(669,7626493054560994031859556330045506),(670,98967590600758),(672,6899870500923672248433),(675,4612154446121055748121),(679,810742502202261534),(681,2332704912893443004169322554933273),(691,139104060408020),(697,123314123386407213708361757),(699,16617317571321613030285861654378921990),(703,2211030263823540322784191168659484),(704,13873572903074627518536),(706,139102919286941),(709,1026919683100868776),(710,15168397517),(711,986391133134307442),(714,284754017687192385712879280150),(715,522465391034163225),(716,139104395993293),(717,114860939934229745460019260),(719,105565598990393),(722,1135030266232520860),(723,139102919434394),(724,1135028616763613340),(728,1026944974552948875),(733,1585320401323032601),(735,932341891634348177),(738,2900067),(742,24832065637),(748,4206254013406440054810),(749,1085488468623065142),(752,76472048338016765945921694),(759,563013181850222648),(762,1621357445551554600),(765,131957033337000),(775,5608373205542239952952),(777,1639371844329504812),(779,106112603799576),(782,8265123232005697019962),(783,626470506071704371203474423965),(785,1135039063399170220),(789,224307888898094),(795,13557440685),(796,3691241495),(797,4612203982417817985053),(800,1135026963334709341),(805,13893132430),(813,96768768688297),(815,596754806382429116039723049104),(816,1855545175393894417),(819,13724936101522781667380),(821,16913440980),(822,16913440948),(823,16443408564),(824,1139543211641249949),(825,931024605536773599839077720086),(833,1013396235472478257),(839,52174511276858908223245567086349860904),(840,5829684586034089213978),(847,14351864145614343323654),(848,10201784459),(849,14499438098204019736582),(850,14315123789751604543522),(851,14942159955973048975366),(852,15089733908562725388294),(853,15089887043596923011106),(854,3449143),(855,1288116362497679374),(856,235851754471504),(857,3547451),(858,1860050425496748082),(859,14499591230488700059682),(860,3350797),(861,837768498281513018),(862,3481873),(863,3547409),(866,3350805),(867,132505044066449),(869,3449113),(870,3514649),(871,3547417),(872,8855419042361449373723),(873,3416349),(874,3514653),(875,3547421),(876,3383583),(880,3514655),(881,3547423),(882,14647165183078376472610),(883,545876061361665667304111665923973613715490),(884,14499591248083033849922),(885,217710819131438),(886,215511795875886),(887,33853944758281041174921250),(888,3186983),(891,3350823),(894,3350827),(895,3383599),(896,12617969311017995788313),(898,3186995),(899,3579082729298489475127),(900,103366643761299),(901,932354534071681138),(903,139104060121269),(905,3547447),(906,1562817797892571196),(907,3383611),(908,3416379),(911,1292663393572585532),(912,80273610948675),(918,3547457),(919,3187043),(920,132506990485649),(921,222108865642542),(922,13873572903074627518541),(923,3187015),(924,14942313105852063088706),(925,15052993570294320398402),(926,1139543210836074669),(929,3252579),(930,30226244908204568376573962),(931,1558366973212639258),(932,3383631),(933,3318097),(934,3187027),(937,1860102650487038022),(939,34760196396652087829258262),(940,3514711),(942,2842945),(943,3394610782212584628246),(944,102815008768139),(945,3514715),(947,4611951758295274070038),(948,711649014735487006),(952,1585320401322819609),(953,626470506366924330677927387281),(955,80273610948722),(956,1080944184179867760),(957,702641815480746012),(960,2957639),(962,132502896591017),(965,8892344073854578450591),(966,1819515829424324652),(968,9334921798841869369497),(969,562082813174774645727895109745),(970,3579082731498519478298),(971,1414224301640867890),(972,4612203982416274407453),(973,102816082509963),(974,1441187618846343197),(975,5132053817006858182955208059093136),(976,3416435),(977,12654984380961251581974),(982,16106774582),(984,623979814696218196366363787293),(985,522470889263661112),(986,175926222913561),(989,238048629981232),(990,3394610782210705539086),(992,34760196392146838866862102),(993,113811266068615),(997,3383667),(1000,12617969311018801094687),(1002,3394610782210705539094),(1003,71637267482341324170477710),(1008,1418650926796947470),(1010,34760196392146288641253398),(1014,810742502202146832),(1021,810742502202212376),(1022,6973711486325084610614),(1029,2398342468351354445850),(1038,10551947485560401289245),(1039,1135039062660833455),(1044,7650664471),(1046,842269346646343793),(1049,4206150415770127163418),(1055,12654984398555518156826),(1056,131953073569822),(1067,68010157959581162123018270),(1071,932354536018100383),(1072,136128400686889749762659555718424179056646),(1074,80273610948662),(1076,837749804301860922),(1078,864771402066083904),(1079,1017924578943811722),(1080,1292583126337929242),(1081,1012721393541574235948121702410),(1083,927821796849270862),(1084,284752808613717738307371589654),(1085,98967590600790),(1087,981864992377716826),(1089,1008886590141939808),(1091,123617277192009961460531234),(1093,1139540460647653546),(1095,1135006073687965820),(1096,284752808613717738307371589657),(1097,10552240221737351110670),(1098,114857251004273410274328636),(1100,4243142988607644950553),(1101,13824868399),(1102,12765583798203610259485),(1105,12618090910408166268950),(1106,37782510941183410327478320),(1107,129756265046155),(1109,7084063167650558369818),(1127,123157785288762),(1138,103371201222221288081719318),(1141,76473450358123110591725712),(1149,37783174906860530037088278),(1154,4612172457219889520669),(1156,11806780981873840971830),(1160,1134987379708313724),(1169,12617969311018599497743),(1171,15975754168968881307665),(1175,16107061295),(1192,1135006073687965813),(1196,16107552882),(1197,113813011112078),(1198,2629919),(1199,13825359919),(1200,11437373169657520209951),(1201,2398346971400487780369),(1202,1080947480969617497),(1203,1080987066072694873),(1204,1288079525166702614),(1205,6420237140058287759494),(1206,6936818032266620067982),(1207,113813211979918),(1208,113813212225681),(1209,936862535234830390),(1210,157784281120816),(1211,3449209),(1212,3088705),(1213,13825359985),(1214,1000285777286429109445917474850),(1215,175926223011895),(1216,188568324718606),(1217,916177787583101432530488442964),(1218,522470888995160120),(1219,2892063),(1220,3088695),(1221,986402128519151755),(1222,157786428866640),(1223,29319845686885279542362138),(1224,8855148803293056737310),(1225,594245071879327059109264850984),(1226,522465939649134640),(1227,3579064711049407315990),(1228,68916409543863378348228698),(1229,120960977617103),(1230,1933507),(1231,932356186829086859),(1232,909836537881247886),(1233,8412670175645416308881),(1234,102816082608270),(1235,8855419025868775497821),(1236,62675854024727),(1237,12618090910408166268998),(1238,10551947485560669921311),(1239,8855301932278463569979),(1240,1585329197751664657),(1241,1288079525166702606),(1242,124258706907275),(1243,1013423728900579470),(1244,1396151622304153638),(1245,11806479192865622130736),(1246,132502896615563),(1247,1288059732078305294),(1248,12617964804669589348383),(1249,1445688469694595114),(1250,4611978784842518511658),(1251,62871780463815627174445190),(1252,86321931223104),(1253,8154325639884241059904),(1254,139104396050640),(1255,6899798441129537486962),(1256,788217355763310706),(1257,1013416029231218712),(1258,139104396001482),(1259,1878069771875745852),(1260,2398346971950243561486),(1261,3652752582862803386374),(1262,68917073748282960456048834),(1263,131954280882240),(1265,80273610948694),(1266,106112603799580),(1267,76168193357941247314985006),(1268,132505044336841),(1270,3514721),(1271,2892097),(1272,176478126571600),(1273,10588683330128273858582),(1274,157786428899408),(1275,4612172457769041354800),(1276,4612203982416677044253),(1277,470969905316932940674978654380245997666310),(1278,3383643),(1279,4868318081494279149040043335278614),(1280,85766269509660),(1281,2580767),(1282,37783211917454912755327005),(1283,8265136760946588352608),(1284,29319845686888028321480733),(1285,9335079445721964413122),(1286,3579082729848245289008),(1287,14765744323),(1288,3383607),(1289,86446313656174570914635807),(1290,2629943),(1291,1445686270402805782),(1292,76473450448209948895207618),(1293,2066283055127776673814),(1294,16980418780),(1295,3449175),(1296,1292580927314640918),(1297,3247018808625449877526),(1298,3383639),(1299,3088727),(1300,10588822942266880737311),(1301,1292563332980850710),(1302,106113409105936),(1303,9335079443522806939842),(1304,15033114678),(1305,139104395853993),(1306,29319845722928921377816598),(1307,3416445),(1308,123158187999289),(1309,932341891634380959),(1310,14315123807345938333762),(1311,131955221053470),(1312,16980418748),(1313,1621353595046060072),(1314,131955221332032),(1315,1139516821147631770),(1316,986391133402873998),(1317,842260551895662682),(1318,102816149790886),(1319,788217356300238987),(1320,842269348257251467),(1322,932341340804694166),(1323,1085473625686343855),(1324,138552290541615),(1325,65288783413194361027068039),(1326,68010231755542662560481310),(1327,3416411),(1328,13087760559),(1329,93469629595694),(1330,12765664863547799822362),(1332,1134992872366907451),(1333,837755300248821821),(1334,27808651491857247890653213),(1335,113262583087151),(1336,72845381555133719440998464),(1337,2398328957551734079502),(1338,8265123215508995563547),(1339,96768768483463),(1340,4612203980767409700920),(1341,1135030266030686301),(1342,13557538989),(1344,1080987070167130256),(1345,114363101986951),(1346,851283145185796150),(1347,1441187618644942865),(1348,1441187618577834001),(1349,3039553),(1350,7084382987553988771984),(1351,4612208495362153349176),(1352,37783211917445566571151389),(1353,3579064711051689263152),(1354,3039543),(1355,120410416423054),(1356,113808983597127),(1357,102816753819802),(1358,4612208495364770594872),(1359,52178486817342868605389232924977979442),(1360,16617236399593237087901235419493253126),(1361,2028404384168011861222355525255174),(1362,13651113095329869389874),(1363,1693416687716180024),(1364,1693417238075727897),(1367,2398324453952106733582),(1368,1008893734148317239),(1369,86445833842701059268206606),(1370,1134993975368638494),(1371,1396146123604959254),(1372,986402128519168139),(1373,114363102060679),(1374,1666400589322010674),(1375,1425487),(1376,76170591763467142023053466),(1377,594269253827259660749346308238),(1378,846779546028187787),(1379,990912328639144095),(1380,8892357580805304344770),(1381,102816082632846),(1382,15167873163),(1383,120410416398478),(1384,72846488503903778604712080),(1385,8338910219297732550825),(1386,5276061572045281157142),(1387,139104396001450),(1389,1139513521471742109),(1390,102816149790862),(1391,626464154045500038928367288342),(1392,139104597450972),(1393,105563719933982),(1394,107215269077047),(1395,13651108582383788974135),(1396,76472970792326687528386754),(1397,76473413541211001184485520),(1398,5608458765685466849295),(1399,12987070842172886155325),(1400,990912328639144083),(1401,193520556802135),(1402,139104060407989),(1403,7637740269918831591538),(1404,103915594293390),(1405,65893393987035604224016527),(1406,2398324455051618361358),(1407,11585073225236054728730),(1408,16443400338),(1409,114363102126215),(1410,113254932684857),(1411,132506990543049),(1412,986391134678106271),(1413,2398346977998698528794),(1414,134706013634740),(1415,14698438810),(1416,1819479540909793286),(1417,119860794843279),(1418,138552290484302),(1419,1085491220020134095),(1420,1711436585595797564),(1421,124255954870343),(1422,1139544860908855483),(1423,1080959577744744497),(1424,1085463728873529489),(1425,932336942758183047),(1426,8412728729038447247554),(1427,15101288653),(1428,7084252354570109820987),(1430,1080969475833340048),(1431,7084401006900703273116),(1432,1085497267669557424),(1433,1693417237404647449),(1434,13872514556610761654297),(1435,96218408665227),(1436,932356186829086879),(1437,1085491219147604166),(1438,2028404386284037923462673126735878),(1439,72846193360509896266252482),(1440,139104059367485),(1441,9298023808193931870364),(1442,76169411027718040785748122),(1443,120410483581126),(1444,1139544861244612796),(1445,648548036309671951),(1446,783705503623798799),(1447,1670883296013762582),(1448,9298023808193931911324),(1449,29319808829440772280672285),(1450,1288077324264357913),(1451,284361177655804617240852458975203837999482091549876258),(1452,1292566082363932698),(1453,26296350451642499535708185),(1454,2066283061724846407694),(1455,1441220604597829661),(1456,16443408563),(1457,522465939649167416),(1458,986391685037965471),(1459,103366643671179),(1460,2398342468350616248334),(1461,2398324453952576495638),(1462,3579064714900986707990),(1463,8412728726838417309849),(1464,132505110650929),(1465,12550758446),(1466,139104060145849),(1467,3579064711049407315982),(1468,3579064710499651502097),(1469,1288061931101593622),(1470,12765709902292852490266),(1471,114363102093451),(1472,3210102802481504575502),(1473,3579082731499056414746),(1474,8892357563211104788655),(1475,23576857725373137717116934),(1476,33853797089752859659304994),(1478,846816878641549360890871201808),(1479,916141521358084541188770512926),(1481,2066283061724846440470),(1482,3247018815222519611406),(1483,3247018808627060531226),(1484,193520556695625),(1485,12987516721075648184345),(1486,34759975017706601956188174),(1487,226514227175512),(1488,188022327369750),(1489,1585335794821423133),(1490,4612203994513452793944),(1491,4612122915974116999197),(1492,113813010128967),(1493,120410483581063),(1494,8892357588501684396212),(1495,1927609364353843229),(1496,508960090112925752),(1497,1085491219952951431),(1498,132504104607790),(1499,11677589558),(1500,1585329197751697425),(1501,13960241230),(1502,1288077325875011610),(1503,1860034476940410905),(1504,8892222462368907911337),(1505,66196141802114400809312278),(1506,9298240001319695409356),(1508,4612122915974116933661),(1509,7158129427602614665262),(1510,8892393607395178717240),(1511,102816284008602),(1512,8154447280511064170674),(1513,1441187618846277661),(1514,594278926414552331282430550159),(1515,207262304403512),(1516,710635919714376543991970873366),(1517,1013430326977511631),(1518,869297544366366874),(1519,132506990280809),(1520,96768433111086),(1521,193528073035864),(1522,8264825955941276418073),(1523,1288072926217846801),(1524,1441187618577842201),(1525,96218408804491),(1526,103366643802266),(1527,10551947485558790660121),(1528,175926222856209),(1529,1139540462862344379),(1530,1932106369059192849),(1531,1288114711418036255),(1532,9335137994166119268546),(1533,873804443132747949),(1534,76473598080712632732090562),(1535,34760011924705548257411097),(1537,873796744135131270),(1538,2398342472748662759446),(1539,11677868086),(1541,15168258157),(1542,4381495706021261461097490666356870),(1543,111834936455214295537082418),(1544,34758794281953104282992662),(1545,4612172460518827057181),(1546,12765709898993713274909),(1547,1441220604597764125),(1548,12618009843415447429145),(1549,13318999627365622546498),(1550,7158129430352400441490),(1551,102816283877515),(1552,12618009843414642122777),(1553,391858249638551566),(1554,139104395952309),(1555,106115422855322),(1556,120960977592474),(1557,33853944681719847509622818),(1558,53332287078425),(1559,26296534905579585715617823),(1560,1288072926217814033),(1561,1860034480363323414),(1562,132506319446221),(1563,8412701700842472407194),(1564,5111707018198229858482824394784815),(1565,9335137993066876190926),(1566,235851754438736),(1567,29319698112935438443733009),(1568,1139516821147566234),(1569,37783175050993312446734415),(1570,1585335794821431325),(1571,12685041810),(1572,9335079443521531822237),(1573,3209985700644520189978),(1574,936862535235526801),(1575,102815746965650),(1576,3579082725447916797974),(1577,8412701696994047139994),(1578,132506520920271),(1579,132506990485703),(1580,837756402579759239),(1581,1666526483470770226),(1582,932341341543014539),(1583,1085495067505336465),(1584,7158124910807975280774),(1585,9298086840439994327101),(1586,846853145309220565352855535686),(1587,120960977633482),(1588,9335137994166656278722),(1589,436899745752383513),(1590,1441220604597854264),(1591,1441220604597854256),(1592,16980074669),(1593,103366643843242),(1594,139102986281117),(1595,7342448203917374709791),(1596,123615100291544634567647238),(1597,16106569775),(1598,175930249584693),(1599,909836537881018507),(1600,842268248410013742),(1601,4612208486566060326968),(1603,113812541137055),(1604,986391685037899935),(1605,14020966716625669070901),(1606,139104395690157),(1607,1085473625619234989),(1608,1135039062661095631),(1609,111830250518335616813850679),(1610,117269494144196338226946082),(1611,1950094376806244369),(1612,139104395796656),(1613,2271877479334687806636249575604240),(1614,15827824379233628250134),(1615,34760196396652087829258314),(1616,86747511791684868626677816),(1617,1085481323140079775),(1618,103375185250551454533009480),(1619,1008927827197239452),(1620,76169411027715291604025498),(1621,1585320401054588943),(1622,139100771688618),(1623,139104395985113),(1624,114363102478537),(1625,124259512475818),(1626,1022601344229814078840305811543),(1627,8043645193034236928064),(1628,1022573837773095336522956595222),(1629,9334903784443024310386),(1630,1288077325875011598),(1631,4611978784841981575194),(1632,15034163405),(1633,113812742193227),(1634,132506990420137),(1635,1540340479873966102),(1637,2332717292596215017449751684071458),(1638,14020088508101262188604),(1639,76473561110659443088392348),(1640,193520556761168),(1641,113813010899079),(1642,9335137996365880688828),(1643,626466576730713201534865498259),(1645,986403780672577695),(1646,851283146058317978),(1647,102816485294234),(1648,111829918476942290041921591),(1649,436896997912944662),(1650,1666400589322141778),(1651,11437499272096421175334),(1652,932332544376094855),(1653,842260551895662620),(1654,1080926589241925649),(1655,986404327542382734),(1656,120410080493714),(1657,16616688715103144019930474951534026758),(1658,67705675501939922743738394),(1659,7600896314770914394139),(1660,8855274911783164182555),(1661,131956429406304),(1662,16107814966),(1663,106394770212927811797917783),(1664,131954280759343),(1665,3209985700644520189966),(1666,7600923336362504347663),(1667,11031450212346624032774),(1668,797233348962942992),(1669,98967590600818),(1670,8412584591307564245127),(1671,1013430326574571665),(1672,86446239810705904330072086),(1673,34760196396652087829258266),(1674,95662813470735),(1675,788217356300263559),(1676,522470889263652920),(1677,1139535512979595432),(1678,139104060145844),(1679,864790096045736000),(1680,842260551761551502),(1681,1445691218205229094),(1682,7084391984856363483200),(1683,986399381686542483),(1684,102816753819818),(1685,101716571013289),(1686,139103388950701),(1687,842269349196808334),(1688,1425521),(1690,8264857502583775559738),(1691,981868288160776281),(1692,72846340947976033335263408),(1693,8043618171432042995739),(1694,139104396050608),(1695,1139531664957333621),(1696,309519770017683154222285266961),(1698,1135026963334570077),(1699,138548129734672),(1700,8117553791810533376114),(1701,564558995484809328130700501135),(1702,8338910219297732550794),(1703,124258371461295),(1704,104576695600647841765384221),(1705,8264843959346414444571),(1706,8892141388779454971934),(1707,132506319184045),(1708,120960977182859),(1709,1139516821147680944),(1710,113260301246494),(1711,9334921798841533825192),(1712,139104597450940),(1713,131956428505167),(1714,86446239720610822038478870),(1715,131951998918686),(1716,4612208486566060294173),(1717,131955221282874),(1718,120410483581070),(1719,1139534415481356435),(1720,9297870661063897899023),(1721,83568857112630),(1722,131957033410728),(1723,123155503587415),(1724,15033630809),(1725,102264782659642),(1726,8080547694432385982598),(1727,12987435652987310841948),(1728,1008889887065841751),(1729,106394770266968805148909648),(1730,94909974291527954891882522),(1732,134702725243055),(1733,8458230325794783856397525666996250),(1734,626470506071740400000493387957),(1736,34760196392146838867107869),(1737,8412701699742423531662),(1738,9298086833846011830353),(1739,7600761199081552486428),(1740,16175112368),(1741,8043708259925788049435),(1742,927828394523099279),(1743,4612203985716755521565),(1744,936862533691826311),(1745,14020088509200706527261),(1746,131954281152569),(1747,103366643884202),(1748,8412584591307564245134),(1749,103371422700243763445039126),(1750,12618581872587074895894),(1751,87418825605184),(1752,8043492070650799120522),(1753,96768768712870),(1754,8892272009660182266008),(1755,8597119600882410184863),(1756,7600770212331275804806),(1757,68915893012529460567990440),(1758,9335115474518849102011),(1759,1139543211641413819),(1760,8855148803294063091727),(1761,37783175023969511833575449),(1762,124806650757288),(1763,1026919682631073959),(1764,138554572185712),(1765,1013415479005937692),(1766,8389566518),(1767,65893947393870761792094364),(1768,10201276470),(1769,873801694353686703),(1770,5111761502976308495699086725669006),(1771,76473450448213797789876404),(1772,1085463728873414798),(1773,12618090910408098652182),(1774,1441220604597854263),(1775,188022595977283),(1776,842270998598623371),(1777,9298140911124588765262),(1779,15237528568874854981654),(1780,8892393616749014556841),(1781,106114617524393),(1782,66195846802871445708161179),(1783,106115422871721),(1784,11437499272096421175318),(1785,139104395591849),(1786,8375664084311025746090),(1787,1135009371148263485),(1788,16617053857906804222971016431100248073),(1789,846779546028318867),(1790,1026919682631098536),(1791,927840490828922958),(1792,8043618172539943247899),(1793,3039519),(1794,1139516821147631786),(1795,1139544861982597307),(1796,37783175050993312446734358),(1797,284755528881373902947058376729),(1798,47758178076820217367035918),(1799,83566574952471),(1800,1008905284121591904),(1801,711654509138894875),(1802,10552375365460568563734),(1803,10200801303),(1804,1134990677303369817),(1805,10551947470166701629457),(1806,10201079865),(1807,62569069307998211073687698),(1808,11437373169657520111647),(1809,10551803352778528759833),(1810,3210026233041032364057),(1811,12886147129),(1812,94911671369464737698267180),(1813,710595718614070529746301829142),(1814,123159127523375),(1815,1621357445551693864),(1816,2398328957001978265617),(1817,8892357570357997478059),(1818,1441187618644942863),(1819,93469830922286),(1820,1288055334031802385),(1821,8043428983966091583535),(1822,15385107038258567241778),(1823,122408351372412926619615298),(1824,33853944681724795848818722),(1825,123315045737123898500644930),(1826,124259512213643),(1827,1324085231569133574),(1828,139102114128042),(1829,564566551271195428713596698780),(1830,9335061411529963667552),(1831,1324083581899038743),(1833,1085495067169652907),(1834,1765453939715137542),(1835,842270998598443155),(1836,1139541007517220880),(1837,6368924221690545833409223779008552),(1838,114363102011527),(1839,1751925546499235846),(1840,1139541008456212510),(1841,12618469225971206258775),(1842,124807120543886),(1843,63173864344768345200222350),(1844,4612203982416274448413),(1845,120960977592467),(1846,20771215915288153484462596383238602758),(1847,4280162589091381567513),(1848,68312352435422230622732334),(1849,102460152853917130836795426),(1850,1085487920612253835),(1851,1085497267669303441),(1853,8154023894309080105016),(1854,1544782504635129870),(1855,132505044361386),(1856,14161445043),(1857,8892393607397057765431),(1858,132505849667754),(1859,7600923335263932358715),(1861,932341340804661275),(1862,34155733486830477442940945),(1863,24846642980786600741089406530492738447876611489798),(1864,1139534415615557660),(1865,132505111371945),(1866,1013429773462618128),(1867,16107814959),(1868,2398346975798534291481),(1869,68917073743777711762563266),(1870,12765583798204147130397),(1871,79169199742992),(1872,20771215915288153484462606280588328994),(1873,16107815086),(1874,1441231049958326319),(1875,1441255794271592495),(1876,139104395534481),(1877,9298140877039728304144),(1878,981886976972283931),(1879,9298239962829606625341),(1880,139104395583657),(1881,8855419025868774957083),(1882,86742604520875811462660118),(1883,106394364519633739590410296),(1884,25233760344),(1885,8043622682736775626887),(1886,119852807479319),(1887,16616688727486171559200523809223426057),(1888,981871590655615111),(1889,20771215915288153484462613428554760226),(1890,102815679758382),(1891,170157800778040553344717702170278820536326),(1892,12765556771658043711519),(1893,711652309981650974),(1894,810742502201499705),(1895,810742502202245148),(1896,1080962878159519856),(1897,111829881506892948957519927),(1898,1139531116342124698),(1899,10588867995857488306198),(1900,554655172902092315284621099022),(1901,139104395731117),(1902,106113140670494),(1903,1008912429671514140),(1904,1288061931101593614),(1905,1139535513248047272),(1906,3579078221848289452046),(1907,1080963428250927248),(1908,9335137994166253592770),(1909,8855279415932480438384),(1910,15975808196220282945550),(1911,1080944184179867695),(1912,131956428505135),(1913,139104395731113),(1914,13873536872627334479928),(1915,837753100084912186),(1916,9298086840441269624910),(1917,1288116365048037402),(1918,67705675583005267402637334),(1919,8338914723447048618122),(1920,138554572242991),(1921,927820695726727249),(1922,1085481872761684135),(1923,9298167939325865631837),(1924,837732208960856091),(1925,10552519497145680912406),(1926,68312426362018359441178758),(1927,13873086582487276978232),(1928,8043483056850581823504),(1929,11585046203638290464813),(1930,684626314170916880),(1931,9298140883638609731611),(1932,8043618171438351753274),(1933,856730677555827116400691798094),(1934,86446239594516636052111407),(1935,869298644482064498),(1936,22951780374),(1937,138553498501209),(1939,11585118260681968443421),(1940,927821796849270897),(1941,1080977170065604742),(1942,932352336927637648),(1943,1414224295265525810),(1944,1008905284121591897),(1945,120410416398351),(1946,120410415538259),(1947,131956428636249),(1948,981871590654828571),(1949,9298239983722609852550),(1950,7637740263871517638790),(1951,554655172496268449266531500182),(1952,131953878057007),(1953,1080950232500273168),(1954,7651205209),(1955,3357676757270472679438),(1956,37783175050993862202368059),(1957,72846193301955953345216706),(1958,9298023790046486437952),(1959,4612203985717024186428),(1960,120410416013459),(1961,1085481321395208337),(1962,8412701699742826545306),(1963,1013423176526970904),(1964,7018189138991282721664266175774751),(1965,120410415939719),(1966,13960339651),(1968,13909362977973501091862),(1969,508960090045816888),(1970,136126905203957675241519840365291285585926),(1971,927825092095434830),(1972,4612203982966432923677),(1973,9335137993066674766028),(1975,1103435241194446904),(1977,3579082724898160984081),(1978,106113408614416),(1979,131956026753114),(1980,138554572243023),(1981,132504641462417),(1982,8855364983771751915550),(1983,53337808916823316704218375666687991858),(1984,175932061524016),(1985,58639802126322834567553158),(1986,1080992017096761486),(1988,869296444989046941),(1989,11806790008317904691256),(1990,2398324453952576544793),(1992,6530440166308080459798),(1993,510089330454440614311525269518),(1994,986395533261389980),(1995,37782289463144991978414094),(1996,123705729368092),(1997,1585320401255915597),(2001,7600774717028401160273),(2002,716156463526002802),(2003,11677876337),(2004,869296444452053106),(2005,981847394889228315),(2006,7650943033),(2007,846837433184856283151939854367),(2008,1589833896957722674),(2010,37783175023969513511264278),(2012,26297162157915291007500302),(2013,26296313544650701335158813),(2014,34759827313132582266462237),(2015,34759827313132582266462234),(2016,1400667868462891030),(2017,12765664862997775466522),(2018,132503030800430),(2019,1135030811692597272),(2021,995415378242396298),(2022,8855274888140710928435),(2023,27506272499037494252396573),(2024,864774697177841687),(2025,1414190210337841178),(2026,102815478431790),(2028,9335137994165582364860),(2030,113262583201849),(2031,1013423176392753176),(2033,1013423178808672280),(2034,10551947467966604615705),(2035,120410617798810),(2036,1085497266461343889),(2037,11806790008310522642478),(2038,11806790008310522642449),(2039,1139531116006826159),(2041,113811198918791)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574920 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b042948cc7138d 0x1b7450f892d06d2 0x6640868fe51b6a 0xc2449c88151186) (w 0x20e40ce82f512b2 0x2c0c4e78368869b 0x330c2a4435f983e 0xfdc1b4813b034e)) (q (w 0x27f46c08113146a 0x12342db876b125a 0x6fc4a182fd06be 0x2054461834d10b6) (w 0x20e40ce82f51272 0x1a2c3068cc485fb 0xd362db876d146e 0x250c1a6848d1d25))) (q (q (w 0x37a438f8f1c869b 0x255c320834d037e 0xbf41b783931e3e 0x22a417a89590612) (w 0x9dc6c0892c85fb 0x2f740c98dbf12ae 0x20c4df86d90ed6 0x6c40e5885b1286)) (q (w 0x24e440a88c305fa 0xbd44ac83090fe2 0x2cea17ec8a9033a 0xbf44af43098c02) (w 0x18a445442fd9152 0x13964af88a886bf 0xd3238fc16b17b9 0x1c7c41c89430af2)))) (q (q (q (w 0x3c7c1b78a4712ae 0x256417e819d06d2 0x13942fc8242869b 0xda478f82d1069a) (w 0x13920cec959033a 0xbf42c789591766 0x36042dc434d833a 0x2eac272c92d091a)) (q (w 0xd344a1835f123e 0x4340cf86d90ed6 0x4ec0ba858f10b6 0x205446182fd033a) (w 0x112c253419d85ea 0x2f43a5805f008a 0x33cc0fa8b3d0176 0xdec107820d0502))) (q (q (w 0xc9417282df06a2 0x1af419b824d1c56 0x1b7436f86270d5a 0x18a408680830db6) (w 0x216c41c8f1d1c26 0x7440df81cb102a 0x230c4a5890b1112 0x236c3f885ad1272)) (q (w 0x17e0e988a9033a 0x73440a83370c1d 0x3fa42f6861512ae 0x189c4a982d5055a) (w 0x22a448f80bb9186 0xb9649c805f1286 0x119217ac56315e5 0x191466284b11dc6))))) (q (q (q (q (w 0xbf603586150bae 0x254c49682f512ae 0x386c36c86270ed6 0x243442d82e50fe2) (w 0x24e40ce88db1152 0xb9648f805f1286 0x243431382fd12a5 0x205217ac19d1152)) (q (w 0xbd448f42fd836e 0xffc3c085f4869b 0xc942a3820f0822 0x44c19b83431842) (w 0x1dd438986cf0a46 0x158c579876b144a 0x189c05d87f105fa 0x230c454834d12ae))) (q (q (w 0xb9402f89431272 0x22a4314892d123e 0x25ac2f18cb280bf 0x12d45d98b3b1ada) (w 0x2f8c5a340bb887e 0xb964a185e31af2 0xb9417ec5b11dfd 0x1dac31389530176)) (q (w 0x43404181a30db2 0x230c454894d0332 0x17c1af891f033a 0x250a05dc0b5025e) (w 0x5bc29481bf1786 0x2b3c08980a90eee 0xbf42f1892d1572 0x674461894d087e)))) (q (q (q (w 0x4bc02f835f123e 0xd4605c8134869b 0x2ee05d834d10b5 0x112e4618e2313c9) (w 0xb9425b85e3168d 0x112c36c876b05fa 0x2ec3f8834d10b6 0x67446d894d025e)) (q (w 0x17e1af891f00be 0x1dac1e140bb8c2e 0x216c09f8e390db2 0x70c0db89431072) (w 0x67446d88a903a2 0x2ec3f8805f102a 0x17c17a895680bf 0x24b202fc35f123e))) (q (q (w 0xf7c20880bb98ca 0xc1c3528b890e9a 0x19ec33e82a10546 0x28944bb83bf0776) (w 0x1dd43b5876f0e5a 0x14fc454894b1112 0x14bc02f88f10682 0x2eac6a4419d9f4e)) (q (w 0x16d42ae82e5887e 0x14bc25c8e75033a 0x22a44af8fa712a6 0xedc347419d902a) (w 0xd36297881485eb 0x4d409b80cd01f1 0x2d7c5c4841d0cc6 0xd042a3867b0d86)))))) (q (q (q (q (q (w 0x18c4ab8c8b0dce 0x252c444829f0542 0x1cb431689391152 0x1db451b87750d9e) (w 0x23c42da876f12ee 0x1dd439687b500be 0xa8602f88f10b6a 0x158c4ab8c2508d5)) (q (w 0x24e44a682a10aba 0x14bc454892f0972 0x22a44af819d102a 0x17c1a088f0833b) (w 0x13dc60d8a428543 0x27b42da867b0cfa 0x2a1c393872b12ee 0x127c251834d0542))) (q (q (w 0x23c440a894b1216 0x22a40ce87f100be 0xd042978c3e876f 0x205445483b70787) (w 0x6743f8805f11e2 0x3e45d38666876f 0x1cec39c86c50f56 0x4dc27c80cd0cf6)) (q (w 0x128c1a685b5026a 0x7cc4a5890b093e 0x1c9c36589770086 0x1fc4543872b13da) (w 0x20540ce83b7067a 0xf0c02f88f11152 0x23c4454819d0fe2 0x24b2066c81500be)))) (q (q (q (w 0x1c0209bc8150a52 0x6762f588c307ee 0x6742fe85e30905 0x2f343918a25125a) (w 0x17b4121822b096a 0x2a1c39389770cfa 0x22a402f88f1102a 0xb5c0668943026e)) (q (w 0x2f342f686190486 0x1c9c4bb81370cfa 0x23c43f888a9150e 0x3344a184b500be) (w 0x22a449788150542 0x22da09bc8a912be 0x205449c8fe517de 0x90a0cec85b0db2))) (q (q (w 0x2d1c59280c3084a 0x130c486819d1ada 0x72441c894d037a 0x67609b80cd1286) (w 0xb9449c81411df5 0x216c0e48839033a 0x1c8c36c8095037a 0x23c41af83bf123e)) (q (w 0x250c09b84c300be 0xb9444a41f3819a 0x1c8c392819d146e 0x72441c8b5f070e) (w 0x18c4ab805f11e2 0x7cc14f86490c1a 0x3344a180950986 0x24bc454895f026e))))) (q (q (q (q (w 0x23c440a83411152 0x26a471840cd80be 0x6e442d88c30666 0x73c3f8805f11e2) (w 0x230a09bc0cd1152 0x13ac26e419d823e 0x148c28a8af304ee 0x1c8c3b58c7d1ce6)) (q (w 0x255c36e86d9143e 0xa0c41480630346 0x250c4a58889053e 0x24b4065805f11e2) (w 0x25425c8e5d0eee 0x254c4548629123e 0x24e20f9c1371f4e 0x2bcc13b855d05ca))) (q (q (w 0xa8609b89430a46 0x1dd43968fad077d 0x24b402f88f10542 0x4e219ec0950972) (w 0x342c19480fb018e 0x32bc30a82cd179a 0xcf44ab80631466 0x250c291805f11e2)) (q (w 0x12e472e8777125a 0x2560668137012a 0xccc5398289185d 0x7cc04a81071186) (w 0x22a4314891f125a 0x3e9c4a9805f11e2 0x253450c895e812b 0x258a063c8a9121a)))) (q (q (q (w 0x30dc41c813b070e 0x247c21f84b109b6 0x253406389570c52 0x17c47888a9121a) (w 0x258a063c0950fe2 0x255c61b83770276 0x247c50c843f0962 0x253406388db0c52)) (q (w 0x1fc402f88f1121a 0x22a449788a9012a 0x2c5bf8cf0818f 0x35b421f8bab015e) (w 0x22a40638629123e 0x1aba063c0950332 0x250c13b87750dc6 0x31c49c80830332))) (q (q (w 0x22a409b80950fe2 0x23ac39e8c8c83e7 0x24b429181f2859b 0x254c16689571286) (w 0x17c09b80950c4e 0x54475f41f39152 0x2fc645838501a6 0x2a1c1de81a30342)) (q (w 0x1cb437186bf146e 0x158c2db87750eda 0x258a19ec083054a 0x3f641b7839d1e12) (w 0x3b9441c833d12ae 0x247c0f9848d0962 0x24e4313862912a6 0x2543f88083018e))))))) (q (q (q (q (q (q (w 0x25344a5890b1112 0x23c409b89431152 0x3d142dc409580be 0xef4063c72b13da) (w 0x4dc02f88f11286 0x3f64258895e83e7 0x22a449788a9129a 0xd7e0d68838867b)) (q (w 0xa940f9836f0679 0x123402f88f11152 0x6d43f841f392ae 0x216c06681f3067b) (w 0x6d406641f3812a 0xd7a1dbc09510b6 0x17c478835f870e 0xf7e04a885b019a))) (q (q (w 0x25442d81ad0199 0x1dd464b87f08823 0x20e42bc85b7076e 0x4dc4a188a90822) (w 0x7cc246805f11e2 0x23c406681f306be 0x4de04a885b00be 0x247c05182a11259)) (q (w 0x4dc04a885b0c52 0xf7c1de872b13da 0x7ce454805f11e2 0x22a40f982a50679) (w 0x216c066805f11e2 0x6b45354095812a 0xedc166892e819b 0x17c09b809512ae)))) (q (q (q (w 0x3484066405f9152 0x2b40518b030eee 0x23c402f8625123e 0x348457b4095836e) (w 0x29ac0568b67049e 0x17c0dc81ad0992 0x2541b781b711e2 0x293a04ac1b512a6)) (q (w 0x2fac2f286a1159a 0x2ec2051c09500be 0x6cc4a18e1d1af2 0x33604a895314d6) (w 0x5b409bc2170eed 0x17c14e80cd17da 0x2ec2051c0a306de 0x6cc4a183410a5e))) (q (q (w 0x69c05140cd94d6 0x17c066824f17da 0x25440a895306de 0x17c056897a8147) (w 0x2b3c3cf83dc819b 0xcdc4c283f70cae 0x24b40898d8116da 0x12940668625123e)) (q (w 0x6fc46187f11286 0x28c47881bb0362 0xdbc02f8095102a 0xd4c06c409592a6) (w 0x180c13540a38032 0x85c7f98a830916 0x33605587c3080e 0x3f9c46d89691271))))) (q (q (q (q (w 0x2ef4267813b17da 0x7ce02f811f0fa2 0x1dac3718a25125a 0x230c7a285b90eea) (w 0x254c312891f06de 0x28940f988c284d7 0x14ec3dc87af0dc6 0xfd449684e70a46)) (q (w 0x27c4b884890802 0x128424e86350fe2 0x242c135848d094a 0x19fc1b7890d129a) (w 0x17c4a98625123e 0x14c18280a284d7 0x2ef409981350646 0x1b8c36787130d5e))) (q (q (w 0x216c461811f1216 0x1ea400f8e5e8147 0x1ab43338135064a 0x17c418384ed0d96) (w 0x145c33e867b0dba 0x1d6c3dc81f30fa2 0x9ec29483370146 0x230c08f836f00be)) (q (w 0x2bec561401f90b6 0x374c5f6858f195a 0x7144788a6b049e 0x7c40a81cf03a2) (w 0x3341358943125a 0x17c4868625123e 0x216c4a9867f06de 0x1784639401f812a)))) (q (q (q (w 0x17a04ac24f1a9e 0xef447840a38f36 0xccc7a28ba684d7 0xc1616489528543) (w 0xc601b80311349 0x24343bb8c031cad 0x28c01bc05f0062 0x1847328acc8147)) (q (w 0xde02f80370146 0x17a051cf9910b5 0xb742134307849e 0x17c14e8079179e) (w 0x17946ab4307860e 0x3c9c5018ee0867b 0x1b844d48b7a86bf 0x8fc1ad88c30e3a))) (q (q (w 0x4fc1bf805f0532 0x236c4ab883910b6 0x4fc1bf8832876f 0x140c0c043dd853e) (w 0x15e44cd8d6d1286 0xb746c5855d0c82 0x26a45bd87670db6 0x230c4a98625123e)) (q (w 0xb1c6d483c7078a 0x25341db83dd11e2 0x4fc4ab805f121a 0xede46d883910b6) (w 0x10fc05580a51a91 0x18942ae8641123e 0xf144a98d0b1b16 0xb1c15f82b9078e)))))) (q (q (q (q (q (w 0x17c14f83bd11e2 0xf764ab883906fe 0x250c07684af186d 0x15e44cd82e5087e) (w 0x255c4a6855d0c82 0x10c40a42e59072 0x18cc0e88209017e 0x250c12d80510c62)) (q (w 0xb945dc818f0d16 0x255c02f827b1296 0x1bf43c742099072 0x14403882450c26) (w 0xf7e0c7868b04b6 0x1fc43bb820905ca 0x1b4c13d809f014a 0x1dac36f86bd146e))) (q (q (w 0x1c8c1ee82950066 0x1c641ad823f0db2 0x3b841bf813f0db6 0xd7c46182df00be) (w 0x8264ab883900f2 0x74c05885e51c89 0x17c32085791286 0xb7e019883912ae)) (q (w 0x1cc30986b90f1d 0xf7c12d805108ba 0x189416f818f0d16 0x1b4c13d8209123e) (w 0x1c8c1ee8295146e 0x1c641ad823f0db2 0x255c1bf813f0db6 0x20e442d80791dc2)))) (q (q (q (w 0x12c058407380be 0x189415b8245016a 0x95c02f827b123e 0x32c19982ec8097) (w 0x1c0c02580a50eee 0xbe411186e50df2 0x23c41de83bb04ae 0xf7414a803300e6)) (q (w 0x1c64391835b047e 0x3b841af86db0db2 0x216c09f83b700f2 0xdfc02f894b1112) (w 0xce4ab88db1072 0x19042bc878b1285 0x12e02f883912ae 0x1b4c039ca3707bd))) (q (q (w 0xa6414f83bd0e4a 0x250a104c27b047e 0x2dc30685b71662 0x27b43df818f0d16) (w 0x1c7438b829f0daa 0xdfc104835b1016 0x3fa205bc95300be 0xb2425c84870c02)) (q (w 0x82602f80ad1bb2 0xa8641c82a11285 0x3e4425a8db70485 0x230c15081b9102a) (w 0x2dc09d8a55020e 0x82c02582090fe2 0x2b44ab88db1072 0x2de4a9805f0066))))) (q (q (q (q (w 0x82609d81491331 0xa7414f823f1016 0x24344a680b70536 0x17c056883911b6) (w 0x1c4c55b40b78066 0x1222150c5b70eea 0x44c49642b79e0a 0x230c15b848d0542)) (q (w 0x17c163829b0416 0x6dc4a188150096 0x2b405b88f1037e 0x12e4a9803300be) (w 0x2de14f82c704d5 0x9ae1de85b71b5d 0x1d944fe872d0ed6 0x52448285490c62))) (q (q (w 0x10c46b689390c82 0x17c056837f090e 0xade4ab8839053e 0x826486894d0411) (w 0x96c0288071086d 0x297c0c7835b0a92 0x9aa028c6d30e32 0x35f212dc7250eda)) (q (w 0x8fc6c9829d1fe6 0x1c64028835b1272 0x9ec486894d04b6 0x17c056820908da) (w 0x33bc0b9870a84d7 0x19044cd8d93159e 0x3243f8826b0aba 0x253414f82b7091a)))) (q (q (q (w 0x255c41c837f121a 0x32fa135c05f015a 0x23c43f882b30412 0x17c05681bf037a) (w 0x1efc666825a856f 0xd6c02d87170e32 0xadc4a185790412 0x12c1358299047e)) (q (w 0x20e41bf805f015a 0x12e019895711b6 0x1dac02dc52f1889 0x6ec63588f084b7) (w 0xb1c5ef426b9e06 0x31ac29788f10cfa 0x1dbc4bb805f066e 0x1a2c306826b0b6e))) (q (q (w 0x9ae41c89430af2 0x9ac3e389ed00b5 0x20e44a189531186 0xccc17a405b902a) (w 0xa6411f8717175e 0xaac157876b13da 0x3c0c50485b7053e 0x6dc0da88f10fe2)) (q (w 0x250c2bc862500b6 0x20e41bf805f1296 0x14c420f405b923e 0x11e403884fd0be6) (w 0xabc02180bf0182 0x189402f890b0f62 0xd045af87290d7a 0x10e4ab88f1102a)))))))) (q (q (q (q (q (q (q (w 0x5140a18f650181 0x3f4c03786110082 0x1af434580430556 0x1ca43318717146e) (w 0x2d7c64187230e4a 0x252c48588890682 0x20544ab88db06fe 0xabc3d8404391e2)) (q (w 0x1c6478805f0556 0x6fc0de80430fe1 0x12c48f80330372 0x14a438040439072) (w 0x24b446184790183 0x10c07a806f017a 0x1af43918a25102a 0x1fc403883bd0e52))) (q (q (w 0x6fc47881b9037a 0x236c41c837f0066 0x10e025891f12ae 0x28f428d874d0175) (w 0x15742bd856f0b82 0x20e44ab894b1216 0x2c940a489388177 0x146c27e85c11fa6)) (q (w 0x2c1c1a08bcd0cc6 0x2ec4fb86890c1a 0x123424a849108e2 0x1c5c5128a370086) (w 0x1894391872512a6 0x23c43f88071077a 0x6e40df81bd102a 0x247c486894d1216)))) (q (q (q (w 0x236c1bf80330096 0x2052021c83912ae 0x254c0db88c304d6 0x396a038c91f0c4a) (w 0x19945f8833305da 0xaac02f827b1296 0x1c44788a090776 0x1cb43598a370d12)) (q (w 0x32c2db87750eda 0x26c4e887f11e06 0x10c4a1805b0af2 0x20e41bf80330096) (w 0xce4ab88db00be 0x30c449c80790595 0x43425e813b0346 0x10e486894d1d32))) (q (q (w 0x3f4c12280d51a0d 0x61202dc35b06b2 0x1dda038c0ab1eb6 0x196a05dc16502d2) (w 0x1b6439183bd053e 0x1e40d3885b0342 0x7f41d5824f1596 0xdbc09d805f03fe)) (q (w 0x32ea07ac8f10322 0x2dbc09c4185872e 0x7640ea8311062a 0x25c6858e85005a) (w 0x85c1388953134a 0x163c6f68031105a 0x93c0c8890d129a 0x22aa135c0f500be))))) (q (q (q (q (w 0x30aa15bc36f053e 0x98422e8633065e 0x1a2c7c583bd1916 0x1b4c51b8723031e) (w 0x68446186db0db2 0x190415b8add00f2 0x2434444885b04d6 0x64441c836f0276)) (q (w 0x6144ab805f11e2 0x4dc14e40f581ea 0x3d40d3816d02e2 0x2bba07ac05f049e) (w 0x72c4a18aa90a5e 0x295c4618fa9102a 0xddc1bf88f11072 0x25dc3b5835b06de))) (q (q (w 0x1b6c36e86d90e32 0x72c019413780be 0x2b40d0885a84c3 0x982135c05f00f2) (w 0x2a8a15bc67f069e 0xaac010807b0212 0x1fc40d0819f0672 0x7140e4885b102a)) (q (w 0x242c44480330366 0xeec111834f1296 0x1c7438b86e10e46 0x23c465f837706b6) (w 0xeea084c67f056e 0x1c5c39182b79f5a 0x1fc2165c37706b6 0x6c40e3885b17ce)))) (q (q (q (w 0xd6c38e86e10066 0xb2c478867f069e 0x14bc5bc42df923e 0x6c40e1885b102a) (w 0x20e40e387f1123e 0xb2c47882df06fe 0x1c216fc1091286 0x10b42ac877702c2)) (q (w 0x158c49c843f1ab2 0x67a038c05f0aba 0x6c442d42e59352 0x1dd437182ed85ca) (w 0x230c03882f58b6e 0xdfc2bc898e80e3 0x254c25280711072 0xd3c02f82c71a12))) (q (q (w 0xed416f81091286 0x27b43df859a80e3 0xbe61ad871d0e2e 0x20e417a84a51459) (w 0x4244a182f906fe 0x2ec61442f59186 0x15e42b188391272 0x4244a182f50aba)) (q (w 0x17c16f80710f86 0xbd67c483a08177 0x9ac09b820303fa 0x2ec4a9805f05be) (w 0xbd610182f485bf 0x85417a813705d9 0x230c02f82df0536 0xcc05d895300e2)))))) (q (q (q (q (q (w 0x23c2038c67f069e 0x342a038c0710596 0x11941cf80bb9be6 0x18540318c990746) (w 0x4de48682b711e2 0x4dc05bc0b700bd 0x255c1ad87170e46 0x32647ec413780e2)) (q (w 0x2534165c063056f 0x1ac44a142df86de 0xccc1df84bf0e56 0x3f64612855d1186) (w 0x23c414f894d091a 0xb0c15e8d0b058e 0x19a430f42ed80be 0x253430a8d61160e))) (q (q (w 0x3a0c46142f5921a 0x312217cc69d0cae 0x24344a682f9160e 0xbe602f82c711e2) (w 0x342c53582ed05e9 0xb1c15e82c311e2 0x17c09b836f05be 0x4de0388957069e)) (q (w 0x1c44ab801f1615 0xb7e14f88f1026e 0x1b8c40a82e51db9 0x26c44c28775066e) (w 0x230c34c86571e8a 0xafc15c8d0b073e 0x254c252807112ae 0xb7c1da8d09026e)))) (q (q (q (w 0x7c1ad42f580be 0x1dd4359807112ae 0x250c17a855d1772 0xed4684813712a6) (w 0x11da17ac05f05be 0x24b40e8881516b6 0x72c41c8137003e 0x1c44ab82df05ea)) (q (w 0x34241638cec85bf 0x342a17ac05f11e2 0x93c5e7865b0616 0xccc617433980be) (w 0x93c08488da8743 0x3bf2084c05f047e 0x236a0cec199033a 0x17c4868f8b18da))) (q (q (w 0x12221eec333076f 0x1fc404f85bf0bd2 0x17c24b84a5123e 0x31343f843df891a) (w 0x17c24b84a5123e 0x1e45594411891a 0x125c182441f80be 0xc16236805f1e06)) (q (w 0x109e59c85e70c15 0x16dc17a8a6b0779 0x1d944fe872d0ed6 0x10fc49c889d0aca) (w 0x2b414e84270862 0x61c1a7829f00be 0x15e4612895685eb 0x23c46858a090aba))))) (q (q (q (q (w 0x254c16382c3057a 0xbd448f83050c4a 0x2df217ac29f00be 0x119a21bcc6f0eba) (w 0x2ec2225cad70bc6 0xd3422589531c3a 0x10de02f843712ae 0x10dc225c1b111e1)) (q (w 0x109c218843f1272 0xa7c02f80ad053a 0x8fc17a8839035a 0xbb417c443785be) (w 0xaf46858615074e 0x16e2176c05f0586 0x31bc39589ed0a5e 0xb1c47882ed12ae))) (q (q (w 0x247c182862512a6 0x20e40d68815086e 0x17c16f823f05ea 0x57c5f642f9853e) (w 0x146c52d4437872a 0x27440ed8bc9134a 0x1c2418689570eee 0x29442d683671ac2)) (q (w 0x34a46c488f1006e 0x17c21b8839049e 0x61407a8ca888bb 0xb24685843708ba) (w 0x17c16382c3057a 0x3fcc4e74437853e 0x254c312891f14aa 0xdc528824f086e)))) (q (q (q (w 0x26c44a9443780be 0x255c39582ed13da 0x23c419888a5077e 0x20e40d781b10fe2) (w 0x2b47f382091272 0xbe409d829f00be 0x23c222ec43711b6 0x1dd4163872d17d2)) (q (w 0xc1431285b912a6 0x24b46c0845d123e 0x3a409288c3102a 0x117614f85ad00be) (w 0x16dc02780451cd9 0x27b402080bd017e 0x31bc394872b0d7a 0xbb4478881512ae))) (q (q (w 0x254c41c82c7035a 0xc1431282f50fe2 0x247c03c828f0186 0x32c22e8a550356) (w 0x17c4a5890b1112 0x236c17c813b053e 0x31c6374045886e 0x16b40ed82ed12ae)) (q (w 0x23c41648305053e 0x17c3128953058e 0x94417a8838809f 0x27440d58fa5035a) (w 0x236c17c813b008a 0x3682063c05f086e 0x2fac4f6877709ca 0x2dac1df820b0e56))))))) (q (q (q (q (q (q (w 0x20e40d888f10662 0x13c48f82091186 0x6ac08380c7102a 0xbe409d804513a2) (w 0x17c14f843711b6 0x2e42dc40458b5a 0x1c4436689ed026a 0xcc449683251b02)) (q (w 0x16b408388c316d6 0x2b414d820b102a 0x1dda027c05f008a 0x28ec128815b0f86) (w 0x13c47840b980be 0x29540d781b10fe2 0x13e022805f0172 0xcdc4f689771de9))) (q (q (w 0x230c1ad871d0e36 0x255c4a9834d003e 0x20e41048071026e 0x205412788db009e) (w 0x17c0568a3b047e 0x177c69e404f808a 0x1cb4636844a80e3 0x31e7d185b68173)) (q (w 0x155c2678c191259 0x31c2ae85631272 0x13c40a875b0eea 0x2e4198844a818f) (w 0x1140388957018e 0x247c3128953102a 0xd342dc40b9809e 0xb2a063c72b13da)))) (q (q (q (w 0xeec4ab820986de 0x23c419880c7076e 0xa6c04d8f030362 0x11402f894d0172) (w 0x247c3128953102a 0x10f432f40b9809e 0x35e449681131786 0x26c09b81491272)) (q (w 0x17c14a829b047e 0x20e440a80450b5a 0x18944a988c30172 0xca063c04f123e) (w 0x2e406382f580e2 0x247c3128953008a 0x2e602788c3069e 0x2df402d86d700d9))) (q (q (w 0x1c5c4fe81110eea 0x96c60982a10b6e 0x20e449c864106fe 0x3c0c0ad816f12ae) (w 0x307410580710fe2 0x4dc11f82951642 0x222446180b90276 0x17c13d890d1216)) (q (w 0x18944a98815008a 0x3cfa036c04f123e 0x196c1398dbb08fe 0x2b74127809b014e) (w 0x1b446d80371ba6 0x17c486894d009e 0xa5201bc0450b5a 0x254c19c804f867a))))) (q (q (q (q (w 0x24342a08dd3049e 0x3072036c05f008a 0x2434036816d049e 0x2c2a036c04500be) (w 0x254c00f88f10566 0x8fc09b804b036e 0x1b446d81ad1476 0x17c02281b50fe2)) (q (w 0x1ca025c13b006e 0x16dc3ba876d0dae 0x5bc4ab864106fe 0x8fc14a8c1d00e2) (w 0x3c0c3128953026e 0x6d43f8804b123e 0x17c13d890d0276 0xdc0d68839008a))) (q (q (w 0xa52025c06d11b6 0x1ce0d6805f05ea 0xcc2d3861515a1 0x4dc0a481b51272) (w 0x18944a98073047e 0x20e402285ad123e 0x1b446d8037035a 0x9447d2406d8096)) (q (w 0x17c0368a3b14aa 0xde0258037008a 0x1bb2022c5231319 0xf7c22984eb0dd2) (w 0x16e4579840d08e2 0x287c3b585170a2a 0x252c48586dd0db2 0x12e496805f04f6)))) (q (q (q (w 0x1804312864712a5 0x24e45678bc3123e 0x17a42ef88db02a6 0x1e414d829915ba) (w 0x47c0258bbd0346 0x17c7a2892d1186 0xb92036c03710b6 0x24344a68d931f56)) (q (w 0xb947a2804a80e7 0x24b4461811f0276 0x12e01b885b00da 0x116c132841b1bf1) (w 0x2f405f85b709e2 0x1dac36f86bd16ee 0x3b0a036c1a10db2 0x15746128957067e))) (q (q (w 0x342c4a5890b1112 0x23c41df82bd0586 0x128c05b829f058e 0x12c02f82c90fe2) (w 0x23c419f83be8173 0x12c14f805f058e 0x44633a8684818f 0x185434b8d8914d5)) (q (w 0x4444ab825b85da 0x2e42da80c71c82 0xefc1b7806d093e 0x28dc391876b016e) (w 0x22240d086db0db2 0xdc42d894b1216 0xb1c478862d053e 0x342c17b82c90fe2)))))) (q (q (q (q (q (w 0x12c02f82bd0586 0xb1c12d88f080db 0x17c15e82c31a16 0x18aa05cc36f0096) (w 0x2e44ab80c7910e 0x9ec4a58889016e 0x17c16388f10c5a 0x222406340b78096)) (q (w 0x31e02f827b1296 0x1c2409c802f0eed 0x17c1ca80ff158a 0xdc2d681d881ff) (w 0x12c02f82c9058e 0x93c07f89a48223 0x19d434340ff80be 0x44407f88db00b6))) (q (q (w 0x9ec4858889018e 0x342c16388f10c5a 0x1ec03f82bd0586 0x28dc38b83290a36) (w 0x4c440a81070e4a 0x2dc39186d9033e 0x17c16487f1010a 0x216c03680790096)) (q (w 0xbb40ec405b806e 0xb1c2d6805b12ae 0x12c02f82c9006e 0x17c16388f1067e) (w 0x1bf4315405b8096 0x17c13d82df048a 0x3fc0ec40c78096 0x18aa07fc0370b5a)))) (q (q (q (w 0xdcc1ac80d50d52 0x222407f88db018e 0x342c316827b1216 0x1fc03c82bd0586) (w 0x1fc4036808500f6 0x41c38b851b0592 0xefc39186d9033e 0x17c16388f100b6)) (q (w 0xdc42d804b053e 0x360408688b6818f 0x67c2d680c7102a 0x16c1df87230db2) (w 0xa7c02f82c711e2 0x31e01b885b0096 0xc5c3548e430b6d 0x90408a852d0a56))) (q (q (w 0xc4c6b089571186 0x27b40cf80c70622 0xefc391872b0db2 0x252c485888900b6) (w 0x342c16388f1053e 0x1ec03f82bd0586 0x17c16487f100da 0x16e01b885b0096)) (q (w 0x9dc2468d6d1271 0xcfc05b40c78b72 0x31c3ba872d077e 0x17c16388f1053e) (w 0x283205bc91f0096 0x255c61280b90aba 0x1e4042805b016e 0x23c468587f100da))))) (q (q (q (q (w 0xb1c16182bd0592 0xa7c01b885b00be 0x674496405b8096 0x1b601b885b0b5a) (w 0x10441fb85d91259 0x254c01b885b00da 0x18da02dcf4500b6 0x236c0a98939087e)) (q (w 0x216c02f827117da 0x16c09d804b006e 0xdc414885a80db 0x93c66e8bec816f) (w 0x2b5447840b991b6 0xc2c68582bf1596 0x93c5f6836d06de 0xa7c01b885b00be))) (q (q (w 0x1b402d813b0096 0x27a431140b7816e 0xa3c2c885930c12 0x10fc6c9855918a6) (w 0x4fc0a988391272 0x253403680b711b6 0xdc42d805f121a 0x1b602d813b0096)) (q (w 0x16dc20d801b1d8d 0x1af44f680bf0b72 0xddc394872b13b2 0x20e4176895718de) (w 0x252c4858889027e 0x23c4182805b053e 0xb243f88085058e 0x12c02f862512a6)))) (q (q (q (w 0x1b448f803710b6 0xb0c15e8d0b0172 0x1b448f862512a6 0x12c02f805b0276) (w 0x145c54c85b88037 0x1b7436c8a1f0ed6 0x12e10b8096806f 0x16e00d81cb1285)) (q (w 0x216c3918153177d 0x7140d98c6f102a 0x6c4a180330d06 0x250a036c95711b6) (w 0xa7204bc01b04c2 0x364c2f3813b0212 0x17c486894d159e 0x1b6420f801b1286))) (q (q (w 0x1fc41598c6f0e46 0x6c4a18d0f1922 0x255c46d892d00be 0x25c4788625123e) (w 0x1b449c40b792a6 0x24b404b88f1016e 0xa7c712406d92a6 0xa7451d88150416)) (q (w 0xd6c42d823f0372 0x1b6438b89ad04d6 0x250c19983bb0e46 0x25e496805f0036) (w 0x122414e8e670535 0x286c1fb820b0916 0x44c0df885b0d22 0x230c49681d1102a))))))))) (q (q (q (q (q (q (q (q (w 0x2de02f801b1286 0x133c0bf80f301e1 0x308c0c3813305ba 0x1ddc06e86cb1896) (w 0x1b7442d81290d22 0x9ac05680a50fe2 0xcdc05b8079013e 0x74440a85290226)) (q (w 0x236c496809711e2 0x17c00d89431186 0x28a04bc46d0a7e 0x33404b81530292) (w 0x236c00d894300be 0x254c4bd806d003e 0x16c42f1899e812f 0x33421f8d6f0eee))) (q (q (w 0x1b404b893912f6 0x6c4a1805f129a 0x163c614406d92a6 0x25e00d89430b0e) (w 0x1c244ec839311e1 0xa7c42d8777023e 0x293459c899f00f2 0x353c2f285e3134a)) (q (w 0x230c02f824f125a 0x1e4c183885a8147 0x8dc24080ad0666 0x196c10a8acb11e2) (w 0x1ddc38481850726 0x33404b80a30886 0x1b4461801f049e 0x254c4bd895300be)))) (q (q (q (w 0x1b6420f897a803f 0x17941ee89a50e46 0x207c4ab8953125a 0x17c00f806911e2) (w 0x205200fc8c300da 0x28440dc83230226 0xefc625872310b6 0x4ec16e88f10666)) (q (w 0x2fb41b3829f058e 0x6c4a1890d1ba6 0x13a034c05f049e 0x2f3c66f8d0b170a) (w 0x230c0348f1f01ea 0x17c4a6824f0f0a 0x13a034c01f125a 0xeb4357404f857a))) (q (q (w 0xa6414a807900e2 0x1c8c36c8069125a 0x7c02f83330776 0xdbc461801b1286) (w 0x6ac42d406d91e2 0xa441928e21020e 0x3092038c05f0416 0x25340d9803318d2)) (q (w 0x25e00d8943121a 0x1c414e80790d5e 0x1b64034892d00da 0xccc1dd87231422) (w 0x342c478836f1186 0x17c00f8785009e 0x2b34233853680db 0x85c2f285e91afa))))) (q (q (q (q (w 0x2ef442d81a7053a 0x24b4486806d0276 0xccc1dd87230db2 0xdbc461801f00be) (w 0x25c1d5406d91e2 0x1c600d89430366 0x1fc204bc05f0492 0x247c41c80850392)) (q (w 0x216c3578073027e 0x1c8c36c892d012e 0x6c4a183330776 0x4ec478836f1186) (w 0x7c036823f026e 0x1aba039c06911b6 0x924039807900e2 0xeec39186d900da))) (q (q (w 0x7c496805f0666 0x230c478836f00d2 0xec202dc05b00db 0x1b416380690176) (w 0x1c602d801f00be 0x13a039c39f0065 0x1cc038804f8492 0x7c02f806d00b6)) (q (w 0x1d4324405b80d2 0xaf430c82791cee 0xca036c9bd0492 0x1a400f894d0596) (w 0x16f45fe407180b6 0x30942cc8bf91ac2 0x1a4486894d0066 0x1b403882c31a16)))) (q (q (q (w 0x6c4a1801f00b6 0x7cc48f403380be 0x1c8c04286d9144a 0x230c7c081830a52) (w 0x71440a805b125a 0x7243f881b310b6 0x250c01981cb11e2 0x2574021405f8036)) (q (w 0xddc1a088c30776 0x17c14f82cb12ae 0x72c42d87f111e2 0x71440a81b30392) (w 0x1a446d805b0066 0x6c4a1894d003e 0x6fc1c980948037 0xce0a48824803f))) (q (q (w 0x2a7a021c03100f9 0x16e17387130d66 0x17e2af85611479 0xb9c673827d06ad) (w 0x1f6404288b480d3 0x2a0401d848880db 0x3f2c0d38ccf08da 0x7c6a780950aa2)) (q (w 0xe4c5f68193159a 0x93c21a401f963a 0x179459b403b94c2 0x1c61c98bed00c2) (w 0x1ce4268b77122d 0x28fc6b1851b16ed 0x100c09c851b00e6 0xb475d858703ae)))))) (q (q (q (q (q (w 0x85c4d28079034e 0xec03881eb0062 0x1c241868a61003e 0x93c09d819306ce) (w 0xb141c98b1d17da 0xb1c15f8d5f078e 0x7e15f8d5f1b12 0x7c1e4824f1b4d)) (q (w 0x91c656401f8726 0x3b9c6ad401f803e 0xc61c98c731b4e 0x13343008ca717e5) (w 0x69c244848b08be 0xe4c0d8836906ce 0x3bc7f3403b8376 0x262c67481eb00e3))) (q (q (w 0x1ce0ba8b65161e 0x1d640981131181 0xf2411c82191abd 0x2561c982d5055a) (w 0x25e04180dd0955 0x34fa051c55d0b65 0x10fc5e140b78aba 0x6c3e088b902ea)) (q (w 0x4046b981b11042 0x2ee2ae8dbe8173 0x1dac4d885b51182 0x210c5a681a30db2) (w 0x35cc00f87d90172 0x230205cc8b50202 0x2e404a80c7980e 0x25600f8c71116a)))) (q (q (q (w 0x12ac5ce83f712e5 0x12d40df8843169a 0x4046b9801f018e 0x25445d801b0ffe) (w 0x25445d81d3116a 0x22ec2b28cca812b 0x22e4410801b037e 0x41c06280730362)) (q (w 0x218c1c988b5012a 0x1ce0808d731162 0x2560ba8d2719e1 0x1ce039801f176d) (w 0xda409d8bbd1cc1 0x1b8c389832305ba 0x17ac1fb85170eb6 0x8e46d38b750bfe))) (q (q (w 0xb3c1e48329045a 0x2e6a05cc07d0726 0x2e5c51287f70ed6 0x27b45cd40c78a2e) (w 0xc9450d87110fee 0x35d42418e9681ab 0xfdc06a820b0bd6 0x18042ff855d018e)) (q (w 0x34a4387813b163a 0x6ec1948a9b0626 0x1782063c1d31abe 0x121474b40d58c02) (w 0x3aca06eca2307ee 0x3a5a06ec0dd0c4e 0x35e408080dd1ada 0x168a06ec01f00fa))))) (q (q (q (q (w 0x1384230830f17a2 0xe4c06a8bf30d2e 0x32406180dc81ab 0x35403e80c71ab6) (w 0x35e406280b91abe 0x31c4080801f00e6 0x3760e981c70376 0x26142dc8cb90ed5)) (q (w 0x1f044288d6d1efa 0x1fdc4298819066e 0x356c06180c901ba 0x6c03e81c7018e) (w 0x6ec6bc80c50172 0x40400f807303a6 0x8641e440c398e2 0x2e46af80c305aa))) (q (q (w 0x74c0dd8d79018a 0x31c400f83930202 0x2dc3ab40b980e6 0x1fdc42988511cde) (w 0x20c72c8e06816f 0x30e7378b9d0cae 0x25e06180970fcd 0x1f3445180831301)) (q (w 0x18a404b40c3901a 0x161405b80c3012f 0x4040eb807d030e 0x18b405c8073003e) (w 0x2c7205bc01b1af2 0x31e32b8cb9173e 0xcdc06380bb0f65 0x1fd43e0880c8177)))) (q (q (q (w 0x36fa05dc1b10176 0xb741b4813b0e8e 0x13543898a5f0646 0x36b4498875b0eaa) (w 0xe4c08080bb1562 0x2dc00d8d7900e6 0xc3c3008e068177 0x2ec5b28c89012a)) (q (w 0x357a05bc393016e 0x2de63880b71de6 0x2d9409d8d131019 0x35842ae830f06d2) (w 0x3bcc6af801b1b7e 0x2dc0628113101e 0x31c41c981011af2 0x267463440b780e6))) (q (q (w 0xe4c52086151b7e 0x14a440640b7816e 0x2ee28b851909aa 0x3982063c5291c19) (w 0x2ec3ad86e3197a 0x34742ff85eb07ee 0x3b9c16c822b046e 0x327442840c98036)) (q (w 0xc8c5ae80c70e22 0xe4c06483c90652 0x3702063c0310036 0xd8c1e080c70c4e) (w 0x31c408082dd0062 0x1f403980b70172 0x31e0df80c5003e 0x37657680831719))))))) (q (q (q (q (q (q (w 0x2dd4300848b1d2d 0xfdc06e80c90792 0x2e476080bb015e 0x31403e81cb016e) (w 0x6c1b38253037e 0x1b7450f801f18e2 0x31c1b4813b177a 0x32603981010726)) (q (w 0x2bac334860118cd 0xe4c2c38b491b7a 0x3740648d6681bb 0x6fc03e80c706ce) (w 0x2dc05c801f0726 0x26c478885b4818f 0x203c0898dac8193 0x16d406489a681bb))) (q (q (w 0x3ce3ac89ed01ba 0x189c01d84071dd5 0xe4c1b4807d1d2e 0x1d44d389fe8077) (w 0x189c44f40f59282 0x1fd40a389da81ff 0x195409081190ff2 0x228c6ef8c191706)) (q (w 0x35e408080ff09aa 0x2aa440640ff8036 0x2c7432b865309aa 0x1dac51280ff0aba) (w 0x1e943db801f0192 0x3d403980b901e6 0x2dc0638d790036 0x189c45040f38202)))) (q (q (q (w 0xec16e80f501e6 0x7c08088410362 0x6c05b80c71af2 0x18045b086968077) (w 0x5d45b2809507e6 0xc401d858503ae 0x2dc05c801f0726 0x189c04b403b818e)) (q (w 0x35e4080801b0186 0x7c039807d1c2e 0xec0cc81d7030e 0x75c2c280b9018e) (w 0x2e4063803b0332 0x185406a86048077 0x357c16c85e500e7 0x7446ad81c30456))) (q (q (w 0x31c43c881b7039a 0x357a04ac03b003e 0x356c0e182d100e6 0x31c43c881b703a2) (w 0x133424340738076 0x186c300896b0812 0x333a04bcc730bd6 0x2b340fb81770cde)) (q (w 0x3b9c04b83e307d6 0x2c7204bc2d9046e 0x10145178ae91602 0x2400283931482) (w 0x3b0416c82370c02 0x7340db8095012e 0x1cc0e18d5b03a2 0x7c1c98c710f22))))) (q (q (q (q (w 0x1cc7738c730076 0x1e440e68d5b003e 0x1ce01d839318e2 0x15442308ca707e9) (w 0x1a5c2858605133a 0x70c520807317e6 0x1ce01d839303a2 0x12343ba85b71c59)) (q (w 0x3d2c4e680871dda 0x15742858ee701aa 0x29045f986971a3a 0x7446ad807d0386) (w 0x31c43c881b7039a 0x25601d801f0726 0x25430a85ff0061 0x1cc1ed85d70bc6))) (q (q (w 0x4ec01d801f039a 0x3a047f389a68063 0x1b6474b876b15e6 0x23046e0811f0346) (w 0x3bc4523807d1a62 0x1ce03e8ee71ace 0x1cc719830f1ac1 0x6dc0188c41148e)) (q (w 0x1e446ad81d1039a 0x7c638803b0386 0x7e08083931482 0x121a018c5870aad) (w 0x2f640cf403b896a 0x2562c38a0e80e7 0x317a04bc1bf1085 0xb8c1ac40b78986)))) (q (q (q (w 0x380c0d240b986f2 0x30e08f81531da6 0x31e4a28e0b1275 0x383a06ac4d51f9d) (w 0x248c65e40f3838a 0x1dd43b586e3144a 0x2f3c03e40ff823e 0x44615e8db28213)) (q (w 0x4a624c89f51861 0x1eca098c37f10b9 0x1eca09bcb151bc6 0x3a7c3ee41839df2) (w 0x64e4d788d8830b 0x7b41638e05103d 0x5b40b88c1d03d6 0x37120ceca61049e))) (q (q (w 0x337c5308bfb1bde 0x13120cec24f033a 0xccc7b441f3815a 0x5760ae8a4e8433) (w 0x8b63918a111be1 0x24c211cc2071b19 0x4140cb42498a46 0x65e4d887e6820b)) (q (w 0x383a129ca2b0349 0x14145aa425b83a2 0x6e40df8e2684c3 0x2c642bf868684cb) (w 0x2a145f6426b8cb2 0x3ed400d42799596 0x22e43ff8101018a 0x16742c488c50366)))))) (q (q (q (q (q (w 0x364c756427d9c4e 0x29cc09d807904f2 0x1c8c36c80c5033e 0x189c159807d1f02) (w 0x389c0d988c11086 0x22fc0e58b17115e 0x5540e487d91166 0x9e40e5827c84f3)) (q (w 0xeec10488c484f3 0x3e047138909053e 0x3fb2104c8af117e 0x22bc10488ad1c4e) (w 0x7140e487d90396 0x1c8c45986251182 0x7140628c310db2 0x210c45a81c90fb2))) (q (q (w 0x71413c42098366 0x3282104c20904f3 0x175c303427d9c4e 0x3234138826d0c8e) (w 0xaf403e426d8c42 0x233c5a988448543 0x40441188d111a6 0x1260248138859f)) (q (w 0x24c2019c03311cd 0x2f5c33c42d19aa6 0xb7e7ee88e305b3 0x1c5c1ab82851371) (w 0xccc16c42e39422 0xb9616382ca85b3 0xbb61918e4f0641 0x65a17ac1b110b1)))) (q (q (q (w 0x1d644f68dab1146 0xbe63498af0832f 0x38fc32c87870b01 0x2192182c8b1117a) (w 0x32183c16502d2 0xc2c17942318462 0x1f6c6a08800861f 0x237441188cd11a6)) (q (w 0xc4e32c85968623 0x231440b889911b9 0xcf60898df08673 0x3b4a19fc8bb11a6) (w 0x310a1a6cce7152a 0x5c43cd43638a46 0x236429a883686f3 0x29c10b829c8727))) (q (q (w 0xcc4493875a875b 0x240c45d80dd0fd2 0xcfa1d8c10111d2 0x1d6c1d883b78e26) (w 0x22ec474833101ba 0x1f9a1d8c80f0202 0x16e424c84711356 0x1c8c3958a2513da)) (q (w 0x16d406e43c1877e 0x30621eec75913da 0xa4c4b643df89aa 0x371a1f5c16d0e12) (w 0x79c2e9816d19be 0x17941278a61085e 0xfce1bc8215042e 0x101616d8d1b15ad))))) (q (q (q (q (w 0xbe656982f9085d 0x1f2c32a84d51eed 0xccc1dc84118e46 0x159a1dcccdb148a) (w 0x196223806507de 0x1cac4f685b519f5 0x106c1de8a448837 0x15740ed81390a36)) (q (w 0x17f40328af10062 0x8d417c85c30772 0x3bc20282330586 0xdbc16e8c0301c2) (w 0xde40b68709179e 0x93c56d829f14c2 0x3532032c09b015a 0x1940f581ed1612))) (q (q (w 0x29844d283ad015a 0x42c1bc8a4d049e 0x8dc6ba406587e6 0x2c0c20385eb0c86) (w 0x1f403281008467 0x13541894065803e 0x1794233881e8587 0x2b412789a510be)) (q (w 0x29440db86a085f3 0xfac1d68f3a86f3 0xf141278a61134a 0x2b741bc8065058e) (w 0xee60d38bec86f3 0x36641dc8def1b75 0x67440f43b9858e 0x1941bc80a70772)))) (q (q (q (w 0x33ac4fc89e6833b 0x1c241bccd251496 0xa7c14780a706d6 0xee60ce8065149a) (w 0xf043128a7111dd 0x389c2ab83b1026e 0x6cc0d681951af2 0x337c1b683b31d02)) (q (w 0xde209bc101053e 0xa5414f813702da 0x29c0ce806505f2 0x4de12783b90136) (w 0x9cc6cc847f1951 0x3532139ca61103e 0x29c2f282731912 0xa4c10a809b0142))) (q (q (w 0x29846e9409b8522 0xbe404d81368143 0x318204dc19d00ca 0x5c41b083ad14c2) (w 0xc2c5e7413782da 0x2f944084137826e 0x2b2c68f8951001a 0x4dc1d981b3035a)) (q (w 0xeb40f3413786de 0x29844d28b6707d6 0x67404d8137049e 0x23ca032c07d00ca) (w 0x287204dcdf71652 0x71440841378b0e 0xb1c55f891a833b 0x67441a41e798aa)))))))) (q (w 0x24d446b8e691cde 0x22fc0808bc5085e 0x6c48d807d12a2 0xfc42e786250c4e) (w 0x814100888f0ba6 0xcec62d040e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,702630269064978460),(3,1026919682631073927),(6,8412526041763293757582),(8,1026919682631073939),(10,657604719695413264),(13,114),(15,16980123835),(20,113644783112542010357768220),(24,1139534415481421978),(25,8043645193032022056987),(27,86748065148960638346387478),(29,1085491219147604110),(32,82209907568657337927475207),(33,102814471741486),(34,157786428858448),(36,576945347090337350419834077318),(37,102816082436231),(38,1523798),(39,16174669997),(40,69287875487300939246086667978653515793),(42,1000367381624103139723830427682),(45,1072109273214080734491128037431),(46,2332719768173730046861926101008415),(47,117269494288334069109948482),(49,139104395854000),(50,842267698989522990),(52,6369444173129812637842476311650351),(53,1139543212044009646),(54,927820691699654671),(56,986402129861361811),(57,477898052143236709364611104790),(58,1080947480969535511),(62,1425454),(64,87421510336535),(67,927828394320977935),(73,1582191371073917348503010435743750),(74,139103322202307),(75,123708010577950),(77,9298023806543120015419),(80,103366643810479),(81,1585388571379564624),(91,1085495068646187153),(92,11585073224685896048666),(93,103371201042077302919839766),(96,1540278906014588953),(97,284755831075917288663582760974),(98,10604445719),(99,41875225666755406042644255896592900121),(100,106393515609144219029741656),(102,13892968583),(103,7084234334676256817183),(106,34759975013195857113899037),(108,282270278373146871828672757766),(109,2028471242300489109506482273075206),(110,846818694760563543327973761079),(121,1013396231512383511),(122,4868332967906213989869155313713239),(123,123709823778905),(127,13023797680640209903647),(128,86),(129,65289853400927223210492040),(130,66498779238556251163148428),(132,102816283836462),(133,11745353782),(136,132502896615590),(145,118477903405421912725274630),(148,3579082724898160951313),(149,1139543210433405103),(150,1062973771504795852),(152,9297870615429802868765),(155,139103590686939),(170,1777718),(171,1585320401323024457),(172,97318255845422),(174,788217356501565579),(191,981886983952629915),(192,8412728724089973891266),(193,623984045235448433838031224888),(194,105562780409872),(198,936862535235395729),(201,8855301948774091194429),(203,8701708382995936811503129442574358),(206,138553834872945),(212,117277610869221904951296017),(238,80273610948643),(242,13872419971122982297655),(243,1085493419378745521),(244,873792345753075846),(245,873796743799586950),(246,124804368777350),(249,554660311501097625746096128143),(250,14905419600110310195234),(251,873791246241448070),(252,873793445264703622),(253,873797843311214726),(260,15100780598),(264,1324083581899038726),(265,1324087979945549830),(268,4612203982966432915485),(278,11843327641718031310870),(280,8597209658031483486350),(281,8338860663757503455367),(284,76473450412170705508991157),(285,113812742463627),(288,117570471175457090184601610),(289,1085495068646301872),(290,1342097980676988938),(292,1008926169338945623),(294,247725469376659481),(297,16624574865262352122691598),(298,1085481323139948679),(301,1013416022721683479),(304,4243161012350123982873),(306,15100796985),(309,517249969239985325220183163116841744171036),(310,16980517037),(311,124258371403944),(314,1135039062660849834),(315,1585335794821455960),(316,123708950945846),(318,10589295873008406814780),(319,10588723865274370351130),(331,1072108970797933207916078424086),(336,132503030833198),(339,67707557569739948162424879),(340,1080969473349263407),(342,1085495067438227601),(344,4280081524847911821337),(346,2271877482961575959456478019256354),(347,9335137994165582266544),(349,8892199941622327533721),(353,4612203982418153496601),(357,1139543212178243760),(358,9335137983169325023376),(359,67707889516591773727014967),(360,8265123215508995792923),(361,8892168412026620747834),(364,522474735742189623),(367,7600923313275444772924),(369,124823989222188461456769071),(370,9335137994164508524719),(373,4612203985717024194620),(374,93702597957880921314410536),(375,11289920815357093109778),(377,12483723443),(378,1080970023978008606),(381,4612208489316382900253),(382,8412733231537757569198),(386,7626495530743599245966288028762166),(387,986374640459890742),(388,8892398120348641968299),(391,12685099187),(392,41875225637063584962902417411477553207),(393,4612203980218794696729),(395,117269494288329120636485649),(396,4612208489316584456252),(398,2066283061724846432270),(399,11843327642267988451354),(410,3689794699695275442210),(412,76169189509132378759159878),(414,93695994163116321169399833),(415,767590531065540951830738436121),(417,10330573020586223779857),(418,2028399433919380983149711151349784),(421,12886417581),(422,284755831075917288663650066470),(424,693273021356469244245145993233),(431,4611951758295274070030),(433,4612203985716957077583),(434,56523849896099208473297038),(449,139104395952340),(455,8264704358201246007325),(457,594267439663483219696270639186),(464,3210026233041032364063),(465,16980123821),(468,139104395944141),(470,96218677239943),(471,837753099548024890),(475,1072123780729744499455922995225),(481,3579028674007124877329),(494,1062220261596219708961398120503),(495,103367400765086945107173401),(496,14794739153262386675778),(499,1135030266098114719),(510,66499000698567076326113426),(511,1468216364308684806),(513,1080987069696835665),(516,113263121064070),(520,794830048814099235124818927666),(528,68916852324294334302339214),(529,4219253764885110406635521900691482),(531,7637861869859160514719),(532,8412701705240854495426),(534,120960977551507),(535,129757540212911),(541,132505044361410),(548,8412710713539151020189),(552,72543814313632103021019278),(554,63140865388219903148654454255768895554),(555,1396146124410445865),(559,113813212414094),(561,15906595021),(562,9335115465721481019580),(564,11584825526706189361181),(567,3579082731498452017178),(574,2398346976348290105366),(575,68915745429563624255717533),(589,932341339932188702),(596,878304192523108507),(598,34759975017706603835285526),(605,460548454589179168865973952534),(608,132504641470609),(611,8855450582408893153424),(613,1008923428546789520),(617,1013412181410783290),(621,68916852324293234790981789),(625,14228807826),(628,8892393607397057765432),(631,8412584596256037658792),(634,123314123386405015691821122),(638,33853944717761840547381292),(643,15201202598601915113497),(644,103371201069098900751310918),(655,14942313108601580388418),(665,4612203980767409692728),(666,3579078226249758760989),(668,15034163352),(670,98967590600758),(679,810742502202261534),(681,2332704912893443004169322554933273),(691,139104060408020),(697,123314123386407213708361757),(699,16617317571321613030285861654378921990),(709,1026919683100868776),(710,15168397517),(714,284754017687192385712879280150),(715,522465391034163225),(716,139104395993293),(719,105565598990393),(722,1135030266232520860),(723,139102919434394),(724,1135028616763613340),(728,1026944974552948875),(733,1585320401323032601),(738,2900067),(742,24832065637),(749,1085488468623065142),(759,563013181850222648),(762,1621357445551554600),(765,131957033337000),(777,1639371844329504812),(782,8265123232005697019962),(785,1135039063399170220),(796,3691241495),(797,4612203982417817985053),(805,13893132430),(813,96768768688297),(816,1855545175393894417),(821,16913440980),(822,16913440948),(824,1139543211641249949),(825,931024605536773599839077720086),(847,14351864145614343323654),(848,10201784459),(849,14499438098204019736582),(850,14315123789751604543522),(851,14942159955973048975366),(852,15089733908562725388294),(853,15089887043596923011106),(854,3449143),(856,235851754471504),(857,3547451),(858,1860050425496748082),(859,14499591230488700059682),(861,837768498281513018),(862,3481873),(867,132505044066449),(869,3449113),(870,3514649),(871,3547417),(872,8855419042361449373723),(873,3416349),(876,3383583),(880,3514655),(881,3547423),(885,217710819131438),(887,33853944758281041174921250),(888,3186983),(891,3350823),(895,3383599),(898,3186995),(899,3579082729298489475127),(900,103366643761299),(905,3547447),(906,1562817797892571196),(907,3383611),(908,3416379),(912,80273610948675),(918,3547457),(919,3187043),(920,132506990485649),(921,222108865642542),(922,13873572903074627518541),(923,3187015),(924,14942313105852063088706),(925,15052993570294320398402),(929,3252579),(930,30226244908204568376573962),(932,3383631),(937,1860102650487038022),(939,34760196396652087829258262),(940,3514711),(943,3394610782212584628246),(944,102815008768139),(945,3514715),(947,4611951758295274070038),(948,711649014735487006),(952,1585320401322819609),(953,626470506366924330677927387281),(956,1080944184179867760),(957,702641815480746012),(962,132502896591017),(966,1819515829424324652),(970,3579082731498519478298),(971,1414224301640867890),(972,4612203982416274407453),(973,102816082509963),(974,1441187618846343197),(976,3416435),(977,12654984380961251581974),(982,16106774582),(985,522470889263661112),(986,175926222913561),(989,238048629981232),(990,3394610782210705539086),(992,34760196392146838866862102),(997,3383667),(1000,12617969311018801094687),(1002,3394610782210705539094),(1003,71637267482341324170477710),(1008,1418650926796947470),(1010,34760196392146288641253398),(1014,810742502202146832),(1021,810742502202212376),(1022,6973711486325084610614),(1038,10551947485560401289245),(1039,1135039062660833455),(1055,12654984398555518156826),(1067,68010157959581162123018270),(1072,136128400686889749762659555718424179056646),(1074,80273610948662),(1076,837749804301860922),(1078,864771402066083904),(1079,1017924578943811722),(1080,1292583126337929242),(1081,1012721393541574235948121702410),(1083,927821796849270862),(1084,284752808613717738307371589654),(1085,98967590600790),(1087,981864992377716826),(1089,1008886590141939808),(1091,123617277192009961460531234),(1093,1139540460647653546),(1095,1135006073687965820),(1096,284752808613717738307371589657),(1097,10552240221737351110670),(1100,4243142988607644950553),(1101,13824868399),(1105,12618090910408166268950),(1107,129756265046155),(1127,123157785288762),(1138,103371201222221288081719318),(1149,37783174906860530037088278),(1160,1134987379708313724),(1192,1135006073687965813),(1197,113813011112078),(1198,2629919),(1200,11437373169657520209951),(1202,1080947480969617497),(1203,1080987066072694873),(1204,1288079525166702614),(1206,6936818032266620067982),(1207,113813211979918),(1210,157784281120816),(1211,3449209),(1212,3088705),(1214,1000285777286429109445917474850),(1215,175926223011895),(1217,916177787583101432530488442964),(1218,522470888995160120),(1219,2892063),(1220,3088695),(1224,8855148803293056737310),(1225,594245071879327059109264850984),(1226,522465939649134640),(1227,3579064711049407315990),(1229,120960977617103),(1230,1933507),(1232,909836537881247886),(1233,8412670175645416308881),(1234,102816082608270),(1235,8855419025868775497821),(1237,12618090910408166268998),(1238,10551947485560669921311),(1239,8855301932278463569979),(1240,1585329197751664657),(1241,1288079525166702606),(1242,124258706907275),(1243,1013423728900579470),(1244,1396151622304153638),(1245,11806479192865622130736),(1247,1288059732078305294),(1248,12617964804669589348383),(1249,1445688469694595114),(1250,4611978784842518511658),(1252,86321931223104),(1253,8154325639884241059904),(1254,139104396050640),(1257,1013416029231218712),(1258,139104396001482),(1259,1878069771875745852),(1260,2398346971950243561486),(1262,68917073748282960456048834),(1263,131954280882240),(1265,80273610948694),(1268,132505044336841),(1270,3514721),(1271,2892097),(1272,176478126571600),(1273,10588683330128273858582),(1275,4612172457769041354800),(1276,4612203982416677044253),(1277,470969905316932940674978654380245997666310),(1278,3383643),(1280,85766269509660),(1282,37783211917454912755327005),(1283,8265136760946588352608),(1284,29319845686888028321480733),(1285,9335079445721964413122),(1286,3579082729848245289008),(1287,14765744323),(1288,3383607),(1289,86446313656174570914635807),(1290,2629943),(1291,1445686270402805782),(1292,76473450448209948895207618),(1294,16980418780),(1295,3449175),(1296,1292580927314640918),(1297,3247018808625449877526),(1298,3383639),(1299,3088727),(1300,10588822942266880737311),(1303,9335079443522806939842),(1304,15033114678),(1305,139104395853993),(1307,3416445),(1308,123158187999289),(1310,14315123807345938333762),(1311,131955221053470),(1313,1621353595046060072),(1314,131955221332032),(1316,986391133402873998),(1318,102816149790886),(1322,932341340804694166),(1324,138552290541615),(1326,68010231755542662560481310),(1327,3416411),(1328,13087760559),(1329,93469629595694),(1330,12765664863547799822362),(1332,1134992872366907451),(1334,27808651491857247890653213),(1335,113262583087151),(1337,2398328957551734079502),(1338,8265123215508995563547),(1339,96768768483463),(1340,4612203980767409700920),(1341,1135030266030686301),(1342,13557538989),(1345,114363101986951),(1347,1441187618644942865),(1348,1441187618577834001),(1349,3039553),(1350,7084382987553988771984),(1351,4612208495362153349176),(1352,37783211917445566571151389),(1353,3579064711051689263152),(1354,3039543),(1355,120410416423054),(1357,102816753819802),(1358,4612208495364770594872),(1360,16617236399593237087901235419493253126),(1362,13651113095329869389874),(1363,1693416687716180024),(1364,1693417238075727897),(1367,2398324453952106733582),(1368,1008893734148317239),(1370,1134993975368638494),(1371,1396146123604959254),(1373,114363102060679),(1374,1666400589322010674),(1375,1425487),(1376,76170591763467142023053466),(1379,990912328639144095),(1380,8892357580805304344770),(1381,102816082632846),(1382,15167873163),(1383,120410416398478),(1384,72846488503903778604712080),(1387,139104396001450),(1390,102816149790862),(1391,626464154045500038928367288342),(1392,139104597450972),(1393,105563719933982),(1394,107215269077047),(1395,13651108582383788974135),(1396,76472970792326687528386754),(1400,990912328639144083),(1401,193520556802135),(1402,139104060407989),(1404,103915594293390),(1405,65893393987035604224016527),(1406,2398324455051618361358),(1407,11585073225236054728730),(1409,114363102126215),(1410,113254932684857),(1411,132506990543049),(1413,2398346977998698528794),(1414,134706013634740),(1415,14698438810),(1416,1819479540909793286),(1417,119860794843279),(1418,138552290484302),(1419,1085491220020134095),(1420,1711436585595797564),(1421,124255954870343),(1423,1080959577744744497),(1425,932336942758183047),(1426,8412728729038447247554),(1427,15101288653),(1430,1080969475833340048),(1431,7084401006900703273116),(1433,1693417237404647449),(1434,13872514556610761654297),(1439,72846193360509896266252482),(1440,139104059367485),(1441,9298023808193931870364),(1442,76169411027718040785748122),(1443,120410483581126),(1445,648548036309671951),(1447,1670883296013762582),(1448,9298023808193931911324),(1451,284361177655804617240852458975203837999482091549876258),(1452,1292566082363932698),(1454,2066283061724846407694),(1457,522465939649167416),(1458,986391685037965471),(1460,2398342468350616248334),(1463,8412728726838417309849),(1464,132505110650929),(1465,12550758446),(1467,3579064711049407315982),(1468,3579064710499651502097),(1469,1288061931101593622),(1471,114363102093451),(1472,3210102802481504575502),(1473,3579082731499056414746),(1475,23576857725373137717116934),(1476,33853797089752859659304994),(1479,916141521358084541188770512926),(1481,2066283061724846440470),(1482,3247018815222519611406),(1483,3247018808627060531226),(1484,193520556695625),(1488,188022327369750),(1489,1585335794821423133),(1490,4612203994513452793944),(1491,4612122915974116999197),(1492,113813010128967),(1493,120410483581063),(1494,8892357588501684396212),(1496,508960090112925752),(1497,1085491219952951431),(1498,132504104607790),(1501,13960241230),(1502,1288077325875011610),(1504,8892222462368907911337),(1505,66196141802114400809312278),(1508,4612122915974116933661),(1509,7158129427602614665262),(1510,8892393607395178717240),(1511,102816284008602),(1513,1441187618846277661),(1514,594278926414552331282430550159),(1517,1013430326977511631),(1518,869297544366366874),(1520,96768433111086),(1521,193528073035864),(1526,103366643802266),(1528,175926222856209),(1530,1932106369059192849),(1531,1288114711418036255),(1532,9335137994166119268546),(1533,873804443132747949),(1534,76473598080712632732090562),(1535,34760011924705548257411097),(1537,873796744135131270),(1538,2398342472748662759446),(1541,15168258157),(1542,4381495706021261461097490666356870),(1543,111834936455214295537082418),(1544,34758794281953104282992662),(1545,4612172460518827057181),(1546,12765709898993713274909),(1547,1441220604597764125),(1548,12618009843415447429145),(1554,139104395952309),(1555,106115422855322),(1557,33853944681719847509622818),(1558,53332287078425),(1559,26296534905579585715617823),(1560,1288072926217814033),(1561,1860034480363323414),(1562,132506319446221),(1564,5111707018198229858482824394784815),(1565,9335137993066876190926),(1566,235851754438736),(1569,37783175050993312446734415),(1571,12685041810),(1572,9335079443521531822237),(1573,3209985700644520189978),(1575,102815746965650),(1576,3579082725447916797974),(1577,8412701696994047139994),(1578,132506520920271),(1579,132506990485703),(1580,837756402579759239),(1581,1666526483470770226),(1582,932341341543014539),(1584,7158124910807975280774),(1585,9298086840439994327101),(1588,9335137994166656278722),(1590,1441220604597854264),(1591,1441220604597854256),(1592,16980074669),(1593,103366643843242),(1594,139102986281117),(1595,7342448203917374709791),(1596,123615100291544634567647238),(1597,16106569775),(1598,175930249584693),(1599,909836537881018507),(1600,842268248410013742),(1601,4612208486566060326968),(1603,113812541137055),(1606,139104395690157),(1607,1085473625619234989),(1608,1135039062661095631),(1609,111830250518335616813850679),(1610,117269494144196338226946082),(1612,139104395796656),(1613,2271877479334687806636249575604240),(1615,34760196396652087829258314),(1617,1085481323140079775),(1618,103375185250551454533009480),(1619,1008927827197239452),(1620,76169411027715291604025498),(1621,1585320401054588943),(1622,139100771688618),(1623,139104395985113),(1624,114363102478537),(1625,124259512475818),(1626,1022601344229814078840305811543),(1627,8043645193034236928064),(1628,1022573837773095336522956595222),(1630,1288077325875011598),(1632,15034163405),(1634,132506990420137),(1637,2332717292596215017449751684071458),(1640,193520556761168),(1641,113813010899079),(1642,9335137996365880688828),(1643,626466576730713201534865498259),(1645,986403780672577695),(1647,102816485294234),(1648,111829918476942290041921591),(1649,436896997912944662),(1650,1666400589322141778),(1651,11437499272096421175334),(1652,932332544376094855),(1655,986404327542382734),(1656,120410080493714),(1657,16616688715103144019930474951534026758),(1658,67705675501939922743738394),(1659,7600896314770914394139),(1660,8855274911783164182555),(1661,131956429406304),(1662,16107814966),(1663,106394770212927811797917783),(1664,131954280759343),(1665,3209985700644520189966),(1666,7600923336362504347663),(1670,8412584591307564245127),(1672,86446239810705904330072086),(1674,95662813470735),(1675,788217356300263559),(1676,522470889263652920),(1677,1139535512979595432),(1679,864790096045736000),(1680,842260551761551502),(1681,1445691218205229094),(1683,986399381686542483),(1684,102816753819818),(1685,101716571013289),(1686,139103388950701),(1687,842269349196808334),(1688,1425521),(1690,8264857502583775559738),(1691,981868288160776281),(1692,72846340947976033335263408),(1693,8043618171432042995739),(1694,139104396050608),(1698,1135026963334570077),(1699,138548129734672),(1701,564558995484809328130700501135),(1702,8338910219297732550794),(1703,124258371461295),(1704,104576695600647841765384221),(1706,8892141388779454971934),(1708,120960977182859),(1710,113260301246494),(1711,9334921798841533825192),(1712,139104597450940),(1714,86446239720610822038478870),(1715,131951998918686),(1716,4612208486566060294173),(1717,131955221282874),(1718,120410483581070),(1720,9297870661063897899023),(1721,83568857112630),(1723,123155503587415),(1724,15033630809),(1725,102264782659642),(1727,12987435652987310841948),(1729,106394770266968805148909648),(1730,94909974291527954891882522),(1736,34760196392146838867107869),(1737,8412701699742423531662),(1738,9298086833846011830353),(1739,7600761199081552486428),(1740,16175112368),(1741,8043708259925788049435),(1742,927828394523099279),(1743,4612203985716755521565),(1745,14020088509200706527261),(1746,131954281152569),(1749,103371422700243763445039126),(1752,8043492070650799120522),(1756,7600770212331275804806),(1757,68915893012529460567990440),(1760,8855148803294063091727),(1761,37783175023969511833575449),(1762,124806650757288),(1764,138554572185712),(1765,1013415479005937692),(1766,8389566518),(1767,65893947393870761792094364),(1768,10201276470),(1770,5111761502976308495699086725669006),(1771,76473450448213797789876404),(1773,12618090910408098652182),(1774,1441220604597854263),(1776,842270998598623371),(1779,15237528568874854981654),(1781,106114617524393),(1782,66195846802871445708161179),(1783,106115422871721),(1784,11437499272096421175318),(1785,139104395591849),(1786,8375664084311025746090),(1787,1135009371148263485),(1789,846779546028318867),(1790,1026919682631098536),(1791,927840490828922958),(1792,8043618172539943247899),(1793,3039519),(1796,37783175050993312446734358),(1799,83566574952471),(1800,1008905284121591904),(1802,10552375365460568563734),(1804,1134990677303369817),(1806,10201079865),(1807,62569069307998211073687698),(1808,11437373169657520111647),(1811,12886147129),(1812,94911671369464737698267180),(1815,1621357445551693864),(1816,2398328957001978265617),(1818,1441187618644942863),(1819,93469830922286),(1821,8043428983966091583535),(1822,15385107038258567241778),(1823,122408351372412926619615298),(1825,123315045737123898500644930),(1827,1324085231569133574),(1828,139102114128042),(1829,564566551271195428713596698780),(1830,9335061411529963667552),(1833,1085495067169652907),(1834,1765453939715137542),(1838,114363102011527),(1840,1139541008456212510),(1841,12618469225971206258775),(1843,63173864344768345200222350),(1844,4612203982416274448413),(1845,120960977592467),(1847,4280162589091381567513),(1848,68312352435422230622732334),(1853,8154023894309080105016),(1854,1544782504635129870),(1855,132505044361386),(1856,14161445043),(1858,132505849667754),(1859,7600923335263932358715),(1861,932341340804661275),(1862,34155733486830477442940945),(1863,24846642980786600741089406530492738447876611489798),(1864,1139534415615557660),(1865,132505111371945),(1866,1013429773462618128),(1867,16107814959),(1869,68917073743777711762563266),(1870,12765583798204147130397),(1872,20771215915288153484462606280588328994),(1873,16107815086),(1874,1441231049958326319),(1875,1441255794271592495),(1876,139104395534481),(1877,9298140877039728304144),(1878,981886976972283931),(1879,9298239962829606625341),(1880,139104395583657),(1881,8855419025868774957083),(1882,86742604520875811462660118),(1883,106394364519633739590410296),(1884,25233760344),(1886,119852807479319),(1888,981871590655615111),(1890,102815679758382),(1892,12765556771658043711519),(1893,711652309981650974),(1894,810742502201499705),(1895,810742502202245148),(1896,1080962878159519856),(1897,111829881506892948957519927),(1898,1139531116342124698),(1899,10588867995857488306198),(1900,554655172902092315284621099022),(1901,139104395731117),(1903,1008912429671514140),(1904,1288061931101593614),(1905,1139535513248047272),(1908,9335137994166253592770),(1909,8855279415932480438384),(1911,1080944184179867695),(1913,139104395731113),(1915,837753100084912186),(1919,8338914723447048618122),(1920,138554572242991),(1923,9298167939325865631837),(1925,10552519497145680912406),(1926,68312426362018359441178758),(1927,13873086582487276978232),(1929,11585046203638290464813),(1930,684626314170916880),(1931,9298140883638609731611),(1932,8043618171438351753274),(1933,856730677555827116400691798094),(1936,22951780374),(1937,138553498501209),(1939,11585118260681968443421),(1940,927821796849270897),(1941,1080977170065604742),(1942,932352336927637648),(1943,1414224295265525810),(1944,1008905284121591897),(1945,120410416398351),(1946,120410415538259),(1947,131956428636249),(1948,981871590654828571),(1949,9298239983722609852550),(1950,7637740263871517638790),(1952,131953878057007),(1953,1080950232500273168),(1955,3357676757270472679438),(1956,37783175050993862202368059),(1957,72846193301955953345216706),(1958,9298023790046486437952),(1959,4612203985717024186428),(1960,120410416013459),(1961,1085481321395208337),(1962,8412701699742826545306),(1963,1013423176526970904),(1964,7018189138991282721664266175774751),(1965,120410415939719),(1966,13960339651),(1968,13909362977973501091862),(1969,508960090045816888),(1971,927825092095434830),(1973,9335137993066674766028),(1975,1103435241194446904),(1977,3579082724898160984081),(1978,106113408614416),(1979,131956026753114),(1980,138554572243023),(1981,132504641462417),(1983,53337808916823316704218375666687991858),(1984,175932061524016),(1985,58639802126322834567553158),(1986,1080992017096761486),(1990,2398324453952576544793),(1993,510089330454440614311525269518),(1994,986395533261389980),(1995,37782289463144991978414094),(1997,1585320401255915597),(2007,846837433184856283151939854367),(2008,1589833896957722674),(2010,37783175023969513511264278),(2012,26297162157915291007500302),(2013,26296313544650701335158813),(2014,34759827313132582266462237),(2015,34759827313132582266462234),(2016,1400667868462891030),(2017,12765664862997775466522),(2018,132503030800430),(2019,1135030811692597272),(2022,8855274888140710928435),(2023,27506272499037494252396573),(2024,864774697177841687),(2026,102815478431790),(2028,9335137994165582364860),(2030,113262583201849),(2031,1013423176392753176),(2033,1013423178808672280),(2035,120410617798810),(2037,11806790008310522642478),(2038,11806790008310522642449),(2039,1139531116006826159),(2041,113811198918791)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574920 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb9c4dd83771385 0x181c217823f11ae 0x6c68f82d71d9a 0x223c2e788bf03ce) (w 0x130c10382050402 0xa7c2e985d10c8a 0x6760ce89491b32 0x252446b842f1a61)) (q (w 0x10c411f8c5514da 0x81c1378607025a 0x3a441f882010b9e 0x175434b836f07da) (w 0x24d450e855d0ba6 0x181a096c19d026e 0x1dd43598357047e 0x6c173887b15e6))) (q (q (w 0x8042e78207117e 0xdbc096893f040a 0x15742e985d50d2e 0x24a209bc8d7143a) (w 0x15741b788bf0e0e 0x174c2ea8697143a 0x357c68f812d127e 0x8141038201026e)) (q (w 0x2e942b18934826f 0x6c48d8f311922 0x24fc2e789490c4a 0x814100888f025a) (w 0x351464f419d840e 0x10c421f81c3126a 0x23b416a84c504de 0x26145548ecd1022)))) (q (q (q (w 0x173c00d8951117e 0x21ec6cc83f107da 0x3cc42dc876f12ee 0x12341008205040e) (w 0x174c2e8819d0c8a 0x4b609b812d127e 0x283a09bc3331ec5 0x19f20cec4a90b12)) (q (w 0x21c20f3c515144e 0xef2100c96902a6 0x37dc4634205963e 0x3aac2db409b8136) (w 0x33c42342078fd2 0x22e410088ac819f 0x4b45648aba842b 0x30d40968bac84e7))) (q (q (w 0xbe609683f48523 0x28ba185c12d1415 0x4b40c04379825a 0xec60968b6e8303) (w 0x1a008c12d0021 0x4b45fc4007825a 0xf0609684488773 0x10821f5c12d1891)) (q (w 0x4b42c543ed825a 0xfce0968ae887e3 0x2cfa1fac12d1a19 0x4b44ee4405825a) (w 0x107e0968ac88837 0x352a210c12d1a71 0x4b46dd442f825a 0x10de0968772886b))))) (q (q (q (q (w 0x37f221ec12d1c95 0x4b46294447825a 0x112e0968f4a8893 0x2c9222ec12d1ea9) (w 0x4b40064461825a 0x119e0968fd8801b 0x31a2235c12d19ad 0x4b423f4477825a)) (q (w 0x120609684da88ff 0x2862242c12d1345 0x4b42d84491825a 0x125e09687d6892b) (w 0x375a24ec12d1b25 0x4b415b449f825a 0x12860968cd4856f 0x13ba253c12d1d35))) (q (q (w 0x4b417e44a9825a 0x10a6096842885fb 0xb2a255c12d1dd1 0x4b417242cb825a) (w 0x4b6096823085cb 0x2582118c113156d 0x47c60244af9472 0x4cc4308134897b)) (q (w 0x31fc56744bf88a6 0x10fc24d8769098b 0x1824346866a8993 0x114418d828f0a16) (w 0x3ec07581d1078a 0x316421f84c9085a 0xafc2a782c502fe 0x16dc42940eb8572)))) (q (q (q (w 0x27b45a38857091a 0x195417c87a50802 0x2b42ae84cf09fe 0xa541e380ea81f7) (w 0x195c55a8d610bca 0x1f2c57f865106de 0x170c3ba876b0d66 0x210c42282e70c16)) (q (w 0x2bcc09d843f0036 0x10b42ae80fb0ab6 0xb9c30585c30202 0x7444298843108a) (w 0x10fc00d860908c6 0x3ae0e180ad0026 0x1c4424686b110a5 0xfdc1918b4710ae))) (q (q (w 0x1fdc0628899066e 0x157442282e701d6 0x10fc00d8101085a 0x10d2075c0ad1086) (w 0x37bc0bb8d27085e 0x2b3a075c43f01d6 0x3ae21f80eb1342 0x1fdc42780c50fc9)) (q (w 0x2e0447c40fb9322 0x23e408f8f2082ff 0xf441e98ce4852b 0xafe29481e68573) (w 0x25845de83530775 0x1b8c389833311be 0x47c5d0875b0e5a 0x1f41988e348637)))))) (q (q (q (q (q (w 0xf162ae8c5086a7 0x25fc14f836f0595 0x2b9a1e3c333077e 0x23e2217c3d107a6) (w 0x5fa18dc8df0636 0xf3456e817f80f2 0xc6c46444c987a2 0xa52264c4c90637)) (q (w 0xb9c32a87a50eb2 0x136e00d83d107a6 0x23246f784350141 0x1d6a050c4c909b6) (w 0x47c1998f21052e 0xb1c46f824f11f2 0x284163831b0142 0xf441e78ec88143))) (q (q (w 0x69408f88f8852f 0x1b8c173835d050e 0x28444b87a70d66 0x112a0d2c01b085e) (w 0x209c27f83c10802 0x4ec09f8fe70ab2 0xa5c47e843f034a 0x1e943b1862911ea)) (q (w 0x225c1e5801b085e 0x5fc24e41a58142 0x5fe1e883cb079a 0x47c2038f331f71) (w 0x5e40bb88f90e42 0x18a447a817f0276 0x28444b83d1079a 0x20120bfc1a51192)))) (q (q (q (w 0x2f7446f83530382 0xa243ef832705ba 0x5044138b810106 0x1c4c52f854b0276) (w 0x3c843ad87550e5a 0xf441e783cd023e 0x69446480a1112e 0x28647c817f11fa)) (q (w 0x5fe0dc85231201 0x2e8408981a5900a 0x21241e883cd0a26 0x10bc3d287590142) (w 0xf1a18dc8f90036 0xf34289875b0e5a 0x7c46f88f907a2 0x69218dc31b1192))) (q (q (w 0x212447c831b0a52 0x5fc28941a58142 0xc4c3d288050eb2 0x23e40d2890f0572) (w 0x212400d83d1079a 0x3a2c42440a18142 0x182a0bfc2970a96 0xf3c0bf41a58f2e)) (q (w 0x189c44b417f87a2 0x212214bc0a1120e 0x10bc00d42b9852a 0x20fc14a431b8f4a) (w 0x5dc42488fd11f2 0x2f3c09d83cf02da 0x1e9400d865505ba 0xc6c46483d107a6))))) (q (q (q (q (w 0x346c6ea4353852e 0x26d42218c5d134a 0x1c840528de1114e 0x195416e836706a6) (w 0x2324127801b1fe6 0x1e9431288f50636 0x28448383d107a6 0x5e447e431b852e)) (q (w 0x3fcc09d87210a96 0xf3c1278bcf06a7 0xa5c18d876307a2 0x93c1a98bec8797) (w 0xf441e783cb188e 0xd4e18d8763052e 0x110c14e84270571 0x1d6414b8251014a))) (q (q (w 0x41c79042518636 0x101c56788fd02fe 0x94439040ab8156 0xa5c1a988c90156) (w 0x2ae18d87630eb2 0x4ec0b7854b11f9 0x3c84424810714aa 0xa5c1e883cf052a)) (q (w 0x2ac18d87630eb2 0x2ac31288f48157 0x11a2050c0a1120e 0x27a422440ab86ea) (w 0x9462308b1682ff 0x23a2050c0a11161 0x2c214ac945003e 0x5440d04297839a)))) (q (q (q (w 0x25d40d0429d8116 0x19ec32e8b888573 0x10b40bd431b8cfa 0x318468a43538ab2) (w 0xf2e03c88770ed2 0x321e6c1cd1011 0x93c5658d2f19be 0xf3e5ac819e849f)) (q (w 0x23621e8c5230201 0x255447788c11bba 0x2844710810087a7 0xa2414183bf0e46) (w 0x10be31c88c0884f 0x10d60d189f314e5 0x36944608427085e 0x30ec6124427876a))) (q (q (w 0x110e29285b8885f 0x112e2dc80ff147d 0x2f0a217c42f093d 0x11a64a0807512ce) (w 0x31ca24fc1cd0805 0x1e32264c3990496 0x113c02b82690d4e 0x63c34580d70042)) (q (w 0x28dc0cf8c150a92 0x1c9436c89fd0da6 0x86050856f0e46 0x2364173824d10b1) (w 0x12345a3840280af 0x1cc4cb83f7058a 0x24ac79b811f1446 0x236442c81d11282))))))) (q (q (q (q (q (q (w 0x5dc09d80571026 0x1c8c4bf40d782de 0x64c055818f8e2e 0x5bc42c80d711de) (w 0x23641738165106e 0x2ef206bc8c102ee 0x24ac173811f1d6a 0x4ec06b807d1182)) (q (w 0x5dc46c816f10b2 0x3b540c940d78036 0x230447783d30e0e 0x9a657987750e5a) (w 0x19ea162c7890be9 0x157413443d39312 0x6dc0dc89410aae 0x25042ae8f7289b7))) (q (q (w 0xd7c4aa80310aae 0x136c42c8cf9010a 0x1fbc48e88d9106e 0xaac1578ea089b7) (w 0xddc4ec8ce30252 0x23bc4a0811f010a 0x70c0e2885912aa 0x1fbc26d81ad1daa)) (q (w 0x236406b8947110a 0x4a605088c1123a 0x25042ae81cd04d1 0x35c09481cf0aae) (w 0xbcc17b80ef05ba 0xc44a041299256 0x27b43d785bb1e1e 0xc8c23887111422)))) (q (q (q (w 0x155c2ae83371132 0x204c495891d11b2 0xb7406b88c100ea 0x4a4495801b01de) (w 0x4a607780d71fce 0x3a8a038c0d700e1 0xbc46138ed11bde 0x86441b426981ae)) (q (w 0x23bc4aa88c10aba 0x6c7518bed032a 0x4a4038826915e2 0x1c1a134c0d701de) (w 0x23bc7518bed06de 0x9a4018801f1282 0x1c44608af10aba 0x24ac09480d701de))) (q (q (w 0x4a6314810880e3 0x1f4428d84a71e6d 0x4c26784df0a9a 0x118479b42699256) (w 0x6042db894085e7 0xbcc28942f7891a 0xbdc24183f70802 0x156426784df0aba)) (q (w 0x24ac06b80130ab6 0xbce21f89ed0eb2 0x4c20082f7168d 0xdfc3598f2e85ef) (w 0x118c4aa87a70c12 0xbe41bc8655106e 0x3bfc17b85c30892 0x157400d88d90016))))) (q (q (q (q (w 0x35c2a684df099e 0x170c7d842f78026 0x3f9c77f84cf05ee 0xb9c06b800b1cd6) (w 0xfb217bc01b11b2 0x3cdc2dc43ed8a9a 0x12340c0876b1282 0x10041348489144a)) (q (w 0x137c21c82f91182 0x1e40748a5510b2 0xfb42ac80d70026 0xfb606b801300f2) (w 0x9a424181811e6d 0x2e5436e83f7143e 0x230408f8cbd1702 0x4c52a885907da))) (q (q (w 0x137c07484cf01ae 0x2bc24e41819256 0x35c0058013000a 0xbcc39542698302) (w 0x2d941b78181040a 0x11a2179c0ef04d2 0xbcc47781b7037e 0x24ac06b8269087e)) (q (w 0x127463b8b4684d3 0x2922179c4cf0026 0xbcc42c43ed813a 0x35c009848507da) (w 0x230449584df01d2 0x60417b40e984d2 0x35c7f388c101d2 0x247406b812881d3)))) (q (q (q (w 0x23ba038c07101d2 0x1b6c38c80ab03a2 0x71442c883716f6 0x2bf2055c07111b2) (w 0x72447787ef010a 0x2304173891d0396 0x60467c80568303 0xb9c08f80ab1026)) (q (w 0x1c446c80e91182 0x15e49588590036 0x11c42398e7d0a2d 0x3cdc055c11f0896) (w 0x25044958859123a 0x155a02bc0e900ae 0x145c26784710146 0x15c46040a38a2a))) (q (q (w 0x2840208e8e80af 0x60603a892a8083 0x102c18d81b312cd 0x3e0423583bb04be) (w 0x4c47d89550b4e 0x1ebc02b80d7110a 0x2844391879d106e 0x6c09781811be2)) (q (w 0x1c446c88c10662 0x8b6116879c825f 0x16dc0a285210aed 0x1c5c4f68aff0b72) (w 0x8b4391872b0242 0x25042018da50f3a 0x6e441b81931256 0x4bc40981b5035a)))))) (q (q (q (q (q (w 0x251c44280cb1182 0x3a400d807111b2 0x4be05088ef00ae 0x25044b380a31255) (w 0x1d6448e80d7037e 0x6046f8871113da 0x204c19b807111b2 0x6c02b80e9025e)) (q (w 0x15c09781b71182 0x25044d38af280af 0x24ac02b81b9035a 0x28e0dc894080e3) (w 0x6c45181b91e6d 0x24dc038876b144a 0x332a038c92b00ae 0x6b44a089a71e6e))) (q (q (w 0x24ac23688850372 0x6c0508057126e 0x13d44d540d79d46 0x51c23a84330d52) (w 0x27f426a8a650a8a 0x16dc3b5801b144a 0x20dc4a08403134e 0x6d448e81ad0372)) (q (w 0x1c409080d714aa 0x251c44280cb1256 0x23040928057126e 0x269c05140718142) (w 0x28e038815b00ae 0x3bac47781930e0d 0x56c49588c1000a 0x1c405181b91282)))) (q (q (q (w 0x1d43f24071836e 0x16b440981af0806 0xd441df40a39256 0x1d6c198872d0d9e) (w 0x6c445187e511de 0x24dc52a81071182 0x56c038881300ae 0x1d6c39687b48197)) (q (w 0x128c18b8737194a 0x23bc15483c30142 0x1f4665855f05ea 0x251c44287ef0196) (w 0x259426a88130332 0x6c051846d1256 0x28402b893700e2 0xcc454340a3835e))) (q (q (w 0x28c0d989408197 0x35e4b380f48147 0x6c4958071037a 0x24aa074c0a300ae) (w 0x35e038805701ae 0x23ba097c3310459 0x51e460812f037e 0x6c05181bf01ad)) (q (w 0x32c6f387228303 0xb7420840cb80fa 0x35340948fed0b86 0xcc40058013123a) (w 0x23640c088ef0196 0x230403a8837028e 0x3a43f780a301ae 0x1c4409801b1256))))) (q (q (q (q (w 0xd92094c057126e 0x2b40738065048e 0x32c13d812914aa 0x51c46c818111de) (w 0x1c440988c100ea 0x20dc02b89371256 0x28c07480d70fde 0x44c0a340cb8036)) (q (w 0x32c77588d91182 0x24ac051883701ae 0x6c0388813000a 0x25fc4ae8cbc80e3) (w 0x32e3d08ce08147 0x35e0b1839d17d9 0x3a646c86d11821 0x72c47783311f69))) (q (q (w 0x216400d88c11c1e 0x204c02b893700e2 0x2552094c92b038a 0x1f4074812901ae) (w 0x23bc3f783311c62 0x204c70781cb0392 0x15c00d88c1038a 0x1cca06bc07110b2)) (q (w 0x122c057827b08ea 0x170439c891d096e 0x146c1fb840f08ea 0x15742b4856d0862) (w 0x29947e188a30a32 0x251c005800509aa 0x1b6c52f8837126e 0x3acc0cf86dd143e)))) (q (q (q (w 0x1c442c805701ae 0x74440940d78142 0x35e06b892a8253 0x216406b811f1255) (w 0x11f206bc8c100e2 0x35c00d4147823e 0x23046d2814681af 0x28428f414791de)) (q (w 0x64e05086a68303 0x21ca12fc0a10d51 0x2841f042698142 0xbd6050873885e7) (w 0x1cea17bc0a11479 0x28434f43178142 0xd9605086a286a3 0x31e21e1c0a11995))) (q (q (w 0x28467943e18142 0x104605084fc87db 0x390a219c0a11c7d 0x28412044398142) (w 0x112e05085728483 0x1152231c0a116ad 0x28406c44558142 0x11a60508aa081b3)) (q (w 0x24a235c0a109e9 0x28402f40938142 0x9ae050826a80bf 0x132050c0a1097d) (w 0x61c69d4475869e 0x12160cc8e00830f 0x2492251c2030991 0x29426240dd81ba)))))))) (q (q (q (q (q (q (q (w 0x28845de40a58882 0x15e464144a7823e 0x11040058cf0897f 0x13261748326898b) (w 0x1acc57f8e610261 0x304c42941318f4e 0x133c1f98bdb10ba 0x183424b81310caa)) (q (w 0xb9c24a86090b86 0x4ec052807d001e 0x121c246895b00ce 0x206403084411086) (w 0x5e40b9884502d2 0x13140b9885b098a 0x251417387668263 0x1574628883111a6))) (q (q (w 0x133c1f9899b17b6 0x5a409d811f094e 0x122c1fb895b02f2 0x6c0988487091a) (w 0x19c30484970202 0x3c26280610882 0x1f401d8c7a8263 0x23142488c7a892b)) (q (w 0x22b424a88bb1826 0x182430681311042 0x1840bc8487091a 0x1f4262806702d2) (w 0x19e0078441014a 0x7b40338e6b1e19 0xbda052c42d00ce 0xc8c55382e906a2)))) (q (q (q (w 0x5a619986728263 0x110605a8d951525 0xd62243c4c709c5 0xef202cc35700b2) (w 0x434074431f863e 0x312c02640e98662 0x236424bc2e7092b 0x158423444c58da2)) (q (w 0x16d42dc84170032 0x1b344f681350266 0xc8c5c980530e22 0x28218ec10d063a) (w 0x16d42dc801902a2 0x27b409a819f137e 0x6608686cd0dc2 0x5442b0864d1705))) (q (q (w 0x1c141a882f305de 0x13ec07c86c10d86 0x4cc20e801d01a2 0x36200ec2ff026a) (w 0x8c2b084150262 0x26fc2da85b902a2 0x1b3c36c8775033e 0xc9417f801d0d92)) (q (w 0x1edc3888aa90cfa 0x14bc086831d0032 0x7619b88088033 0x2eac050c43f0149) (w 0x3b4c26a8b4e81a3 0x17aa06cc5c30036 0x11e406140f99f0a 0x6c2e1811f01b2))))) (q (q (q (q (w 0x3666e2826e8187 0x41c08f81ab1095 0x324c58788fe8263 0x4ec1b782cb1222) (w 0x1e841ae83571e56 0x4d6173870d0e32 0x220c4ea89ed19fd 0x6d4795871d035a)) (q (w 0x212c403835d0372 0x4c408f81130276 0x82c1468135064e 0xb9c1eb81ed047e) (w 0x1812098c1e90c96 0x3e42f5829b0c7e 0x4c41eb83d507c6 0x219400d81e903da))) (q (q (w 0x6dc14b40f990d2 0x4c619b8ae5100e 0xddc40382bb11c1 0x37c454e811306de) (w 0x3d7432c81350262 0x17e431e891104de 0x181430685ed13aa 0x3ca2098c1ed07ae)) (q (w 0xd7209ac11f0936 0x25443f81530fc2 0x27c241849b099a 0x4d430286231e56) (w 0x7b43bc85fb03fa 0xf941eb83d507c6 0x4c403c886905ce 0x3e4149828f0bd6)))) (q (q (q (w 0x21a41ea81ed047e 0x7b4437804d03d2 0x7a445981e907ae 0x275477740958036) (w 0xf5c0f68a6100fa 0x267207cc1e9012a 0x1b6c51b86850c1a 0x6c4f18bbd0cb2)) (q (w 0x2c3c507813b0aba 0x1da407c891110ca 0xf5c1ec809519b6 0x148c3ab409583d2) (w 0x158c00d89e3023e 0x25443f88651106 0x201a098c0f91222 0x21fc26a831303a2))) (q (q (w 0x219407c891113c6 0x7143bd413583d2 0x201c09a886d140a 0x278c26a86590626) (w 0x21fc07c891103d2 0x6c4328131012a 0x28dc60586848263 0x6e4403413587ae)) (q (w 0x278c43f84d50626 0x2eea137c8651222 0x1db42d98363091a 0x220c2b18523026a) (w 0x7b44f1865904de 0x4c4425891110fe 0x3e40f480950036 0x3e60ce8b0e812b)))))) (q (q (q (q (q (w 0x4c650785931f29 0x4d658a86251b91 0x9320cecfcd1181 0x63c57f424d85ce) (w 0x17e120805e831f 0x1b844f6829d1732 0x9be2b1888d129e 0xa3677b82b11001)) (q (w 0xbdc23982410345 0x1b844f68f9b0b6e 0xefc5c486788483 0xa5e120872b0f6e) (w 0x15742b18c2511b9 0xe9c1f582388563 0x239c0a988c68577 0x23c1b2812285df))) (q (q (w 0x48e14e89b312d2 0x641d8001106d 0xbde22b83350ca1 0x1f217fcf5300f9) (w 0xb2403e431d813e 0x189406b8f2a866b 0xf56355867886c7 0x16bc24483f710f1)) (q (w 0x9406d43d9891a 0x21e43e885b9081a 0x312c6818053023e 0x258438889ed0eb2) (w 0x10342dc405385ce 0x15d421c846b0a2e 0x10764f68442882f 0x290a22bc7130645)))) (q (q (q (w 0x62c57f44698f0e 0x1b3438c81330312 0x4ce6f887110e1a 0x87435286f105d9) (w 0x62e17383268313 0x239c49d8bc91261 0x2fec03e446b905e 0x91e123807c8937)) (q (w 0x131e4d68e031925 0x1df21e7c257079d 0x33c47444db85ea 0x8544338018819f) (w 0x79c2a181530b92 0x13543ab87c104c2 0x110c22980528033 0x37c438889ed07ba))) (q (q (w 0x21f449988b911a2 0x1e8c45140198032 0xb2c1cf853c80a7 0x107438842159db6) (w 0x10764488df108e2 0x2244173847916b9 0x1d6c14a83b68887 0xede4988dab1f6a)) (q (w 0x982127c24f00f9 0x22e442188ad1e72 0x158c1e144dd8412 0x3fc65581a289c3) (w 0x5a428a40ff9dae 0x5a64bb86ad143e 0x138e395848d1879 0x13964688e0911b9))))) (q (q (q (q (w 0x234a25dc4bb1085 0x353c03e44e789ca 0x13b60c986f489d7 0x70441044ef8422) (w 0x13de09d8b7689eb 0xd440fa83730351 0x2fc40d1811d0326 0x53c3ba872d0dc6)) (q (w 0x12645bc85b90296 0x218c45e806d0fb2 0x3fc46641f5916a 0x3fa27cc11f119e) (w 0x233c27340ff823e 0x13842ae85da89cf 0x148c45c88630786 0x287c0b488e489f7))) (q (q (w 0x37741e3893a89fb 0x12b427e88e70e4e 0x24da23ac475023e 0x30942a744ff826e) (w 0xf5c04a860a8a07 0x47c0c540958026 0x25600480948317 0x23344678c4311b9)) (q (w 0x21aa1ebc04d11a2 0x1964270831906ee 0x2ec442c43198a46 0x12b2282c84715c6) (w 0xd9472a451f823e 0x22e46a888208a4b 0x11e44e0452f8412 0x1d643b188930a5e)))) (q (q (q (w 0x193c3d387a50dc6 0x2082297c4d50cb2 0x15bc78c81810a3e 0x1c5453241818ad6) (w 0x171c2e2877d0302 0x60629784850136 0x18ec0c782091041 0x70c410452f86ee)) (q (w 0x20bc19984bc8a6f 0xb3c45644bd9172 0x22b451881f4859f 0x2520fac04d115e) (w 0x30c204ac3db001e 0x1f64022c499008a 0x14ee5148cbc87b7 0xb5a2a0c375031d))) (q (q (w 0x358421b8b0d03fe 0x10de30a8c8d0596 0x150e3388af51b89 0x151e6f98615085e) (w 0x55c14e852b0481 0xac436c89ed0b6a 0xf1c35d87230e56 0x18a403e826d1d62)) (q (w 0xa5a0abc86711aa 0xe140a8852d0a56 0x320c23787b30702 0x55c46e86590ac6) (w 0x219c46388ad0b3e 0x55e31688d311aa 0x30942a1826d1d9d 0x1854237855d0aca))))))) (q (q (q (q (q (q (w 0x22ec061804c8483 0x11b42178eb10482 0x55c0a9862900fa 0xefc0c48ce68187) (w 0xdc4137872b0e22 0xccc0c78b9306e6 0x22344a788c505ce 0x54c314846f0ac6)) (q (w 0x9061bb818e8313 0x54c0c489451176 0x9be2b1846e8313 0x30c0c488e911e6) (w 0x30c2061c15702a6 0x55e39187db0db2 0x37140c4c4771849 0xa5e2178eb104da))) (q (q (w 0x19e433d87831c5d 0xaac15789770d6e 0x2bf453986dd05c2 0x7243ed80851862) (w 0x18b40e288011c1e 0x86214ec86711aa 0x196414e88231e32 0x22b42cf829711ba)) (q (w 0x1f423688cb118e 0xa5a14ec0c30c52 0x1f42368615133a 0x1b8c09142b18c52) (w 0x14bc6d184d90f92 0x218c46288210302 0x54c1a083330412 0x20840108f968247)))) (q (q (q (w 0x63c1dd8863118a 0x2e4a010c1530136 0x8410482e701e6 0x860a9862d0246) (w 0x3ce40181c51049 0x22bc479824d1cd2 0xa740a982b10042 0x13e402640218186)) (q (w 0x8400d40c391a6 0x22ec13788c48043 0x34dc1a08a788247 0x3af46f84181901a) (w 0xf1c137c7231422 0x9aa14ec8b90666 0x28dc0c383e10872 0x46c0c7841909e2))) (q (q (w 0xb645b18c830e4a 0x19646ee88fb06ee 0x22e4199829d1276 0x6c468893310fa) (w 0x22d2010c02111ce 0x24820c3c8e3078e 0x238c46688b51bba 0xa7c3dd87a6853b)) (q (w 0x195c1b78df30c9e 0x1874570869b0a86 0x234c46783c30aba 0x170c30a8867118e) (w 0x9fa158c04d09aa 0x54c4d987bd1682 0x142c4b785a284ff 0x10dc6b0869b0f9e))))) (q (q (q (q (w 0x20c585836f06ea 0x9fc03c8283050e 0x54c03e8615133a 0x287c731848284ff) (w 0x2ddc36e8431091a 0x13540a989b31e8e 0x22d47ee84968683 0x840cc88cd1b36)) (q (w 0xebc0e28e148703 0x1c9c0b486d9119e 0x22b41e3811f0e46 0x20821ddc04d118e) (w 0x14d429e855d18ea 0x22ec51884fb0786 0x171402e81e305ce 0x9ec75886eb0e86))) (q (q (w 0x11d20f1c4d50c5a 0x9fc45788e90a46 0x2c5a0f1c4d503c6 0x166458383b90616) (w 0x1341dd81e3096a 0xe040108615133a 0xb9c1998cf483c7 0x122213fca310a46)) (q (w 0xdcc4be43818846 0xd440c981a917e2 0x1f643ba807b0e5a 0xe0424684b919a2) (w 0x45c08e834100f2 0x12b445d88bd10c6 0x54c0cc827f0a3e 0x148c28f41a989aa)))) (q (q (q (w 0xddc0c788b48777 0x238c4668d9b1242 0x71427344238332 0x47c50288011046) (w 0x196402684d51cde 0x78c46388ad11ba 0xb9c1998c4a885f 0x54c0d4852f118a)) (q (w 0x131c47941a989aa 0x10bc02681a9115e 0x6a601081e30846 0x78e7ae84b91e59) (w 0x19da0d4c1a90035 0xa7c2f68c6f12f2 0x108e32c86490c8a 0x25dc6378b710ced))) (q (q (w 0x1a1c3e487c50e5a 0x19641bb84230c1a 0x334420a831a8847 0x21f4498824903ca) (w 0x141c406442f8666 0xdcc21784b5038a 0x1c8c3d7897f077e 0x25843888a1113da)) (q (w 0x2454316804d097a 0xb9c47383330042 0x6c0d488d11172 0x18542a1806a8043) (w 0x14b415789928353 0x3d0c0428b790572 0xdc4237855f0ac2 0x63c40989af06e6)))))) (q (q (q (q (q (w 0x54c4608da501d2 0x17a217c6250042 0xacc15c8e8d00f6 0x3a1c29681c10fc6) (w 0x63c5d88b931012 0x22d47ee82e7049a 0x10bc48e891910ea 0x33ec0108d6b02a6)) (q (w 0x17e0108f770042 0x63c40981c5135d 0x35ac0a988c101d2 0x3a6312802100be) (w 0x63c1268fdf1d0d 0x35ac0a980e9116a 0x847bb805f0042 0x3a6291804c80bf))) (q (q (w 0x844608da50989 0x167c5d888d2885f 0x27f44fd4475919e 0x1fc03d81170ac2) (w 0xd0425683c30ed6 0x12940268a3119a2 0xccc51c818510c6 0xd0623a815308da)) (q (w 0x1fa424bc1370099 0x26c445d44a58fb2 0x25a4026827f023e 0x1c8c39586d913da) (w 0xd0425282b3077e 0xd0623a81530332 0x28c426a853509e9 0xccc70e8a39009a)))) (q (q (q (w 0x147c5d888ba894b 0xd04252804d04fe 0x664217847502a6 0x125c45c427f80be) (w 0x8413f89371262 0xac293852484ff 0x1f440a8814d0a32 0x13545de811f1c42)) (q (w 0x1b645088a25009a 0x11b415983bf0e46 0x724242434190ce 0xfdc02684d5094e) (w 0x1f6c25b809f0912 0x167c313807d0682 0x17c13f842f115a 0x15b408b8b868683))) (q (q (w 0x27f402889691f86 0x1ec39187250db2 0xdd45b48bd300fe 0x8241598821009a) (w 0x11b4199818510c6 0x2e1a0c2c62702a6 0x27f40288fc30ada 0x1ec3918725022e)) (q (w 0x2da41df847d00fe 0x1f6441082b306ea 0x3efc0a988630412 0x11b43138185009a) (w 0x73c6b9405182a6 0xfdc26a8381094e 0x1f404f89b7009a 0x54c02884b70c4e))))) (q (q (q (q (w 0x9fc02f842f0682 0xacc13783be80a3 0x12f202fc8b9126e 0x17c3f3804d0392) (w 0x14446888b90666 0x132010c02104fe 0x19d406540518776 0x147c4d68c4b0db6)) (q (w 0x22bc02fc2e7009a 0x8446382ef11ce 0x11d446c40218036 0x123c2ba85b680f7) (w 0x2e641f0843880ff 0x16dc3e987eb033e 0x23c04286d913da 0x2764391872b08e6))) (q (q (w 0x159a04fc37718de 0x185416685930996 0x1df401381928197 0x193c1aa85c50516) (w 0x52c2ab84cf0ca6 0x6844ec813b029e 0x1c8c3e586ff0db2 0x17144c14117877a)) (q (w 0x1dfc3a88417030b 0xa1c1ad819b07c2 0x15742b88117011a 0x1f2c51b89ed0d12) (w 0x1c943958717144a 0xddc29f83bd0e46 0x1a2463e86ee822f 0x1b6451b87230d0e)))) (q (q (q (w 0x10cc3c3426f8db6 0x30c456427f8bea 0x365c4f883c68187 0x1a6c2ae85931042) (w 0xa1e30a836f06ea 0x365c58382bb0fd9 0x132177c48d0932 0x4c477082ef19a2)) (q (w 0x66c19142ef8332 0x1b41738333031e 0xd0608d81928647 0x53c43a8733116a) (w 0x27640d082ef01a6 0x1b6450889ed0646 0xa1c1de87230e56 0x3092143c6150c5a))) (q (q (w 0x38440428ed90b26 0xaf414389170fd2 0x30c0cc827b1d62 0xea430a8ad1053e) (w 0x282441542878042 0xe0c314855d122e 0xb34065848d0996 0x2b4414f828700fa)) (q (w 0x30c01083a90c2a 0x2f422d85b68197 0xf8435e89ed062e 0x1ca4395852d0a56) (w 0x29cc1df84410236 0x1fcc6ca83330572 0xa1e462888d129e 0x1d3c134877d0309))))))))) (q (q (q (q (q (q (q (q (w 0xbcc18b82f503de 0x53c2b885cb0822 0x2c64343807f1732 0x1f2c51b89ed0342) (w 0x1c8c392872b0db2 0xa1c1bb865918de 0x9040cd809e83df 0x6640f7806d1ae2)) (q (w 0x7be0a58340813f 0xddc399871700b2 0x1c8c173824111f6 0xa7445a8fdd1242) (w 0x8429f809f10ea 0x9140c986fa813f 0x15454a82ec848b 0x340c02640558dea))) (q (q (w 0x9a646282e70666 0x7d4518833b14f1 0x1520fac0c306ee 0x10640f082570866) (w 0x29e464185c9044a 0xb9c19982d9138a 0x9a41bb865903ea 0x30c065862d013e)) (q (w 0x9040cd88fa813f 0x27c0368d710666 0x27e06180cb0332 0x23ec399814f03dd) (w 0x22d47ee89210482 0x30c316809f10ea 0x28dc135409f8196 0x66e39284f10832)))) (q (q (q (w 0xd7c53c8c8305b2 0xddc32c82e71bba 0x251445d8a39010a 0x7be49e89170fd2) (w 0x2c5449082a5022d 0x18a448c88750fc6 0x30c06581ef013e 0x1aea04fc0210a7e)) (q (w 0xde461282d31be6 0x232c30a826d0e62 0x14b4112827e8197 0x196453c8c8305b2) (w 0x14f42eb8d2c822f 0x1f41648eb11a7a 0x4ec0c788b50c52 0x1a6c280836f0aae))) (q (q (w 0xde417c8ae1184a 0x4c41d486150e62 0xfec23d41ef8332 0x64c219808f0926) (w 0x10c432a85c50efa 0x15742ab8559099e 0x974249841083eb 0x1a244fb85b709e6)) (q (w 0xd5c03f81f5141a 0x1d243e58a3713da 0x4ec0a7814b0e2e 0xc7c39187250e56) (w 0x7d61bb82e718de 0x148c3be874f0309 0x15c4182843305e6 0x27b458c807f1732))))) (q (q (q (q (w 0x1cac3e58a3712ee 0x22f439187250e4e 0xc14579407f8cb2 0x25dc5cc804d1462) (w 0x1a1c3e387c513da 0x31b41118c9b04c6 0x196403f8c7d18de 0x22f443188c506ee)) (q (w 0x2584026407f8a7e 0x6161df87231422 0x3862111c33305ce 0x1ebc5cc831b0382) (w 0x339c3888a1113da 0xdcc1b88c9b043a 0x223419980b50c5a 0x70609f883b129e))) (q (q (w 0x87412b819300a9 0x26e46f88357004e 0x25fc3918a110e2e 0xb9c0a7814b0382) (w 0x1564a7888d0666 0x6846c2808b0489 0x1c4438686e10e32 0x46c64d821d19ce)) (q (w 0x2e4c1b98371022a 0x253c1118055031e 0xb9c05a862d111a 0x97c21c40558666) (w 0x78408d852d0b92 0xb64641814f0296 0x9044e288fb14f2 0xccc02a83770cb2)))) (q (q (q (w 0x7bc314807f05ce 0x18b404f80b50186 0x15d406d40558042 0x53c08d8abd0a5a) (w 0x23ec3e58a791906 0x1c8c17383770482 0x22d47ee8b151242 0x15448c8875053a)) (q (w 0x8404f80c303de 0x320c09f819a80ab 0x9046ee8a7905b2 0x22ec51c83770cb2) (w 0x7bc02a893d128a 0x8429f809f0186 0x391a03fcd6b00ab 0x1e9c38989b91d2e))) (q (q (w 0x1dfc37a85c50caa 0x1de400b83e10326 0x3b542c98d59099e 0x4ec0a7814b19f2) (w 0x22e02b88850332 0x23046d28185092a 0x1543128021033a 0x125c45a409f80fe)) (q (w 0x27e02a809f123a 0x25540fa8377022d 0x22144a388c11b4a 0x1fc02a80210c4a) (w 0x18bc4eb40c3813e 0xddc14e82df0e4a 0x30c48e8b151242 0x33ec03f8055013e)))))) (q (q (q (q (q (w 0x13da02ac01b00aa 0x1fe7ad8079091a 0x5a45e186dd17ed 0x233c456804d023e) (w 0xde4068409f887e 0x4ec62540c38922 0x231422482e70666 0x231208bc3770136)) (q (w 0x46e29182eb0e0e 0x4c41bc4117822e 0x334c052855d022e 0x10fc4f48199009a) (w 0x29403f85588263 0x45c291855d01a2 0x4c40f180c3009a 0x10fc4f48199013e))) (q (q (w 0x23ea03fc0550042 0x1344a2809f823e 0x240c45d8a390186 0x10fc4f4807f11a6) (w 0x5a203fc02100aa 0x1e454b4117823e 0x208477088b306f2 0x23045d288c50b26)) (q (w 0x1dbc3718117115a 0x1342918af30eea 0x189c21341318aba 0x676669807d0337) (w 0x4c621f8131014a 0x3eec47d8a071061 0x334c052804d023e 0x28e4173862700fa)))) (q (q (q (w 0x4c446989411176 0x8402a843f00fe 0x148c07f40558036 0x238c47488af009a) (w 0x2ea45cb407f80aa 0x47c5e1813b132e 0x23a4457804d0a46 0x8403f843f00aa)) (q (w 0x20ec09f818e80ab 0x28dc58c88dd118a 0x108414f83bd0e4a 0x16242c385f70136) (w 0x1fe2ae84610b06 0x149c2be80db1865 0x4f404784790e46 0x25fc23e8a791906))) (q (q (w 0x235404d88230146 0x237432c811f10ce 0xc4c36e8a12811f 0x7141d78801022e) (w 0x55a047c8dd011e 0x47c04783c70196 0x13446688ad0b3e 0x1540cc80f900fe)) (q (w 0x394024408f8042 0xff462c86470696 0x64459781d50756 0x140428684c30aae) (w 0x2b84612869b0b82 0x3e430a84ab0706 0x280404f883a8093 0xabc13740cb9042))))) (q (q (q (q (w 0x1f640d08b690556 0x170432c84c300da 0x63c4318155118a 0x18b404d80cb027e) (w 0x248423c83388197 0x383c17388fb1a06 0x32c0e282091c4e 0x13403f808f0092)) (q (w 0x664010805501f2 0x4fc0c787ac80ff 0x3de2047c0010136 0x22c0c240cb91f6) (w 0xccc1738c4b0c4a 0x1fc0268d6b0f5a 0xacc3f1408b8042 0x284439183bf0392))) (q (q (w 0x47c7de8df11056 0x22c48e88b51fba 0x15403f804d1ad6 0x47c19980ca8117) (w 0x2482047c08f0412 0x23c45a8fdd013e 0x1fc0268d6b0116 0x94203fc01b00aa)) (q (w 0x106c658408b93d2 0x12d40ce408f88c2 0x10fc04780d1014a 0x8402a80f900fe) (w 0x1d9c412407f8332 0x14fc2c489cb013f 0x14a422140cb8b5a 0x22bc08f88031c4e)))) (q (q (q (w 0x71404f88f281b7 0xb9c06581990092 0x36c4ef88c7115e 0x84457804d023e) (w 0x1fc47188c700aa 0x34c447740498036 0x10b44368bb319a6 0x12421f8067011e)) (q (w 0x66402a80f900fe 0x3ac470840218042 0x120a024cc250ce2 0x11a202ac4010966) (w 0x334433b84150866 0x1fe29187750f72 0x2bcc1bd86ab0895 0x103438c876b15fe))) (q (q (w 0x2e5c4cb86db0db2 0x148c09f8fbd16f6 0xec409c409f823e 0x2862c480a08197) (w 0x115206dc0f70845 0x3962db85b50826 0x33442ae848d01a1 0x4ec5e140f795e6)) (q (w 0xf8418b4117833e 0x4f60e584848263 0x55e10f81df09dd 0xc9a0c2c1cb19ed) (w 0xb9c6f8814b02ae 0x45e4c3811682af 0x3b840c8c5370189 0x32920cec1990346))))))) (q (q (q (q (q (q (w 0x3f9c3a0840b099e 0x4ec1f088210892 0x68c0d08ee1023a 0x1dd43b586e3144a) (w 0x134236843f01ee 0x4762d68a3110c6 0x20841f98d9f1189 0x101c183817b01da)) (q (w 0x10fc567849d152e 0x22cc518811d00f2 0x3b62d680670332 0xac22982f51621) (w 0x16e42da84d1081a 0x4765ca8eb90a2e 0x5ee5ca8f350b69 0x195409d84cf1fcd))) (q (q (w 0xbf414285c306ba 0x1dac07b419f80fa 0x3b40268cbd0db2 0x4ec1e280a48383) (w 0x35b424e8407091a 0x1e4325843f159e 0x134076811f0382 0x10fc047899a81db)) (q (w 0x1b7450f8515099e 0x3146b9882116f6 0x22cc45d81d104f2 0xdec35b41c18332) (w 0x5943798aff1062 0xac2ad82110276 0x47c5ca8517099e 0x77c50f86db0e32)))) (q (q (q (w 0x1b74356818b043e 0x24f41738d03197a 0x170c0d2855a82cb 0x10fc3298651099e) (w 0x220c33a8164834b 0xb9c681830300ce 0x59407c808e82cb 0x9ec66980a5034a)) (q (w 0x1e84356818b033e 0x32f436d86dd0e32 0x3e621f82e70332 0x251441887191e4d) (w 0x23c1bc83c10db6 0x101c09d80a5177a 0x192c567849d152e 0xb9c21f80f900f2))) (q (q (w 0x6c02680ed0382 0x3dc291811681db 0x72c1a940f9887e 0x10fc07c88d3011e) (w 0x47c46580670332 0x3b6076804d115a 0x45e19b81d113a5 0x1034229813106b9)) (q (w 0x16e45798285041e 0x287c3b5818b0a2e 0x1b6426887190d5a 0x32f45ca86db0dba) (w 0x4c629182e7023e 0x1c4437087591f5d 0xb5426083270782 0x20ac09880870512))))) (q (q (q (q (w 0x27c08f82e70a46 0x246447b8875116a 0x27e0cc86291d2e 0x20843ec813f16f1) (w 0x20820b2c1c3039a 0x8547ba88c51b3e 0x3dec53b84091782 0x594062804507b6)) (q (w 0x22d45188cfd058e 0x472022c5ad0332 0x287c3b5818b043e 0x1b7436c89770d5a) (w 0xb9c08f8cbd16ba 0x24c5fa8710823b 0x24e0a5814f02ae 0x8c0128fc1064d))) (q (q (w 0x265c24f88088047 0x21d448e8093049a 0x8c2d681990156 0x9608f82e7023a) (w 0x4ec2ef8e531785 0xb1c039829b0532 0x47403c8025023e 0x148c076809f00fa)) (q (w 0x3b404f807d008a 0x233c07f4025809a 0x16b401288cd115a 0xf3a012c04d01da) (w 0x11c402082b506f6 0x2e54511834309ae 0x35cc09f86290c4a 0x2e40e880c50ffe)))) (q (q (q (w 0x1b7c38c86cb0d7a 0x67409f86db0dba 0x82403687d91042 0x22f443188bb03a6) (w 0x1340cc83b5116a 0x20240c2824c8083 0x664314891703a2 0xc0412c86b6808b)) (q (w 0xd940a7805906ba 0xac10f82110de6 0x3ae40c5851703be 0x1c644bb86ad143e) (w 0x2d7436d86dd09ae 0xb9c08f8cbd172a 0x155c2c48cf68057 0x1f4428b84cf08f2))) (q (q (w 0x53c0ab87110eb2 0xb9c01181990276 0x74400e409f823e 0x27c5118b9308f2) (w 0x27e01582e7023e 0x22643f481cd101d 0x27c48b8479010a 0x4a2015c0450056)) (q (w 0x14a47f1409f8a52 0x27e67d809f0c4a 0x3c52055cedf1aed 0x3d9c08b8d03010a) (w 0x4fc05581d303a2 0xac04f82c700e6 0x47c173804500fa 0x2cca015c04d0082)))))) (q (q (q (q (q (w 0x2d7436e864d12ee 0xcdc08f8cbd172a 0x1f6c2ef80b68083 0x10403c80850536) (w 0xb1c0e883af1002 0x189431488d900fa 0xac46688ad11a6 0x9602680ed004a)) (q (w 0x28dc1be8f130d0d 0x2d7436d86ab0e32 0x1e8462d402b8346 0x68c01586db0efe) (w 0x9400d402b85ce 0x11629a8190804b 0x28c445c84d5095a 0x24da04fc5ad0332))) (q (q (w 0x24c5de40ab8776 0x1e4011887d006e 0x47c236811d0a3e 0x2ac313852305ce) (w 0x8e012804d013e 0x71c51286610fb5 0x13416784d50fa2 0x22b446885ad0332)) (q (w 0x9401188cf11b2 0x112011c01b0b5a 0x28c445c84bb09aa 0x1342d68199115a) (w 0x203419b8018806f 0x12140a985230386 0x47c2d682c700e6 0x12241fb85088033)))) (q (q (q (w 0x1f9c38884b90eb2 0x1e41448083064e 0x147c43e89330262 0x148c173811f0332) (w 0x8c01b801900fa 0x8e2022c04d004a 0x3a4c24486bb0802 0x1e43b585b9091a)) (q (w 0x9b45ca8a250aba 0x13544518757074a 0x234446782cf09ca 0xdc08f80451196) (w 0x16b40128199009a 0x3d8455440238046 0x6a01bc659066e 0x3ad468840238046))) (q (q (w 0x6643148d9b119a 0x22d40288914808b 0x9403e8629119a 0x151c41040518046) (w 0xb1c091855d0aca 0x33f445c8ead08de 0x132049c5ad116a 0x3ddc02880930a3e)) (q (w 0x35ac07480250046 0x64026409f8046 0x27c01280230126 0xfac2a3401980a2) (w 0x16b41eb82cf1932 0x27c16380191196 0x8c012819900a2 0x93409440198036))))) (q (q (q (q (w 0x250446086d111b2 0x1f43138019004a 0x7445ff87fe8047 0x3ab458b804d0aba) (w 0x1460aa88bb1172 0x24c43b381cb105d 0x2512049c2e71276 0x2c5c57f8ce10d02)) (q (w 0x1b6c2ae87190f42 0x147c4d6875f0a36 0x47c049815309aa 0x19447018d648127) (w 0x1a5c165865705aa 0x3bcc03585c31dc6 0x1f408f80930c2a 0x64011805105ce))) (q (q (w 0x30e2049c04d004a 0xc4c40081c5039e 0x27e46884d511ba 0x1aec583830b1849) (w 0x13404f826d0c2a 0x24c46984b51d26 0x66401181e300a2 0x6c03e8019004a)) (q (w 0x1460e887fe8047 0x24e45d804d09ba 0x93202fc15300bd 0x24c40e8880d027a) (w 0x113427884da813f 0x1d7c20785c70b8a 0x147c253805d0402 0x47c04f815309aa)))) (q (q (q (w 0x9ec02682e708da 0x66400c80930046 0x4f41304023804a 0x234c02681d11002) (w 0x9400c802311a2 0x17c7bb40238036 0x35ac0118cfd004a 0x17c498405d8046)) (q (w 0x17e00c80251176 0x3ab4026826100a1 0x14602f80251172 0xac41780851d29) (w 0x24ec12d86590ece 0x2454314807d052e 0xb9c47f887d1266 0x11612d80448057))) (q (q (w 0x1f4163825b00e5 0xb9c0158153008a 0x8c012805f00a2 0x17b41ea402b80ba) (w 0x99c30986470f1e 0x1a14344844f0c1a 0x297c51b89770a92 0x3c6478586db0dba)) (q (w 0x196412d81cb090a 0x1f4163829711ba 0x233445688d30c52 0x232c46a886711a2) (w 0x9402e862d0056 0x6600d80230032 0x90a011c3471b89 0x74c21280af058e)))))))) (q (q (q (q (q (w 0x35b45a380d108c2 0x9625a80671766 0x30c30a8c57168d 0x15745d2402b8922) (w 0x33402680a50a46 0x6c42c862700fa 0x1382022c43f0032 0x21fc0ee80518a46)) (q (w 0x5cc2228cf080bb 0x148c6cf400b8016 0x1ce29580e480bf 0xf8c7ae8bd50c95) (w 0xd24011408587ca 0x1acc1ab836f0792 0x1341d180f70eea 0x1da4075823f108a))) (q (q (w 0x64033843f19a6 0x75c241842b0bd6 0x154200828f0526 0x3ac2c98379152e) (w 0x1f46698769014a 0x211417388530c4e 0x8e21f80670032 0x214c011804510b9)) (q (w 0x3ea011c01910b2 0x14d440c81c3038e 0x211402684d50a46 0x214c01188510032) (w 0x2a47ad40238032 0x334c22880a4808b 0x1de2049c43f015a 0x1f43138071008a)))) (q (q (q (w 0x8c0dd80670126 0x3bdc1e1804c813f 0x2ae43388d10c3a 0x2de40683370679) (w 0x135460c8e9d0fe9 0x1c4c51289fd016e 0x35e406487750ed6 0x6dc23680ab009a)) (q (w 0x132055c1b10376 0x6dc055896701ea 0x206c1e140ab8362 0x27c05540b9905e) (w 0x24c698409f8046 0xeda049c9410376 0x1346bc8ab10226 0x24c0db880f076a))) (q (q (w 0x212a011c023013e 0x8e00c8023010a 0x2160118019147d 0x740898cb91551) (w 0xcdc20e40939012 0x18944098075013f 0x1dac3b789770126 0x35ac0268d790b72)) (q (w 0x2140dd8403036e 0x8e0118cfb0046 0x6a040c13b0101 0x170c35a40238046) (w 0x16d403586570ed6 0x148c1728d610aba 0x153c026839f184a 0x9b442d8ef305ce))))) (q (q (q (w 0x21600c88450046 0x216c42e80c5006d 0x21442281c30fee 0x3a46cf40378032) (w 0x211401b881910b6 0xde00c808510ba 0x34f4096829103e5 0xb1c1cf80631932)) (q (w 0xa32042c06b05ca 0x237441185790cb2 0x205c1ef893a8127 0x1a6c65384a08157) (w 0x267477185d70056 0x9b430a8ef3010a 0x178c63082fc8187 0x5bc0d38acf080e))) (q (q (w 0x19c1f3843b1582 0x364405b40c9887e 0x35e405c83dd0e22 0x6c0db8093009a) (w 0x30c0648d4508da 0x8c01b81bb0362 0x1dac17386b48127 0x157432b8d7f051a)) (w 0x3b8c2e18c251ac2 0x9b477980851b8a 0x8c00d81bb036e 0x5bc093006e))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1135039057962623004),(3,98967590600839),(5,14698143883),(6,810744151738220686),(8,98967590600851),(10,657604719695413264),(12,12953534495),(13,114),(14,927825091356991543),(15,16980123835),(16,12886425631),(17,1080987068824764471),(18,72846082653016707942588574),(20,113644783112542010357768220),(21,1139543211574419650),(24,1139534415481421978),(25,8043645193032022056987),(27,8265010642015147008055),(29,1085491219147604110),(32,34759864332720967885463566),(33,102814471741486),(34,120410416078983),(36,76473450430196097859428448),(37,102816082436231),(38,1523798),(39,16174669997),(40,37783175050993312379551778),(41,284753715345052498620337020950),(42,113813011112081),(43,131956093378672),(44,1414163272303001611),(45,1072109273214080734491128037431),(46,4421926813800420550590413862002766),(47,4612203985716688412701),(49,139104395854000),(50,842267698989522990),(51,14698537099),(52,6369444173129812637842476311650351),(53,1139543212044009646),(54,927820691699654671),(56,131952066846832),(57,7708187196958503680853887154880601),(58,1080947480969535511),(61,8855446067262714814522),(62,1425454),(63,8762310468849881522753222297903144),(64,87420704088087),(66,5132046385135381989419720411177104),(67,927828394320977935),(69,72846082653021656617402562),(71,8302030249097363538114),(73,8265073696260099940407),(74,195),(75,123708010577950),(77,1135012671697158205),(79,2332717291387141583334741479989270),(80,1013430326574424198),(81,3210026235790281138190),(82,990912328437940358),(85,6937208072120736654353789046415415),(91,9335061413728919232567),(92,4421951565648517587716707801743388),(93,103371201042077302919839766),(96,1540278906014588953),(97,5132046384530291890313898826629264),(98,10604445719),(99,41875225666755406042644255896592900121),(101,557134680053386916845965181064),(102,13892968583),(103,8265006123021954342976),(104,120960977600719),(106,34759975013195857113899037),(107,131956496031856),(108,111062755410088),(109,596755109130410825274345660475),(110,103371422700264104410153015),(116,12483043417),(121,1013415473569824792),(123,1585387479249985623),(124,8080606202739801972758),(128,86),(129,65289853400927223210492040),(130,66498779238556251163148428),(132,102816283836462),(133,11745353782),(136,132502896615590),(141,76166569823758338432180284),(149,1139543210433405103),(151,34759015656392787545497622),(153,2332707387865794179039422354497558),(154,138554572914805),(155,508960090045816887),(163,72542633231053045998280730),(170,1777718),(172,97318255845422),(174,788217356501565579),(180,127243685661941274161635350),(189,7139950460788085215561795758112782),(191,8892317045659408769178),(192,539787800921775141481546784828),(193,623984045235448433838031224888),(195,11807055750384814915662),(196,1139543211976966325),(198,936862535235395729),(199,4243043903918284660762),(201,1823976541990764550),(203,8701708382995936811503129442574358),(205,131945757794335),(212,76473450412163007585255581),(242,13872419971122982297655),(243,3837319131933054533654),(244,873792345753075846),(245,873796743799586950),(246,124804368777350),(251,873791246241448070),(252,873793445264703622),(253,873797843311214726),(258,11806997166751857778748),(259,106394770294026689950908432),(260,15100780598),(265,1324087979945549830),(268,4612203982966432915485),(278,34759015656393339046174742),(280,1396163716931960857),(281,8338860663757503455367),(285,113812742463627),(289,1085495068646301872),(291,102815948431406),(292,1008926169338945623),(295,102814673125422),(297,16624574865262352122691598),(298,1085481323139948679),(306,15100796985),(310,16980517037),(313,8892285520461480255623),(314,1135039062660849834),(315,1585335794821455960),(318,10589295873008406814780),(326,56220658944749553590943799),(330,1008909129190473792),(334,11807051227542794485838),(336,132503030833198),(339,67707557569739948162424879),(340,1080969473349263407),(342,1085495067438227601),(344,344405802922024388675676922962174431313978),(347,1139543210903175344),(348,2398328957551734112270),(349,9335137978771412787357),(351,3837314625582903009302),(353,4612203982418153496601),(354,1837530227665338408),(357,139104395690160),(358,9335137983169325023376),(360,8265123215508995792923),(369,124823989222188461456769071),(370,1139543209829433519),(373,4612203985717024194620),(374,93702597957880921314410536),(379,503669412980869861873673714592219750826018),(381,4612208489316382900253),(383,1085481321059459118),(388,8892398120348641968299),(389,1139534415615557826),(391,12685099187),(392,41875225637063584962902417411477553207),(393,4612203980218794696729),(396,475406758260637018873643253819),(398,113809185431598),(410,132503030603822),(415,767590531065540951830738436121),(418,2028399433919380983149711151349784),(422,284755831075917288663650066470),(424,1751918947952836614),(425,66499000662538279307149450),(433,8855450578555702919247),(434,1769933346462318598),(444,1139532216458084546),(455,8264704358201246007325),(457,594267439663483219696270639186),(464,3210026233041032364063),(470,96218677239943),(472,1013429226861772953),(476,1139543211440177346),(481,284755528881373903497284141090),(483,1441290985153241143),(485,62266837758503016538882063),(486,927847635841826840),(488,794713),(489,170981843468344),(492,281777395940179522902717084389051325669398),(494,1062220261596219708961398120503),(501,1139532215182966941),(502,2028369718219765427300904573444102),(504,98968060395688),(505,9335038905077705801922),(506,869293696008708231),(511,1468216364308684806),(513,1080987069696835665),(514,8892344074404938547394),(520,4132561611054912176172),(527,1085484072456282306),(532,986407629298958530),(538,19647110851797799667941390),(539,76473450295072716748079261),(541,132505044361410),(542,65893357062023359596052636),(547,98967590625448),(555,1950089428668399638),(558,986402131271008410),(559,113813212414094),(561,34712057819312087065533747433459632737751801389090),(562,9335115465721481019580),(563,1139543210903273660),(565,623989487689375270816709279792),(571,1139543211977187522),(574,2398346976348290105366),(575,6973711529761297465501),(576,8080606259371832729757),(579,8855450581309045489808),(589,873804443132731438),(590,986402130867994766),(593,12550774941),(596,869298644482121896),(599,767590531286816307372383158303),(607,37783211944467164335374365),(612,11437499269896189689875),(617,1013412181410783290),(624,309519770017737215563648319522),(625,176485642805336),(628,8892393607397057765432),(629,124258371461166),(630,1328580582980009990),(638,1042411406619526875401050054678),(639,72543592394192535564066871),(641,76473450412155310601125918),(642,8855301933376968785950),(665,4612203980767409692728),(668,15034163352),(669,3209985700643714883598),(670,98967590600758),(672,4243043903368260198426),(679,810742502202261534),(681,2332704912893443004169322554933273),(691,139104060408020),(710,15168397517),(714,284754017687192385712879280150),(715,522465391034163225),(716,139104395993293),(719,105565598990393),(722,1135030266232520860),(724,1135028616763613340),(738,2900067),(742,24832065637),(759,563013181850222648),(796,3691241495),(813,96768768688297),(822,16913440948),(848,10201784459),(850,14315123789751604543522),(853,15089887043596923011106),(854,3449143),(857,3547451),(861,837768498281513018),(862,3481873),(867,132505044066449),(876,3383583),(881,3547423),(891,3350823),(895,3383599),(899,3579082729298489475127),(900,103366643761299),(905,3547447),(907,3383611),(918,3547457),(919,3187043),(920,132506990485649),(922,13873572903074627518541),(930,30226244908204568376573962),(937,1860102650487038022),(939,34760196396652087829258262),(940,3514711),(944,102815008768139),(948,711649014735487006),(952,1585320401322819609),(956,1080944184179867760),(962,132502896591017),(970,3579082731498519478298),(972,4612203982416274407453),(973,102816082509963),(974,1441187618846343197),(976,3416435),(977,12654984380961251581974),(985,522470889263661112),(990,3394610782210705539086),(997,3383667),(1002,3394610782210705539094),(1010,34760196392146288641253398),(1021,810742502202212376),(1022,6973711486325084610614),(1038,10551947485560401289245),(1039,1135039062660833455),(1074,80273610948662),(1078,864771402066083904),(1089,1008886590141939808),(1091,123617277192009961460531234),(1093,1139540460647653546),(1095,1135006073687965820),(1101,13824868399),(1105,12618090910408166268950),(1127,123157785288762),(1149,37783174906860530037088278),(1206,6936818032266620067982),(1211,3449209),(1215,175926223011895),(1218,522470888995160120),(1220,3088695),(1226,522465939649134640),(1235,8855419025868775497821),(1237,12618090910408166268998),(1239,8855301932278463569979),(1244,1396151622304153638),(1245,11806479192865622130736),(1249,1445688469694595114),(1252,86321931223104),(1253,8154325639884241059904),(1254,139104396050640),(1258,139104396001482),(1260,2398346971950243561486),(1265,80273610948694),(1268,132505044336841),(1270,3514721),(1271,2892097),(1276,4612203982416677044253),(1278,3383643),(1288,3383607),(1290,2629943),(1291,1445686270402805782),(1295,3449175),(1298,3383639),(1304,15033114678),(1305,139104395853993),(1307,3416445),(1308,123158187999289),(1311,131955221053470),(1314,131955221332032),(1318,102816149790886),(1322,932341340804694166),(1324,138552290541615),(1326,68010231755542662560481310),(1327,3416411),(1329,93469629595694),(1330,12765664863547799822362),(1332,1134992872366907451),(1335,113262583087151),(1338,8265123215508995563547),(1340,4612203980767409700920),(1341,1135030266030686301),(1342,13557538989),(1345,114363101986951),(1347,1441187618644942865),(1348,1441187618577834001),(1349,3039553),(1350,7084382987553988771984),(1351,4612208495362153349176),(1352,37783211917445566571151389),(1355,120410416423054),(1357,102816753819802),(1362,13651113095329869389874),(1367,2398324453952106733582),(1368,1008893734148317239),(1370,1134993975368638494),(1373,114363102060679),(1374,1666400589322010674),(1375,1425487),(1376,76170591763467142023053466),(1379,990912328639144095),(1382,15167873163),(1383,120410416398478),(1387,139104396001450),(1390,102816149790862),(1391,626464154045500038928367288342),(1392,139104597450972),(1393,105563719933982),(1404,103915594293390),(1405,65893393987035604224016527),(1409,114363102126215),(1410,113254932684857),(1417,119860794843279),(1418,138552290484302),(1419,1085491220020134095),(1421,124255954870343),(1425,932336942758183047),(1427,15101288653),(1430,1080969475833340048),(1433,1693417237404647449),(1434,13872514556610761654297),(1441,9298023808193931870364),(1442,76169411027718040785748122),(1445,648548036309671951),(1448,9298023808193931911324),(1454,2066283061724846407694),(1457,522465939649167416),(1465,12550758446),(1471,114363102093451),(1472,3210102802481504575502),(1476,33853797089752859659304994),(1479,916141521358084541188770512926),(1482,3247018815222519611406),(1489,1585335794821423133),(1491,4612122915974116999197),(1493,120410483581063),(1498,132504104607790),(1502,1288077325875011610),(1509,7158129427602614665262),(1510,8892393607395178717240),(1520,96768433111086),(1521,193528073035864),(1526,103366643802266),(1534,76473598080712632732090562),(1537,873796744135131270),(1542,4381495706021261461097490666356870),(1543,111834936455214295537082418),(1546,12765709898993713274909),(1547,1441220604597764125),(1554,139104395952309),(1555,106115422855322),(1557,33853944681719847509622818),(1558,53332287078425),(1559,26296534905579585715617823),(1573,3209985700644520189978),(1575,102815746965650),(1579,132506990485703),(1584,7158124910807975280774),(1585,9298086840439994327101),(1592,16980074669),(1593,103366643843242),(1597,16106569775),(1600,842268248410013742),(1601,4612208486566060326968),(1603,113812541137055),(1607,1085473625619234989),(1608,1135039062661095631),(1610,117269494144196338226946082),(1617,1085481323140079775),(1620,76169411027715291604025498),(1622,139100771688618),(1623,139104395985113),(1625,124259512475818),(1626,1022601344229814078840305811543),(1627,8043645193034236928064),(1628,1022573837773095336522956595222),(1630,1288077325875011598),(1632,15034163405),(1634,132506990420137),(1640,193520556761168),(1641,113813010899079),(1645,986403780672577695),(1647,102816485294234),(1648,111829918476942290041921591),(1651,11437499272096421175334),(1652,932332544376094855),(1655,986404327542382734),(1656,120410080493714),(1661,131956429406304),(1662,16107814966),(1663,106394770212927811797917783),(1664,131954280759343),(1665,3209985700644520189966),(1666,7600923336362504347663),(1675,788217356300263559),(1676,522470889263652920),(1677,1139535512979595432),(1679,864790096045736000),(1680,842260551761551502),(1681,1445691218205229094),(1683,986399381686542483),(1684,102816753819818),(1685,101716571013289),(1690,8264857502583775559738),(1698,1135026963334570077),(1699,138548129734672),(1702,8338910219297732550794),(1706,8892141388779454971934),(1710,113260301246494),(1712,139104597450940),(1715,131951998918686),(1716,4612208486566060294173),(1717,131955221282874),(1718,120410483581070),(1724,15033630809),(1725,102264782659642),(1729,106394770266968805148909648),(1742,927828394523099279),(1743,4612203985716755521565),(1749,103371422700243763445039126),(1752,8043492070650799120522),(1756,7600770212331275804806),(1760,8855148803294063091727),(1761,37783175023969511833575449),(1762,124806650757288),(1764,138554572185712),(1765,1013415479005937692),(1766,8389566518),(1767,65893947393870761792094364),(1768,10201276470),(1773,12618090910408098652182),(1774,1441220604597854263),(1781,106114617524393),(1782,66195846802871445708161179),(1784,11437499272096421175318),(1785,139104395591849),(1786,8375664084311025746090),(1789,846779546028318867),(1791,927840490828922958),(1807,62569069307998211073687698),(1811,12886147129),(1812,94911671369464737698267180),(1819,93469830922286),(1821,8043428983966091583535),(1822,15385107038258567241778),(1828,139102114128042),(1830,9335061411529963667552),(1838,114363102011527),(1843,63173864344768345200222350),(1844,4612203982416274448413),(1845,120960977592467),(1847,4280162589091381567513),(1848,68312352435422230622732334),(1853,8154023894309080105016),(1855,132505044361386),(1856,14161445043),(1858,132505849667754),(1865,132505111371945),(1867,16107814959),(1874,1441231049958326319),(1875,1441255794271592495),(1876,139104395534481),(1877,9298140877039728304144),(1879,9298239962829606625341),(1880,139104395583657),(1881,8855419025868774957083),(1883,106394364519633739590410296),(1888,981871590655615111),(1890,102815679758382),(1893,711652309981650974),(1897,111829881506892948957519927),(1903,1008912429671514140),(1905,1139535513248047272),(1909,8855279415932480438384),(1913,139104395731113),(1915,837753100084912186),(1920,138554572242991),(1923,9298167939325865631837),(1929,11585046203638290464813),(1931,9298140883638609731611),(1933,856730677555827116400691798094),(1937,138553498501209),(1941,1080977170065604742),(1947,131956428636249),(1948,981871590654828571),(1949,9298239983722609852550),(1950,7637740263871517638790),(1952,131953878057007),(1956,37783175050993862202368059),(1958,9298023790046486437952),(1959,4612203985717024186428),(1960,120410416013459),(1963,1013423176526970904),(1964,7018189138991282721664266175774751),(1965,120410415939719),(1968,13909362977973501091862),(1971,927825092095434830),(1973,9335137993066674766028),(1975,1103435241194446904),(1979,131956026753114),(1983,53337808916823316704218375666687991858),(1984,175932061524016),(1985,58639802126322834567553158),(1990,2398324453952576544793),(1993,510089330454440614311525269518),(2010,37783175023969513511264278),(2017,12765664862997775466522),(2018,132503030800430),(2019,1135030811692597272),(2023,27506272499037494252396573),(2024,864774697177841687),(2026,102815478431790),(2030,113262583201849),(2035,120410617798810),(2037,11806790008310522642478),(2039,1139531116006826159),(2041,113811198918791)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574920 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x205c4908113013d 0x27c6cf8028813f 0x35e467f876f12ee 0x6ec0db8311009a) (w 0x6c05b80930362 0xb9455f4037806e 0x30c0428ee3122e 0x64429826d1de6)) (q (w 0xcfc4c48b34810b 0x251400d8ab1009a 0x6ec0d8880f010a 0x8c01b8853036e) (w 0x19c1a940238032 0x6fc4254037887e 0x10fc0478036810b 0x640e58a3f0127))) (q (q (w 0x3b2c0998552816f 0xcdc422804d018a 0x214479c80190fee 0x7440e58819016e) (w 0x64422802310b6 0x30e10b807c816f 0x2ca053c0a700f9 0x9ec05740b384f6)) (q (w 0x32613d82d6815f 0x1f2056c0ad00f9 0x9ec54640e58582 0x3b657c807c81d7) (w 0x1f207aca4d00f9 0x1e6c03e40fb98c2 0x45e643807c81ff 0x1f208ec3f500f9)))) (q (q (q (w 0x355403e41238cb6 0x4b6695807c8253 0x1f2098cd4d00f9 0x37ec03e413d94aa) (w 0x52e6fa807c827f 0x1aa0a7cded00f9 0x3e0c03e406b84f6 0x36006807c82a7)) (q (w 0x1f20abcbed00f9 0x42c03e416588fe 0x4ae095807c8217 0x1f20b9c78500f9) (w 0x3fbc03e41859fe6 0x64656e807c8317 0x1f20cccd1700f9 0x399c03e419d9946))) (q (q (w 0x69670f807c833f 0x1f2027c04f00f9 0x9ec16641a78952 0x336066807c8383) (w 0x1f20e3c81f00f9 0x12c03e41cd9952 0x16e02d807c8097 0x812088c11100f9)) (q (w 0x8ec03e41dd84f6 0x78e1d6807c83c3 0x1f20f7cf3d00f9 0x37ac03e415d82ba) (w 0x7d6758807c83e7 0x10da0d4c27b0351 0x334c03e420184f6 0x126024807c840b))))) (q (q (q (q (w 0x6a03ecab519c1 0x31ea108c5c31da6 0x210c08588b30056 0x42c44d80230032) (w 0x85601180191086 0x22ec6168dcd05f5 0x208445688c506fe 0x6dc3ff81b1042a)) (q (w 0x85601180191086 0x27f400d8a650201 0x15940a487710ed6 0x22ec45682151172) (w 0x6dc3ff81b11042 0x8e01180191086 0x2b3c05481cb006d 0x25404780a5080e))) (q (q (w 0x2f8201bc023087e 0x6fc05b4215976a 0x2ff46b040b78046 0x30941cf83b914ba) (w 0x9b4779854f0b32 0x18b401180190cfe 0x2ccc0804217816e 0x18a45da805b0f72)) (q (w 0xcdc4288037109a 0x20643fb8e6906fe 0x217455a81cb03a2 0x211405b8023042e) (w 0x6fc00c885b0032 0x8c00c80850046 0x6600c8023012e 0x1d4a011c9ed01ed)))) (q (q (q (w 0x2b3c3b583f307ee 0x148c21f80f7152e 0x6b471340378152 0x1cac0118a7a80b7) (w 0x20ec534879d0e0e 0x58424e40238666 0x2002042c0ad022e 0x5443a240978372)) (q (w 0x104438b8f12816f 0xcc40898456822f 0x54605588170eb6 0x231a10bc36f1ac1) (w 0x141203dc01900f6 0x127210ec8530a46 0x87405681ef02de 0x10fc04a82050202))) (q (q (w 0xf643f2416f80ce 0x6b471388031fa2 0x239c29183c3196e 0x2b4236886b11d2) (w 0x576350815c843f 0x41c6f881970e21 0x6bc038815b027a 0x389c6bc815d03de)) (q (w 0x56e0668101035a 0xe4a0aec4ff1261 0x13540cbc0e9026e 0x1502111c10102ba) (w 0x56c111883105a2 0x5bc080821d043e 0x1ee00c802100f6 0x1d20a4c149031d)))))) (q (q (q (q (q (w 0x15c65c87790332 0x334409b89850ed6 0x100c67d83330a46 0x291410e8161035e) (w 0x56e00c802100f6 0x63c11680a70101 0x15c4d788370ef2 0x56c67d8333026e)) (q (w 0x404522821d0016 0x64010807b1ad6 0xdcc1fc8b888103 0x25fc1df89ab03ca) (w 0x19743968a2512ee 0x26143ba876b0ede 0x24740d7840319a2 0xccc2918137110a))) (q (q (w 0x2040ae821d19f6 0x1ec6b58101148a 0x33ea053c0190042 0x57426a80a7032e) (w 0x1ec0808a450102 0x814050407b8032 0x31456f4081887e 0x4042ce81c51d96)) (q (w 0x1f45458ddc8143 0x214426a80a110ba 0x206203ec1010102 0x1f40498f390a82) (w 0x2b8c4228847147e 0x1f603d80190042 0x10fc066808f0149 0xacc3938f808103)))) (q (q (q (w 0x6f408987db02d2 0x4040dc8d7b1002 0x1f446c8019118e 0x4cc2ca409380f6) (w 0x2094040852911ce 0x99447188031fa2 0x23bc31281b90366 0x44c7ab40a18202)) (q (w 0x29e199882b045a 0x78c4bf823f1385 0x29c3128363135e 0x40400580810366) (w 0x1e8c6ed408185ce 0x20bc089812e819b 0x4ec2a0412f901a 0x41c089813d0fea))) (q (q (w 0x1fd43ac8dda8267 0x4cc6f8822d0e22 0x20da097c1b9025e 0x29c31289af0292) (w 0xccc0d9812f1eee 0x1f404980a10102 0x1ee080807b0032 0x4c42581ef1e55)) (q (w 0x8403d8009001e 0x27bc75b40098032 0x18541e38101001f 0x3a4299885d0027) (w 0x84423884515c6 0x3c1e3407b8032 0x148c299885d0c2a 0x214c4238ae30202))))) (q (q (q (q (w 0x16740fa8502801f 0x116408b407d84da 0x320c39184f10a62 0x37741bb8533151e) (w 0x1fdc03e885d156a 0x1f6173862d038a 0x1bec17681f11c51 0x9c040c1930dea)) (q (w 0x50c50887171372 0x8b40c78723028a 0x1f440c83750f3a 0x211c00782e7107a) (w 0x640108ae3108a 0x344466400f8012 0x158c246849911a2 0x3bdc14689850aba))) (q (q (w 0x234c0d787db035a 0x208a03ec0190b3e 0x196403e809b097e 0x231c2cf801311ba) (w 0x1f6004801911a6 0xe9c2ae8f6f1ac1 0x7d468f8101184a 0x6b47e8409384da)) (q (w 0x19ec3dc87131be2 0x23cc08086590a46 0xbb202dc05b0126 0xdbc110805909da) (w 0x48408c8ce70cfa 0x1c4c35989771ac2 0x1dac3b786571972 0x15742da8d190eea)))) (q (q (q (w 0x347c0808c250a46 0x21ac173826d03ea 0x23cc7a685ee8127 0x49407840938126) (w 0x2c304886d0a9a 0x4ec019823f0332 0xc3c18a835906ae 0x67a019c01906de)) (q (w 0x2b5c4e68c5702b2 0x170c2f6837913aa 0x2a94328867711ce 0xcc6b082cb0cae) (w 0x1dbc35987cb12ee 0x15742da87750ed6 0x347c0808c250a46 0x64136861503ea))) (q (q (w 0x17c080403385ce 0x24c713803311e6 0x64474805b104a 0xce007807d0012) (w 0x24c40ce82111ed5 0x164c1f585a10f96 0x4c02487230202 0x542024c333078e)) (q (w 0x14cc0d6809f010a 0x16e19982e70a46 0x25146ee8f7f0a65 0xb9c024810100b6) (w 0x46404040498666 0xdd411680590242 0x22044188a110e2e 0xf1c00987230202))))))) (q (q (q (q (q (q (w 0x20202dc33305ce 0x1640ef802701a6 0x284438b8ce71be2 0x1664bf818f0e46) (w 0xccc024805b0136 0x1f417380090032 0x3a019c033001e 0x1aea024c0330366)) (q (w 0x2413681f50312 0x134c53c405b8066 0x12402d809b11ba 0x3c00c88c70b3e) (w 0x44c06640498066 0x272a02dcfc71276 0x347c2948c2500a6 0x9b433f88031fa2))) (q (q (w 0x44c0c487fa80a7 0xf1c3918a111be2 0x4040dc826500a6 0x17e2d6826d03ea) (w 0x200c7e88f611669 0x23cc08081b91c4e 0x1f4199805880fb 0x6cc173805f0136)) (q (w 0x2400780330092 0x3d04004c0950032 0x646808008801f 0x7941058b1a8067) (w 0x25dc4dc85130422 0x1c9c5088a250f96 0xa041a640498e46 0xdc464a872f0b8a)))) (q (q (q (w 0x1354024897f077e 0x3a5a024c33305ce 0x24dc0058779006e 0x3cdc29989550092) (w 0x251c03889410202 0x359c1998627110a 0x3c00c80210012 0x6e403a40378066)) (q (w 0xccc0d98837045a 0x246b381010c4e 0xdc00780190042 0x10fc678400f8066) (w 0x26ea01bc1610067 0x1cb438986b300d2 0x309468f405986ee 0x27b45f1826d1466))) (q (q (w 0x3b4c1e187a50aba 0x1ac2e1802b11ce 0x3a400c886b118e 0x10fc0b0817e80bf) (w 0x367c473882500d3 0x40402f88f30632 0x23a43148a6f01d2 0x211c463800f0012)) (q (w 0x14a02fc0190042 0x16b40dc8a331c4e 0x10a40454053896a 0x3ca03ecb27087e) (w 0x1f447387991cde 0x40402988f30cb2 0x211c173805f14de 0x2400c8021118e))))) (q (q (q (q (w 0xac44684053801e 0x233400c806b0056 0x123406888d080bf 0x1ecc4c2855d0ac6) (w 0x233c02f88dd0cb2 0x642cf88d3119a 0x195c10b835680bf 0x1f2c4dc8651050a)) (q (w 0xf1c3918a110e2e 0x20603585c305ce 0x3c314805f00a6 0x1ec42940858012) (w 0xb8a03dc0190042 0xa74490872306ee 0x632045c6290032 0x1a449d40938972))) (q (q (w 0x253c79180230092 0x8e0808945111a 0x16428887a71579 0x404011853311f6) (w 0x1ec17383330116 0x118c2db40238012 0x17c04280228093 0x243148053001e)) (q (w 0x12d40de81c08047 0x2374189809680b3 0x40446884d500b2 0x8442288cd00fa) (w 0x8c00486290032 0x3c5c0c7405f801e 0xccc00c805b0136 0xddc73d80da80b7)))) (q (q (q (w 0x1f4080805b0cb2 0xb9c040808b096a 0x3c004833300be 0x2604a802300a6) (w 0x1dac3df80490779 0x2400d400f8e46 0x8e18585c08013 0xb12024c2bb1a3d)) (q (w 0x244214053910e 0x210a02dc0190042 0x2400c80210216 0x2446086270043) (w 0x23142ae8f4880bf 0x11421f802b014a 0x22cc4568019115e 0x11600480e900b6))) (q (q (w 0xdbc3278a8b1d49 0x8042e186570d8e 0x20840358ae10352 0x13542b288c50aba) (w 0x11445c84e10786 0x22bc010846d009a 0x3a445988630032 0x2445d801b0012)) (q (w 0x3744299404580be 0x1640dc8265118a 0x16c01086271182 0x1144568019115e) (w 0x2ba00cc01b0012 0x2941bc8a9700aa 0x11604a8067087e 0x226a026c1cf1d95)))))) (q (q (q (q (q (w 0x2601080190012 0x664738ddb1005 0x864748ba311e5 0x2202ac1bd0165) (w 0xbc4004405b869e 0x1a61c6800880bf 0x22035c3970011 0x92c004407b872a)) (q (w 0x2165b980088103 0x22045c1790011 0x5ac004409782ee 0x27e0ba80088137) (w 0x22050c1710011 0x57c00440a582ce 0x2be0b68008814f 0x22066c3910011))) (q (q (w 0xd9c00440d182c6 0x36e1b5800881a7 0x22074c3690011 0xdb400440f1873a) (w 0x42e123800881e7 0x22089c39b0011 0xd8400441178732 0x48661380088233)) (q (w 0x22097c7fd0011 0x1c2400440f581ea 0x3fe07f80088267 0x2202dc05b1a69) (w 0x4c400441379a42 0x4f663880088263 0x220a1cfd50011 0x2a6c00441459902)))) (q (q (q (w 0x54669480088293 0x220accdcf0011 0x4fc004415b9a4e 0x52e0a58008827f) (w 0x220a7c14f0011 0x323c004415d9c9a 0x54e0a9800882bf 0x220b0cb450011)) (q (w 0x10f400441639dd6 0x5ae639800882cf 0x220b6ce710011 0x424004415782ae) (w 0x5be56380088213 0x220b8c88b0011 0x1204004416582ca 0x4ae095800882eb))) (q (q (w 0x220bbcec50011 0x126c00441799fd6 0x6263b0800882ff 0x220c5c18b0011) (w 0x346c004418d99b6 0x6460c88008831f 0x220c9c96d0011 0x13ac0044197989e)) (q (w 0x67665680088333 0x220cfcafb0011 0x71c00441a7834e 0x71e0e680088353) (w 0x22021c0430011 0x12c004401f803e 0x73666f80088097 0x22032c0650011))))) (q (q (q (q (w 0x93c00441e5852a 0x26251800883df 0x514006ce370019 0x32f409d8079039a) (w 0x2e8c4104145977a 0x2ef442341f1918a 0x1cb437183bd115e 0x1e419982b883eb)) (q (w 0x340948d1f0a7a 0x4a67e28bb5053e 0x28ca098cacd0261 0x5c46e2800d1626) (w 0x21456b86150256 0x44089813e8257 0x4fe19981788227 0x8244108c171189))) (q (q (w 0x8bc5f04179915e 0x2cb41d94205846a 0x6845de806c8423 0xb4017814280db) (w 0x5442d48c0c805b 0x5f40b385c101be 0x7141d881cf1b62 0x45c16d402f896a)) (q (w 0x2074473411782ca 0x12bc45d4165915e 0x65c0bf8010842f 0x87e04281f3039a) (w 0x33e06780c513b1 0x764110c0cb03a9 0x8140728d9d1c92 0x3c40898123025a)))) (q (q (q (w 0x7340ab81ef043e 0x2140cb80e701c2 0x13f436e41138212 0x146c0aa8145023e) (w 0x52c10280cf0272 0x3d414f827105b6 0x6a41b7821d0bca 0x50447340cf8202)) (q (w 0x3d6051811f04a6 0x22e43ec82b313f1 0x35a20a2c8af118a 0x214442e8ab50ade) (w 0x51407a884715c6 0x9c40008be10416 0x61b78011022e 0x340c05189c91c4d))) (q (q (w 0x25fc5458b8e81eb 0x82407a884710ba 0x35c00081fd038e 0x3f9c08080cf0b5a) (w 0x7bc03c82dd063a 0x734740815706de 0x60cb80e701c2 0x9c4067c5e517c1)) (q (w 0x65c0e681570022 0x35e04281130352 0x2c406b80e50245 0x65c00281130002) (w 0x21408481ef01fe 0x22ea000c01b043e 0x1dac5d140d783e2 0x1b64479882511d2)))))))) (q (q (q (q (q (q (q (w 0x3d3a073ccbd0146 0x3d647988e91e9a 0x3fe462838f1041 0x11f2089c5dd0911) (w 0x3d408d833314ea 0x11aa08bc11f14f6 0x13c1f8411b8492 0x40b98109039a)) (q (w 0x45c07f4001810a 0x2a4440c41178202 0x2b8c428885d156a 0xccc29d4145908e) (w 0x22c0f681988297 0x5aa0abc43f012e 0x2940fd8f3b01e2 0xc740ec419981a2))) (q (q (w 0x7c0cc806b001a 0x2140c28001033a 0x6942f3848a838f 0x34c099819f02b2) (w 0x8840e3413382da 0x8140fb8db101be 0x59c030831d025a 0x674724806b001a)) (q (w 0x55c0cc8133003e 0x360428001030a 0x8440f980690021 0x78418e827102fa) (w 0x17942f18a6317c2 0x3413a818502ae 0x6140ab81990266 0x21b2006c0850002)))) (q (q (q (w 0x7c1b781010146 0x1da40f58f3b01a6 0x25c04283cb10ca 0x23a2030c0010116) (w 0x334445d88530146 0x143406540df8806 0x17f40ea86950ace 0x37c2c384870aaa)) (q (w 0xdbc08081f50eea 0x4b411b816b0bd6 0x6740c582db165a 0x25c04d813b003e) (w 0x12c000814f053e 0xd403c802d0086 0x18404280c314c6 0x1a408e4035801a))) (q (q (w 0x194206fc2710422 0x1b436d87a1026a 0x34c16e8a3f0202 0xd40d485c301be) (w 0x26c0a780610096 0x3404280010276 0x3946dc8176806b 0x348c09f40618246)) (q (w 0x37e1058cfd148a 0x34c0cf82dd0286 0xd4098801f031e 0x21400680610332) (w 0x1a46e240e58002 0x25fc522411d82fe 0x68436c872302f2 0x298c5f08079053e))))) (q (q (q (q (w 0x1e407380fe8247 0x39e0808a630246 0x1e467e814b1489 0x189478d41238202) (w 0x64414f81f50eca 0x51c073820b0246 0xdbc08e81450202 0x66401a81310276)) (q (w 0x4042800d00c2 0x17940a1406181ca 0x664030819f01cb 0x3401a8131010a) (w 0x2cb40b540618002 0x2912073c01f01e2 0x33467e8a3f0146 0x4d471e40a386de))) (q (q (w 0x28fc0d086db1eee 0x39c05180d305ba 0x2f2c53180790202 0x1402580c31d82) (w 0x4ec006803500c2 0x4aa006c0850002 0x7ec0944035833a 0x2406880a502a6)) (q (w 0x752030c1850276 0x12d40278b7f005e 0x55c73f82ff02e6 0xbe0008085030a) (w 0x69c01781170289 0xd4030813306de 0x5cc000818502ae 0x3712017c085001a)))) (q (q (q (w 0xd656b861502e2 0x9f2030c0b101f5 0x23cc07a86590196 0x1c8c1b78315077a) (w 0x389c62540a38db2 0xc3410b81790196 0x33fc05180d305ba 0x1b6435687230ed6)) (q (w 0x28e0a8806d0dba 0x3b2c42981030809 0x2d8c2ae85790a36 0x211c5718219070e) (w 0x210c42e8ab51032 0x1c0a881010146 0xd40308043005a 0xa7c5da83350542))) (q (q (w 0x25c0458e85029e 0x5cc000813b0136 0xb60178085001a 0x4c2021c19d0069) (w 0x214017802d019e 0x29ec53240618002 0x36e4072408b8236 0xb40988061066a)) (q (w 0x1860068001005e 0x1b4421813f108d 0x303c3d3872d0dc6 0x40403d80d305ba) (w 0x3b0410a81111b8a 0x10c030804b0186 0xbc01681310b86 0x340b980010276)))))) (q (q (q (q (q (w 0x6a000c01b010a 0x4085800d80ca 0x2b407680da805b 0xb7406f8be0805f) (w 0xbc0b5810904e2 0x410f802d00ca 0x80c006402d8036 0x7e2016c001005a)) (q (w 0x2bc050810b03c6 0x4016800d0002 0x40278064801b 0x14a000c01b001a) (w 0x25fc33c867b0832 0x3619987230f5e 0xb6170832d0641 0xf22017c1150991))) (q (q (w 0x9da021c0690292 0x1b6c51b856300e6 0x5aa025c6d90ed6 0xa04192404f84ea) (w 0x14e0868331155e 0x2006c6590019 0x1345e640619aba 0x3adc42984b50382)) (q (w 0x7c4238001109e 0x1cac4f680610c2a 0x7c4238ae3078e 0x1167ad8044809b) (w 0x136000804d1acd 0x18a436c8723030d 0x400f86390346 0x195c2744061809a)))) (q (q (q (w 0x19630a8d6108ce 0x1940358ea91bfd 0x34140438fdd0e62 0x7c00080610122) (w 0x3a5c30a826d009a 0x3a5c00040618002 0x7c680800080cb 0x12d40e781c080db)) (q (w 0x148c40188e900e7 0x2092042c0010a52 0x59436387310092 0x13f404186dd0fba) (w 0x239c26a8085172a 0x1b413686150056 0x47c030801f0002 0x2024c04d0202))) (q (q (w 0x186024804d0336 0x32f436c8723078d 0xc9450a8f8080db 0x28e19982890506) (w 0xa241998a17078d 0x47c024806100da 0x126000804d0202 0x124026c89b0001)) (q (w 0xadc035853c80c3 0x2031cdf300c6 0x12d45fe406d8c4e 0x2e541b78a311ac2) (w 0x40400f88af13b2 0x1574097869a814b 0x218c45d8a310786 0x31403980ad8202))))) (q (q (q (q (w 0x18c26a829f014a 0x1854015813d1172 0x7c000806d1182 0x184080846d1086) (w 0x2b2031c04902aa 0x185425c87310046 0x11445c806d1182 0x11b403180791696)) (q (w 0x1240aa884300c2 0x14a402040238002 0x7445d189168083 0x20243b581c31056) (w 0x40465e80410db2 0x453786291242 0xa8c00640458046 0xed40d18f930db2))) (q (q (w 0x2c1431c88751232 0x402286291242 0x3574032862d0046 0x3f74617400d8002) (w 0xcdc1e9404591c6 0x1141e682310a52 0x2c5414482830202 0x3404380230122)) (q (w 0x360008d5d0002 0x772022cf010001 0x101c757848b0132 0x15c01981ed0136) (w 0x12621f80671922 0x1f542a280b70b6d 0x2502030c5630a3a 0x20dc2078061038a)))) (q (q (q (w 0x13544518c151702 0x14c4098049126e 0x1ab450f87230ed6 0x1b6c36e86d914be) (w 0x23bc080811f197a 0x11b40008627128e 0x101c0f64049808a 0x19c6488057159e)) (q (w 0x1464512800e80a7 0x147435283ff070a 0xf0c197832b0a42 0x250439f8563185e) (w 0x5340e4835106ca 0x404680891d66 0x135408f8885128e 0x73c4a0400f926e))) (q (q (w 0x135400787d50ac6 0x40408f8053126e 0x23bc6e08f8d1026 0x431382890506) (w 0x12403c804508da 0x2502007c023001a 0x20da024c0f903a2 0x12c60a8941038a)) (q (w 0x297c024893709aa 0x32f402086db1026 0x251c6e48101023e 0x12602280010c4e) (w 0x25040808f3709c1 0x3704029893703a6 0x11b40008627110a 0x3c0248079008a))))))) (q (q (q (q (q (q (w 0x5a2007c023001a 0x762022c8f31e46 0x27a40ba8d6d0972 0x844124049887e) (w 0x12e19984348043 0x1f44f481750042 0x1dac08f8001087e 0x860808cbd0db2)) (q (w 0x1844748a390869 0x92426a8b81081e 0x1b643b58a5f008a 0x13f436d87a10b9a) (w 0x40465e86dd023e 0x14e02588f2808b 0x239c00c89c91eb1 0x1142d680530096))) (q (q (w 0x1b7452f8a1f0042 0x40408f8cbd0db6 0x34007846d0002 0x1f402440198046) (w 0x23ca010c079001a 0x14447440458742 0xe84024c86b11ce 0x372a022c46d008a)) (q (w 0x239c3ee84d51f9e 0x1f9c06a87ce8097 0x12c05181cf038a 0x84022803b0862) (w 0xa241418101023e 0x400c80790106 0x66011800d001e 0x86791817b1289)))) (q (q (q (w 0x1fa444184b91cb9 0x8f201dc06701ee 0x17e40fb80470bca 0x1a408c80d91966) (w 0xca40af83c903ae 0x414f82810a76 0x10fc4f4817500ce 0x1dac04b803b016a)) (q (w 0xfb2022ccbd0db2 0xbda023c2e105d2 0x8340238b5d065a 0x11e03781df041e) (w 0x14ec017822707d9 0x11c440802d002e 0x2eac24680bf017a 0x24f441888830cb2))) (q (q (w 0x8401d804501f2 0x27a40ba8ac1012e 0x10ec000843f00ce 0x1e84011800d023e) (w 0x1af436e86ad0db6 0x32f436c876b0dbe 0x5e00c800f0202 0x8649d8f231145)) (q (w 0x148412484d500c1 0x1b643b586db14be 0xbe1148676805b 0x16d432c867b00fe) (w 0x1b744bb86e3005a 0x35e2016c6d90ed6 0x36ac26a8c151dbe 0x1734010802d1262))))) (q (q (q (q (w 0x47c2368001002e 0x1e8452f8023001a 0x32f436e8a1f0db6 0x205a00bc0190202) (w 0x2032010c93b1bb6 0x72c014402d8082 0x8401684d5182a 0x287c00b802503a2)) (q (w 0x1b6c36e8a5f12ee 0x47c0068023197a 0x5e00c800f0202 0x101c25c80970029) (w 0x19c5678d6d093a 0x1fcc7838756802b 0x8649d8f23128a 0x9625c81130559))) (q (q (w 0x1f4c01080510fd1 0x7443e640218fce 0x351c26a80210b2e 0x20c00a80250fce) (w 0x40408f801700f2 0x11b401180010032 0x2007c00f001a 0x1cd200ac00f1ace)) (q (w 0x8a43558c2b0f12 0x1a1433b83010716 0x28dc4bb82eb0f66 0x20643b6876f0af2) (w 0x2ad40ba852301ee 0x1f44f4884f10a6 0x215441e800d087e 0x18b4007802310ba)))) (q (q (q (w 0x1444294017802a 0x217441e800d08da 0x5c428884f0046 0xe1c5474019801e) (w 0x211c57184e90c1a 0x1fdc0e2881903a2 0x6425a8ab51cde 0x5400b8851109e)) (q (w 0x3c011885d001a 0x2007c04d001b 0xd1200ac00d18f6 0xe244bb8d19005e) (w 0x1dbc2bc83870716 0x3dc41080ff021e 0x1964518817501f2 0x22f4431843f13d2))) (q (q (w 0x5e45d8101118a 0x22ec00b80511171 0x40423688c510c6 0x1ef40e78b4a802f) (w 0x370c0a084d50ffe 0x2c5c41088b90aba 0x400b820900fa 0x540aa8101118a)) (q (w 0x8c0068843001e 0x3e02488f2801b 0x65a00ac0f10401 0x300c0d5401783d2) (w 0x204a00cc0010166 0x123408381270fca 0xcc5818ce9126e 0x65c0c481e90202)))))) (q (q (q (q (q (w 0x1e52010c941001a 0x2c0c245848d0862 0x24dc4d380a9080e 0x4ec04f80a702c6) (w 0x3a5c03889410042 0x8600680010c4e 0x5e0068189002d 0x33040ff81491819)) (q (w 0xac2d583b307d2 0x38c53e819503b6 0x39ac0ad809d09be 0x12747f38f51087e) (w 0x9607884668047 0x41c0938d7902d1 0x119425c8ea68053 0x95400086151506))) (q (q (w 0x1f8a015c00d0152 0x265441582a5035e 0x4c4908b15174e 0x244c29188b5160a) (w 0x245c010800d14de 0xf0a009c0010c52 0x23a44738cb7010a 0x4314802110d6)) (q (w 0x138c752402d8026 0x441b786c71466 0xbe30a8c250d36 0x1ac75286c70021) (w 0x1dd46b0872d06de 0x15742d185b50a16 0x10ec09e8523005e 0x400a802d0026)))) (q (q (q (w 0x3ac09c402f8042 0x3f40ae803f1be6 0x107c23382a7017e 0x7043f4848d0962) (w 0x49409b81b500f2 0x3409e80130002 0x35e406e403b8042 0x1ca451286bd0076)) (q (w 0xbc45d83c70e46 0x46578015005a 0x24ea00ac0210202 0x64c65a836f0302) (w 0x1dac04e84b9036a 0xf0c49d402f8b6a 0xbc7528387111a 0x16d405c87750e5a))) (q (q (w 0x4040078d4507a2 0x289405588c4805f 0x2a1c4ca87230cb2 0x1f3201dceab054a) (w 0x2a1c14087d90462 0x1dd439687131f02 0x35e4713803b0b6a 0x3c01781af035a)) (q (w 0x20c2017c1010c52 0x203c0d68a7b0432 0x24c44a284d50626 0x54007802f1176) (w 0x43148021001a 0x5c01181010026 0x560098021001a 0x1dbc011c0291171))))) (q (q (q (q (w 0x49c0838d830eae 0x13540f340298202 0x4142ae80291262 0x17b42fc800700f6) (w 0x17ac6bc8e27001e 0x123408081071646 0x1dc09381db1576 0xe404983ef0006)) (q (w 0x24012860319d2 0x122c0ed8197006e 0x49c01c8abb0126 0x9540548ce904e6) (w 0x840068015000a 0xe00980010c52 0x2b5c447805d13c5 0x7a40fb81fb03f2))) (q (q (w 0x27c050805b03da 0xf2003c00d015e 0x27f411a8fc30046 0x1c8c39385e51be6) (w 0x4640158ad7006a 0x4ec09e8467005a 0x2a0c12a80a7013e 0x2a4203848b0862)) (q (w 0x18a400980070202 0x3400180210002 0x22c7e18e3a8013 0x35c5448206802b) (w 0x1d944fe872d0ed6 0x404004800f002a 0x123425c848b0862 0x27c09d8a83080e)))) (q (q (q (w 0xc00380a9014e 0x4c01080010c52 0x740c14003801a 0x18a448b88b5162a) (w 0x6dc0d8801f1af2 0x1e00680030002 0xfa42c685e308b9 0x2600f843f1582)) (q (w 0x19b4749850f083d 0x17c07780e107e2 0x1a2c0638816801f 0x18341ee848d0f8e) (w 0x3fc0088cc51d26 0x3c074836f00d2 0x35e429c862700e2 0x169409081010002))) (q (q (w 0x6c4003800914f6 0x3400181b7003e 0x10c2234009802e 0x8cc21584cd198a) (w 0x2c8c09081bb0bd6 0x1804301845f1576 0x2a467480390916 0x340048005032e)) (q (w 0x2cd2003c003000e 0x22e449d880d066e 0x1dbc4fe897714ca 0x4046bc85b50ed6) (w 0xb0c4074009803e 0x240f288bb1262 0x7c53d8101076a 0x4ec04f80a7036e))))))))) (q (q (q (q (q (w 0xe001800d000e 0xa003c05519dd 0x3a5a004c00d037a 0x18040ff80c90c92) (w 0x3cc0b085bd0102 0x6340b780090032 0x400b80070062 0x1e006800b0006)) (q (w 0x24547b384d515bd 0x3a5c3148a6f08ee 0x40400180011c4e 0x3d9c53c400b820e) (w 0x29643148a6f1fba 0x6ac0c9836f0016 0x62408080090166 0x1c0068001002e))) (q (q (w 0x1e001800d0366 0x181c02786191685 0x260e680f302d6 0xc21f808f1cd5) (w 0x704000400b802e 0x239a007c003096a 0x200c4798fd11f6a 0x175c12140119c4e)) (q (w 0x3cc0b5800916a2 0x17741844009839a 0x4e25a82430c92 0x205c40689f90fe9) (w 0x1dfc37b82130182 0x2ec0138c0f0b8a 0x17ac03c83f70516 0x28943e582dd0326)))) (q (q (q (w 0x5841d985ff0dfe 0x86c11586450e46 0x32411b8f8103fe 0x8fc0408013053e) (w 0x3c00580110012 0x4043138071096a 0xc00381bd0002 0xc0d98017001a)) (q (w 0x3d9c5b14007801a 0xdbc32b862914de 0x185423b869b0d2a 0xc71381011d2e) (w 0x318c5b140098002 0x18a45378f67162a 0xc00081b30012 0x260068e270202))) (q (q (w 0x24dc40984d5057d 0x180c2f585ed0c4e 0xe455d848b096a 0x2c8c6748033020e) (w 0x40cb80090152 0x1c0028003001a 0x340dc8e270202 0x6fc00640058006)) (q (w 0x34a002c0050006 0x7e40f481fb0766 0x2bc05380a103d6 0x22002c00d000a) (w 0x6fc00680030372 0x5a2003c00d0006 0x404393852900ea 0x23bc46088131f02))))) (q (q (w 0x260de82a90c4e 0x1c001800100b2 0xc00681bf001a 0xc00480008017) (w 0x2c0c0024001801a 0x425a800b001a 0xc0df80070006 0x3400181b9001a)) (w 0x950036 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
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
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  have u51 := (R u115 Z2594 115)
  have u53 := (R u117 Z2700 117)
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
  have good : Claims4 f s2574920 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3924,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z909 82),(R u115 Z1778 115),(R u117 Z2736 117)⟩,⟨⟨Z307,Z3999,Z307,Z307⟩,(R u55 Z1136 55),Z1997,Z3196⟩,⟨⟨Z498,Z4085,Z498,Z498⟩,(R u18 Z1299 18),(R u98 Z2151 98),Z3546⟩,⟨Z668,Z1513,Z2354,Z3793⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3944 u91 91),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z974 18),(R u98 Z1826 98),Z2794⟩,⟨⟨Z340,Z4025,Z340,Z340⟩,Z1184,Z2028,Z3318⟩,⟨⟨Z532,Z4113,Z532,Z532⟩,(R (R Z1363 u31 31) u59 59),Z2228,Z3613⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1540,Z2375,Z3835⟩⟩,⟨⟨⟨Z146,Z3963,Z146,Z146⟩,Z1025,Z1893,Z2901⟩,⟨⟨(R Z379 u16 16),(R Z4046 u91 91),(R Z379 u16 16),(R Z379 u16 16)⟩,Z1214,Z2056,Z3412⟩,⟨⟨Z622,Z4137,Z622,Z622⟩,(R u60 Z1413 60),Z2283,Z3651⟩,⟨(R u80 Z814 80),(R (R Z1632 u16 16) u64 64),(R (R Z2482 u111 111) u128 128),Z3874⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3982,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1088 18),(R u98 Z1936 98),Z2972⟩,⟨⟨(R u65 Z440 65),Z4066,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1239,(R Z2112 u107 107),Z3465⟩,⟨Z648,Z1481,Z2331,Z3737⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R Z1729 u2 2) 34),(R u115 Z2630 115),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3928,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 (R Z916 u66 66) 82),(R Z1794 u107 107),(R (R (R u117 Z2750 117) u119 119) u125 125)⟩,⟨⟨Z314,(R Z4011 u121 121),Z314,Z314⟩,(R u55 Z1148 55),(R (R Z2009 u111 111) u119 119),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z513,Z4096,Z513,Z513⟩,(R u82 Z1316 82),(R u98 Z2158 98),Z3561⟩,⟨Z678,Z1519,Z2359,Z3800⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3948,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z985 18),(R u98 Z1836 98),(R u63 (R u55 Z2826 55) 63)⟩,⟨⟨Z344,(R Z4031 u121 121),Z344,Z344⟩,Z1192,Z2039,Z3327⟩,⟨⟨(R (R Z561 u91 91) u107 107),(R Z4117 u107 107),(R (R Z561 u91 91) u107 107),(R (R Z561 u91 91) u107 107)⟩,Z1394,(R u60 Z2233 60),Z3617⟩,⟨(R u80 Z755 80),Z1546,Z2380,Z3842⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3967,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u117 Z1053 117),Z1905,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u80 Z399 80),Z4051,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1218,Z2061,Z3432⟩,⟨⟨Z628,Z4146,Z628,Z628⟩,Z1437,(R (R Z2300 u47 47) u61 61),Z3680⟩,⟨(R u80 Z818 80),(R (R Z1654 u95 95) u128 128),(R u34 (R u18 Z2557 18) 34),Z3879⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3986,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1095 18),(R u98 Z1944 98),Z3010⟩,⟨⟨(R u65 Z447 65),Z4070,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1251,(R u34 Z2119 34),Z3491⟩,⟨Z653,(R (R Z1496 u95 95) u125 125),Z2336,Z3756⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1735 98),(R u123 (R u115 Z2640 115) 123),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3933,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z940 u51 51),(R u34 Z1802 34),Z2773⟩,⟨⟨Z320,(R Z4017 u91 91),Z320,Z320⟩,Z1161,Z2015,Z3222⟩,⟨⟨Z520,Z4102,Z520,Z520⟩,(R u82 Z1325 82),Z2174,Z3578⟩,⟨(R u80 Z700 80),Z1529,Z2364,Z3820⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3952,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1000 82),Z1852,(R u55 Z2862 55)⟩,⟨⟨Z348,(R Z4036 u91 91),Z348,Z348⟩,Z1200,Z2043,Z3337⟩,⟨⟨Z575,Z4124,Z575,Z575⟩,Z1400,(R u60 Z2243 60),Z3632⟩,⟨(R u80 Z806 80),Z1551,(R (R Z2456 u47 47) u64 64),Z3859⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3971,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u117 Z1065 117),(R u34 Z1912 34),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u1 Z414 1),Z4055,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1226,Z2067,Z3445⟩,⟨⟨Z633,Z4152,Z633,Z633⟩,Z1452,Z2311,Z3706⟩,⟨(R u80 Z822 80),(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2583 82) 98),Z3897⟩⟩,⟨⟨⟨Z262,Z3991,Z262,Z262⟩,(R u82 Z1113 82),(R u55 Z1964 55),(R Z3016 u121 121)⟩,⟨⟨Z455,(R Z4076 u121 121),Z455,Z455⟩,Z1267,(R u34 Z2128 34),Z3498⟩,⟨Z658,Z1501,Z2341,Z3762⟩,⟨(R u18 Z890 18),(R u98 Z1740 98),(R u60 Z2665 60),(R Z3915 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3940,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z964 u91 91),(R u34 Z1813 34),(R u117 Z2783 117)⟩,⟨⟨Z333,Z4021,Z333,Z333⟩,(R (R Z1179 u95 95) u119 119),Z2020,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z528,Z4106,Z528,Z528⟩,(R u82 Z1334 82),(R (R Z2196 u47 47) u59 59),Z3591⟩,⟨Z724,Z1534,Z2369,Z3825⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3958 u121 121),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1011 82),Z1880,(R u55 Z2869 55)⟩,⟨⟨Z372,(R Z4040 u91 91),Z372,Z372⟩,Z1210,Z2047,Z3380⟩,⟨⟨Z615,(R Z4130 u121 121),Z615,Z615⟩,Z1406,(R (R Z2272 u107 107) u124 124),Z3639⟩,⟨(R u80 Z810 80),(R (R Z1628 u31 31) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3864⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3977,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1081 18),(R u34 Z1922 34),(R u60 Z2966 60)⟩,⟨⟨(R u1 Z423 1),Z4061,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1231,Z2083,Z3460⟩,⟨Z643,(R (R Z1470 u31 31) u61 61),(R (R Z2326 u111 111) u125 125),Z3722⟩,⟨(R u80 Z827 80),(R u98 (R u65 Z1694 65) 98),(R u115 Z2623 115),(R Z3901 u91 91)⟩⟩,⟨⟨⟨Z300,(R Z3995 u107 107),Z300,Z300⟩,Z1126,(R u55 Z1977 55),(R (R u60 (R Z3093 u59 59) 60) u64 64)⟩,⟨⟨(R Z484 u2 2),(R Z4081 u107 107),(R Z484 u2 2),(R Z484 u2 2)⟩,(R u18 Z1290 18),(R u34 Z2135 34),Z3521⟩,⟨Z664,Z1506,Z2345,Z3767⟩,⟨(R u82 Z902 82),Z1751,(R u115 Z2680 115),Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3925,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z910 82),Z1779,(R u117 Z2745 117)⟩,⟨⟨Z308,Z4000,Z308,Z308⟩,(R u55 Z1139 55),(R (R Z2005 u111 111) u119 119),Z3197⟩,⟨⟨Z501,Z4086,Z501,Z501⟩,(R u18 Z1303 18),(R u98 Z2152 98),Z3547⟩,⟨Z669,Z1514,Z2356,Z3794⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3945,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z981 18),(R u98 Z1827 98),Z2805⟩,⟨⟨Z341,Z4026,Z341,Z341⟩,Z1187,Z2029,Z3319⟩,⟨⟨Z536,(R Z4114 u107 107),Z536,Z536⟩,(R (R Z1364 u31 31) u59 59),(R u60 Z2229 60),Z3614⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1541,Z2377,Z3837⟩⟩,⟨⟨⟨Z158,(R Z3964 u91 91),Z158,Z158⟩,Z1037,(R u117 Z1894 117),Z2904⟩,⟨⟨(R u80 Z387 80),(R (R Z4047 u91 91) u121 121),(R u80 Z387 80),(R u80 Z387 80)⟩,Z1215,Z2057,Z3417⟩,⟨⟨Z624,(R Z4138 u121 121),Z624,Z624⟩,(R u60 Z1414 60),Z2285,Z3656⟩,⟨(R u80 Z815 80),(R u80 Z1644 80),Z2488,Z3875⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3983 u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1089 18),(R u98 Z1937 98),(R u60 Z2977 60)⟩,⟨⟨(R u65 Z441 65),Z4067,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1242,(R (R Z2114 u107 107) u121 121),Z3467⟩,⟨Z650,Z1490,Z2332,Z3739⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1730 98),(R u123 (R u115 Z2634 115) 123),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3929 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,Z917,Z1799,(R (R (R u117 Z2752 117) u119 119) u125 125)⟩,⟨⟨Z315,(R Z4012 u121 121),Z315,Z315⟩,(R Z1150 u31 31),(R (R Z2010 u111 111) u119 119),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z516,(R Z4097 u121 121),Z516,Z516⟩,(R u82 Z1319 82),(R u98 Z2160 98),Z3572⟩,⟨Z690,Z1520,Z2361,Z3813⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3949,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z997 82),(R u98 Z1837 98),(R u55 (R (R Z2829 u51 51) u53 53) 55)⟩,⟨⟨Z345,Z4033,Z345,Z345⟩,Z1196,Z2040,Z3328⟩,⟨⟨(R (R Z562 u91 91) u107 107),(R Z4120 u107 107),(R (R Z562 u91 91) u107 107),(R (R Z562 u91 91) u107 107)⟩,Z1395,(R u60 Z2235 60),Z3618⟩,⟨(R (R Z776 u95 95) u111 111),Z1547,Z2381,Z3848⟩⟩,⟨⟨⟨Z194,Z3968,Z194,Z194⟩,(R u117 Z1058 117),(R u34 Z1906 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z406,Z4052,Z406,Z406⟩,Z1223,Z2062,Z3434⟩,⟨⟨Z630,(R Z4147 u121 121),Z630,Z630⟩,(R (R Z1442 u91 91) u124 124),(R (R Z2302 u47 47) u61 61),Z3694⟩,⟨(R u80 Z819 80),Z1659,(R u34 (R u18 Z2560 18) 34),Z3881⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3987,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1103 82),(R u98 Z1948 98),(R (R Z3012 u121 121) u124 124)⟩,⟨⟨(R u65 Z449 65),Z4071,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1256,(R u34 Z2122 34),Z3493⟩,⟨Z654,(R (R Z1497 u95 95) u125 125),Z2337,Z3758⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1736 98),(R (R u115 Z2643 115) u119 119),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3936,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z941 u51 51),(R u34 Z1810 34),(R Z2776 u53 53)⟩,⟨⟨Z323,Z4018,Z323,Z323⟩,Z1167,Z2016,Z3223⟩,⟨⟨Z522,(R Z4103 u107 107),Z522,Z522⟩,(R u82 Z1329 82),(R (R Z2191 u47 47) u59 59),Z3579⟩,⟨(R u80 Z701 80),Z1530,Z2365,Z3821⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3953,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1007 82),Z1854,(R u55 Z2863 55)⟩,⟨⟨Z349,(R Z4037 u91 91),Z349,Z349⟩,Z1202,Z2044,Z3339⟩,⟨⟨(R Z588 u16 16),Z4125,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u60 Z1401 60),Z2262,Z3633⟩,⟨(R u80 Z807 80),Z1552,(R (R Z2457 u16 16) u47 47),Z3860⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3972,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u117 Z1069 117),(R u34 Z1916 34),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z417 1),Z4056,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1227,Z2070,Z3452⟩,⟨⟨Z634,(R Z4162 u121 121),Z634,Z634⟩,Z1453,Z2320,Z3716⟩,⟨(R u80 Z823 80),(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2586 82) 98),Z3898⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3992,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1115 82),(R u55 Z1968 55),(R u60 Z3085 60)⟩,⟨⟨Z459,Z4078,Z459,Z459⟩,(R (R Z1283 u91 91) u121 121),(R u34 Z2131 34),Z3500⟩,⟨Z659,Z1502,Z2342,Z3763⟩,⟨(R u18 Z891 18),(R u98 Z1742 98),(R u60 Z2667 60),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3941,(R u1 Z90 1),(R u1 Z90 1)⟩,Z970,(R u34 Z1814 34),(R u117 Z2787 117)⟩,⟨⟨Z334,Z4022,Z334,Z334⟩,(R (R Z1180 u95 95) u119 119),Z2021,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z529,Z4107,Z529,Z529⟩,Z1337,Z2223,Z3593⟩,⟨Z735,Z1535,Z2370,Z3829⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3960,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1012 82),(R u117 Z1881 117),(R Z2885 u64 64)⟩,⟨⟨(R Z374 u16 16),(R Z4041 u91 91),(R Z374 u16 16),(R Z374 u16 16)⟩,Z1211,Z2051,Z3385⟩,⟨⟨Z618,Z4132,Z618,Z618⟩,(R u60 Z1407 60),(R (R Z2273 u107 107) u124 124),Z3641⟩,⟨(R u80 Z811 80),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z2461 u16 16) u64 64),Z3866⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3978 u121 121),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1082 18),(R u34 Z1923 34),(R u60 Z2968 60)⟩,⟨⟨(R u1 Z424 1),(R Z4062 u121 121),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1234,Z2086,Z3462⟩,⟨Z645,(R (R Z1471 u31 31) u61 61),(R (R Z2328 u111 111) u125 125),Z3724⟩,⟨(R u80 Z829 80),(R u98 (R u65 Z1695 65) 98),(R u115 Z2624 115),Z3902⟩⟩,⟨⟨⟨Z302,(R Z3996 u107 107),Z302,Z302⟩,Z1129,(R Z1980 u47 47),(R (R u60 (R Z3094 u59 59) 60) u64 64)⟩,⟨⟨Z488,(R Z4082 u107 107),Z488,Z488⟩,(R u18 Z1293 18),(R u34 Z2137 34),Z3524⟩,⟨Z665,Z1508,Z2348,Z3769⟩,⟨(R u82 Z903 82),Z1753,(R Z2699 u124 124),Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3926,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z912 82),(R u115 Z1782 115),(R (R (R u117 Z2747 117) u119 119) u125 125)⟩,⟨⟨Z309,Z4009,Z309,Z309⟩,(R u55 Z1142 55),(R Z2007 u119 119),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z504,Z4090,Z504,Z504⟩,(R u18 Z1305 18),(R u98 Z2154 98),Z3553⟩,⟨Z670,Z1515,Z2357,Z3795⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3946,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z983 18),(R u98 Z1828 98),(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨Z342,Z4027,Z342,Z342⟩,Z1190,Z2031,Z3321⟩,⟨⟨Z539,(R Z4115 u107 107),Z539,Z539⟩,(R (R Z1366 u31 31) u59 59),Z2230,Z3615⟩,⟨(R (R Z750 u31 31) u47 47),Z1542,Z2378,Z3840⟩⟩,⟨⟨⟨Z159,Z3965,Z159,Z159⟩,(R Z1046 u53 53),(R u117 Z1898 117),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u80 Z388 80),(R Z4049 u91 91),(R u80 Z388 80),(R u80 Z388 80)⟩,Z1216,Z2059,Z3420⟩,⟨⟨Z626,Z4140,Z626,Z626⟩,Z1415,(R (R Z2297 u47 47) u61 61),Z3661⟩,⟨(R u80 Z816 80),(R u80 Z1646 80),(R (R Z2511 u51 51) u53 53),Z3876⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3984 u91 91),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1093 18),(R u98 Z1942 98),(R u60 Z2978 60)⟩,⟨⟨(R u65 Z443 65),(R Z4068 u107 107),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1247,(R (R Z2116 u107 107) u121 121),Z3488⟩,⟨Z651,(R Z1494 u95 95),Z2333,Z3741⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1731 98),(R u123 (R u115 Z2635 115) 123),(R Z3907 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3930,(R u65 Z29 65),(R u65 Z29 65)⟩,Z922,(R u34 Z1800 34),Z2753⟩,⟨⟨Z317,Z4015,Z317,Z317⟩,Z1156,Z2011,Z3220⟩,⟨⟨Z518,(R Z4098 u121 121),Z518,Z518⟩,(R u82 Z1322 82),(R u98 Z2163 98),Z3574⟩,⟨(R Z694 u16 16),Z1527,Z2362,Z3816⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3950 u107 107),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z998 82),(R u98 Z1839 98),Z2859⟩,⟨⟨Z346,(R Z4034 u91 91),Z346,Z346⟩,Z1197,Z2041,Z3333⟩,⟨⟨(R (R Z563 u91 91) u107 107),(R (R Z4121 u107 107) u121 121),(R (R Z563 u91 91) u107 107),(R (R Z563 u91 91) u107 107)⟩,(R u60 Z1398 60),(R u60 Z2240 60),Z3619⟩,⟨(R u80 Z804 80),Z1549,Z2435,Z3854⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3969,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1063,(R u34 Z1910 34),Z2922⟩,⟨⟨(R u1 Z408 1),Z4053,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1224,Z2063,Z3437⟩,⟨⟨Z631,(R Z4148 u121 121),Z631,Z631⟩,(R (R Z1444 u91 91) u124 124),Z2307,Z3697⟩,⟨(R u80 Z820 80),(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2561 18) 34),Z3895⟩⟩,⟨⟨⟨Z249,Z3988,Z249,Z249⟩,(R u82 Z1107 82),Z1958,(R (R Z3013 u121 121) u124 124)⟩,⟨⟨(R u65 Z450 65),Z4072,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1259,(R u34 Z2125 34),Z3495⟩,⟨Z656,(R (R Z1499 u95 95) u125 125),Z2338,Z3759⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1737 98),Z2647,Z3911⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z3937 u121 121),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u115 Z950 115),(R u34 Z1811 34),(R u117 Z2781 117)⟩,⟨⟨Z330,Z4019,Z330,Z330⟩,(R (R Z1177 u95 95) u119 119),Z2018,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z524,Z4104,Z524,Z524⟩,(R u82 Z1331 82),(R (R Z2193 u47 47) u59 59),Z3582⟩,⟨(R u80 Z713 80),Z1532,Z2367,Z3823⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3954,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1008 82),Z1867,(R u55 Z2865 55)⟩,⟨⟨Z353,(R Z4038 u91 91),Z353,Z353⟩,Z1204,Z2045,Z3341⟩,⟨⟨(R Z590 u16 16),Z4126,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u60 Z1403 60),Z2267,Z3635⟩,⟨(R u80 Z808 80),Z1606,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3861⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3973,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1070,(R u34 Z1917 34),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z420 1),Z4057,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1228,Z2076,Z3456⟩,⟨⟨Z638,Z4164,Z638,Z638⟩,Z1464,(R (R Z2323 u111 111) u125 125),Z3718⟩,⟨(R u80 Z824 80),(R u98 (R u65 Z1689 65) 98),(R u98 (R u82 Z2587 82) 98),Z3899⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3993,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u82 Z1120 82),(R u55 Z1970 55),(R u60 Z3087 60)⟩,⟨⟨Z471,Z4079,Z471,Z471⟩,(R (R Z1285 u91 91) u121 121),(R u34 Z2132 34),Z3505⟩,⟨Z660,Z1503,Z2343,Z3764⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 (R Z1745 u66 66) 98),(R Z2670 u51 51),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3942,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z971 18),(R u34 Z1815 34),(R u117 Z2788 117)⟩,⟨⟨Z335,(R Z4023 u107 107),Z335,Z335⟩,(R (R Z1181 u95 95) u119 119),Z2025,(R Z3228 u125 125)⟩,⟨⟨Z530,Z4110,Z530,Z530⟩,Z1344,Z2224,Z3595⟩,⟨(R (R Z745 u16 16) u31 31),Z1536,Z2371,Z3830⟩⟩,⟨⟨⟨Z139,Z3961,Z139,Z139⟩,Z1021,(R u117 Z1886 117),Z2897⟩,⟨⟨(R Z377 u16 16),(R Z4042 u91 91),(R Z377 u16 16),(R Z377 u16 16)⟩,Z1212,Z2053,Z3395⟩,⟨⟨Z620,Z4133,Z620,Z620⟩,Z1411,(R (R Z2274 u107 107) u124 124),Z3642⟩,⟨(R u80 Z812 80),(R (R (R Z1630 u16 16) u31 31) u64 64),(R u80 Z2476 80),Z3868⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3980,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1083 18),(R u34 Z1924 34),(R u60 Z2969 60)⟩,⟨⟨(R u1 Z426 1),Z4064,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1235,Z2089,Z3463⟩,⟨Z646,(R (R Z1473 u31 31) u61 61),Z2329,Z3733⟩,⟨Z830,(R u34 Z1719 34),(R u123 (R u115 Z2628 115) 123),Z3903⟩⟩,⟨⟨⟨Z304,Z3997,Z304,Z304⟩,Z1130,Z1985,(R (R u60 (R Z3096 u59 59) 60) u64 64)⟩,⟨⟨Z489,Z4083,Z489,Z489⟩,(R u18 Z1296 18),(R u98 Z2145 98),Z3525⟩,⟨Z666,Z1509,Z2349,Z3773⟩,⟨(R u82 Z906 82),Z1764,(R u117 Z2732 117),Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3927,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z914 82),(R u115 Z1791 115),(R (R (R u117 Z2748 117) u119 119) u125 125)⟩,⟨⟨Z310,Z4010,Z310,Z310⟩,(R u55 Z1145 55),(R (R Z2008 u111 111) u119 119),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z512,Z4095,Z512,Z512⟩,(R u18 Z1306 18),(R u98 Z2157 98),Z3560⟩,⟨Z671,Z1516,Z2358,Z3799⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3947,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z984 18),(R u98 Z1829 98),(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨Z343,Z4030,Z343,Z343⟩,Z1191,Z2032,Z3325⟩,⟨⟨Z543,(R Z4116 u107 107),Z543,Z543⟩,(R (R Z1367 u31 31) u59 59),(R u60 Z2231 60),Z3616⟩,⟨(R u80 Z752 80),Z1545,Z2379,Z3841⟩⟩,⟨⟨⟨Z175,Z3966,Z175,Z175⟩,Z1051,Z1900,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u80 Z396 80),Z4050,(R u80 Z396 80),(R u80 Z396 80)⟩,Z1217,Z2060,Z3424⟩,⟨⟨Z627,Z4145,Z627,Z627⟩,Z1432,(R (R Z2299 u47 47) u61 61),Z3670⟩,⟨(R u80 Z817 80),(R u80 Z1649 80),(R u34 (R u18 Z2551 18) 34),Z3878⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3985,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1094 18),(R u98 Z1943 98),Z2990⟩,⟨⟨(R u65 Z446 65),Z4069,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1248,Z2117,Z3489⟩,⟨Z652,(R (R Z1495 u95 95) u125 125),Z2335,Z3745⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1732 98),(R u115 Z2636 115),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3931,(R u65 Z30 65),(R u65 Z30 65)⟩,Z934,(R u34 Z1801 34),Z2767⟩,⟨⟨Z318,Z4016,Z318,Z318⟩,Z1158,Z2013,Z3221⟩,⟨⟨Z519,Z4101,Z519,Z519⟩,(R u82 Z1323 82),Z2166,Z3575⟩,⟨(R Z695 u16 16),Z1528,Z2363,Z3817⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3951,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z999 82),(R u98 Z1841 98),(R u55 Z2860 55)⟩,⟨⟨Z347,(R Z4035 u91 91),Z347,Z347⟩,Z1199,Z2042,Z3335⟩,⟨⟨Z565,(R Z4123 u107 107),Z565,Z565⟩,Z1399,(R u60 Z2242 60),Z3620⟩,⟨(R u80 Z805 80),Z1550,Z2446,Z3858⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z3970 u107 107),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u117 Z1064 117),(R u34 Z1911 34),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u1 Z411 1),(R Z4054 u107 107),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1225,Z2064,Z3439⟩,⟨⟨Z632,Z4151,Z632,Z632⟩,Z1447,Z2309,Z3703⟩,⟨(R u80 Z821 80),(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2577 82) 98),Z3896⟩⟩,⟨⟨⟨Z261,Z3990,Z261,Z261⟩,(R u82 Z1109 82),(R u55 Z1961 55),(R (R Z3015 u121 121) u124 124)⟩,⟨⟨(R u65 Z452 65),Z4075,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1260,(R u34 Z2126 34),Z3496⟩,⟨Z657,Z1500,Z2339,Z3760⟩,⟨(R u18 Z886 18),(R u98 Z1739 98),(R u60 Z2664 60),Z3914⟩⟩⟩,⟨⟨⟨⟨Z88,Z3939,Z88,Z88⟩,(R u115 Z962 115),(R u34 Z1812 34),(R u117 Z2782 117)⟩,⟨⟨Z332,Z4020,Z332,Z332⟩,(R Z1178 u119 119),Z2019,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z525,Z4105,Z525,Z525⟩,(R u82 Z1332 82),(R (R Z2195 u47 47) u59 59),Z3589⟩,⟨Z722,Z1533,Z2368,Z3824⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3957,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1009 82),(R Z1875 u53 53),(R u55 Z2866 55)⟩,⟨⟨Z369,(R (R Z4039 u91 91) u107 107),Z369,Z369⟩,Z1205,Z2046,Z3363⟩,⟨⟨(R Z591 u16 16),Z4129,(R Z591 u16 16),(R Z591 u16 16)⟩,(R u60 Z1404 60),(R (R Z2270 u107 107) u124 124),Z3637⟩,⟨(R u80 Z809 80),Z1617,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3863⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3974,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1077 18),(R u34 Z1918 34),Z2965⟩,⟨⟨(R u1 Z421 1),Z4058,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1229,Z2080,Z3458⟩,⟨⟨Z639,(R Z4166 u121 121),Z639,Z639⟩,(R (R Z1469 u31 31) u61 61),(R (R Z2325 u111 111) u125 125),Z3719⟩,⟨(R u80 Z825 80),(R u98 (R u65 Z1692 65) 98),(R u123 (R u115 Z2622 115) 123),Z3900⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3994,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1121 82),(R u55 Z1974 55),(R (R u60 (R Z3092 u59 59) 60) u64 64)⟩,⟨⟨(R Z483 u2 2),Z4080,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1288,(R u34 Z2134 34),Z3506⟩,⟨Z663,Z1504,Z2344,Z3765⟩,⟨(R u82 Z901 82),Z1746,(R u115 Z2679 115),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3943,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z972 18),Z1824,Z2793⟩,⟨⟨Z336,Z4024,Z336,Z336⟩,Z1182,Z2026,Z3317⟩,⟨⟨Z531,(R Z4111 u121 121),Z531,Z531⟩,(R Z1362 u31 31),(R u60 Z2226 60),Z3596⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1539,Z2374,Z3833⟩⟩,⟨⟨⟨Z141,Z3962,Z141,Z141⟩,Z1023,(R u117 Z1892 117),Z2898⟩,⟨⟨(R Z378 u16 16),(R Z4043 u91 91),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1213,Z2054,Z3399⟩,⟨⟨Z621,Z4134,Z621,Z621⟩,(R u60 Z1412 60),Z2276,Z3644⟩,⟨(R u80 Z813 80),(R (R (R Z1631 u16 16) u31 31) u64 64),(R u80 Z2479 80),Z3873⟩⟩,⟨⟨⟨Z218,Z3981,Z218,Z218⟩,(R u18 Z1087 18),(R u98 Z1932 98),Z2971⟩,⟨⟨(R u65 Z437 65),Z4065,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1236,Z2097,Z3464⟩,⟨Z647,Z1478,Z2330,Z3735⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1720 34),(R u123 (R u115 Z2629 115) 123),Z3904⟩⟩,⟨⟨⟨Z305,Z3998,Z305,Z305⟩,(R u55 Z1133 55),Z1988,Z3177⟩,⟨⟨Z497,Z4084,Z497,Z497⟩,(R u18 Z1297 18),(R u98 Z2148 98),Z3536⟩,⟨Z667,Z1510,Z2351,Z3774⟩,⟨(R u82 Z907 82),(R Z1769 u51 51),(R u117 Z2733 117),(R Z3923 u91 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
