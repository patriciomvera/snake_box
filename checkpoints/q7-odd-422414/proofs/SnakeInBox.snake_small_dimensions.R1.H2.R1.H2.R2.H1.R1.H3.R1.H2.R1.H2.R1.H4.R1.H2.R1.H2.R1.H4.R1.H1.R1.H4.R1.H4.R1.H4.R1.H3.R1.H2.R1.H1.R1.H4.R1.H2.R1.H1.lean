import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2576232 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3342661) (lf 90119) (lf 90119)) (node (lf 1008911880251736208) (lf 16242311282) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 106115557187765) (lf 123709890863261)) (node (node (lf 112710479126669) (lf 95667175669776) (lf 112710479126669) (lf 112710479126669)) (lf 90068884532266470469812234) (lf 1695943) (lf 130307900334251)) (node (node (lf 14161207443) (lf 128653464518686) (lf 14161207443) (lf 14161207443)) (lf 97318524493969) (lf 999912930287337614) (lf 9298262528114529304756)) (node (node (lf 87421711769747) (lf 12483076154) (lf 87421711769747) (lf 87421711769747)) (lf 11437233557518980268054) (lf 14161600663) (lf 3522833))) (node (node (node (lf 1543626759) (lf 3277145) (lf 1543626759) (lf 1543626759)) (lf 10773348927599370633250) (lf 9298023808194401697948) (lf 1827023)) (node (node (lf 43433863536647) (lf 86871619387416) (lf 43433863536647) (lf 43433863536647)) (lf 3288703019) (lf 1663051) (lf 139104396091597)) (node (node (lf 30238247673863) (lf 13825761358) (lf 30238247673863) (lf 30238247673863)) (lf 8855301943827363070096) (lf 132506252353741) (lf 134155989614776)) (node (node (lf 6862900449933387776138) (lf 138551351017536) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 31339772715033) (lf 15101272217) (lf 3473695))) (node (node (node (lf 22541666164743) (lf 3391851) (lf 22541666164743) (lf 22541666164743)) (lf 100617059377319) (lf 1597507) (lf 13060772240729089523746)) (node (node (lf 113811198697607) (lf 138548666662936) (lf 113811198697607) (lf 113811198697607)) (lf 15906349229) (lf 129206509461643) (lf 1085497268139327664)) (node (node (lf 6715326495144419672198) (lf 102266258800686) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 133603213598867) (lf 133604958691475) (lf 2105567)) (node (node (lf 12684861581) (lf 16913031292) (lf 12684861581) (lf 12684861581)) (lf 106115288604825) (lf 121510733439179) (lf 3408175))) (node (node (node (lf 11476770955) (lf 3309943) (lf 11476770955) (lf 11476770955)) (lf 12416524455) (lf 1646787) (lf 15571108006)) (node (node (lf 14026940553) (lf 16107405340) (lf 14026940553) (lf 14026940553)) (lf 792729753094504590) (lf 13758980237) (lf 134156727894194)) (node (node (lf 14563877013) (lf 13087719478) (lf 14563877013) (lf 14563877013)) (lf 12148170901) (lf 16443416787) (lf 3260675)) (node (node (lf 12953313437) (lf 15033213024) (lf 12953313437) (lf 12953313437)) (lf 103366643761306) (lf 53332555767837) (lf 3473723)))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 1204359) (lf 1204359)) (lf 352291) (lf 103916399665309) (lf 9298167940976811344076)) (node (node (lf 918828892453732493) (lf 9664225296) (lf 918828892453732493) (lf 918828892453732493)) (lf 102815948431499) (lf 1646665) (lf 1062978719843958954)) (node (node (lf 7748434236364146507923) (lf 11677319203) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030849681) (lf 53331750412305) (lf 17248985305)) (node (node (lf 102814874558611) (lf 133053390143546) (lf 102814874558611) (lf 102814874558611)) (lf 100617327796375) (lf 118761350283414) (lf 3277079))) (node (node (node (lf 4765048839) (lf 3490139) (lf 4765048839) (lf 4765048839)) (lf 1417385) (lf 1581121) (lf 53332555800657)) (node (node (lf 113809185431691) (lf 100065759117336) (lf 113809185431691) (lf 113809185431691)) (lf 3288702989) (lf 50033081278475) (lf 9298240007368016167116)) (node (node (lf 10268893331) (lf 15033720928) (lf 10268893331) (lf 10268893331)) (lf 63225878470707) (lf 8855446076609906966728) (lf 1711436585663037500)) (node (node (lf 8043618172539877081226) (lf 14631329882) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 106115288719541) (lf 15101272277) (lf 3195173))) (node (node (node (lf 92919001391241) (lf 3178861) (lf 92919001391241) (lf 92919001391241)) (lf 11342766215) (lf 811075) (lf 827491)) (node (node (lf 7600842263877932630150) (lf 95667980976156) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 26941189349415) (lf 8634004080183119200394) (lf 1990771)) (node (node (lf 48929945346057) (lf 113261375242286) (lf 48929945346057) (lf 48929945346057)) (lf 1482805) (lf 133605361344659) (lf 17249050849)) (node (node (lf 1302559) (lf 15369617486) (lf 1302559) (lf 1302559)) (lf 7084382990303170461848) (lf 8191345281055680184474) (lf 3211569))) (node (node (node (lf 11476885643) (lf 3219847) (lf 11476885643) (lf 11476885643)) (lf 15637815465) (lf 1745097) (lf 16175145161)) (node (node (lf 1543675923) (lf 10940039198) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 15906611405) (lf 68727329415221)) (node (node (lf 1269787) (lf 12214640694) (lf 1269787) (lf 1269787)) (lf 16443187381) (lf 14564368533) (lf 3449251)) (node (node (lf 15100797081) (lf 133055940280416) (lf 15100797081) (lf 15100797081)) (lf 35738222026797) (lf 123709890978005) (lf 3326269)))) (node (node (node (node (lf 1335435) (lf 3490127) (lf 1335435) (lf 1335435)) (lf 1400995) (lf 139100906021021) (lf 9298167940976408625308)) (node (node (lf 25840603766799) (lf 123154966773776) (lf 25840603766799) (lf 25840603766799)) (lf 129205167055019) (lf 5973286921) (lf 68726792478765)) (node (node (lf 86321931657363) (lf 12482723875) (lf 86321931657363) (lf 86321931657363)) (lf 106114751733905) (lf 123709085573325) (lf 16443449529)) (node (node (lf 120409073885339) (lf 113262583201856) (lf 120409073885339) (lf 120409073885339)) (lf 828762948696850582) (lf 53332287332377) (lf 3277083))) (node (node (node (lf 10134610055) (lf 3408225) (lf 10134610055) (lf 10134610055)) (lf 1876141) (lf 175926223011888) (lf 193520556769360)) (node (node (lf 96217938927759) (lf 113259898847256) (lf 96217938927759) (lf 96217938927759)) (lf 11879686315) (lf 120410416455883) (lf 9298240007367613317292)) (node (node (lf 12282175639) (lf 15704809578) (lf 12282175639) (lf 12282175639)) (lf 102816619602099) (lf 8855446076609772716176) (lf 139104664527069)) (node (node (lf 10478164998020038606868) (lf 1876163) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 106115288719513) (lf 1794139) (lf 3326245))) (node (node (node (lf 1138699) (lf 3482023) (lf 1138699) (lf 1138699)) (lf 12282290311) (lf 1859779) (lf 1908965)) (node (node (lf 1187857) (lf 10469531676) (lf 1187857) (lf 1187857)) (lf 1360113478899417102) (lf 5436448843) (lf 7718330451)) (node (node (lf 10330573011789929414664) (lf 15369355310) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 4094107701) (lf 7852433491) (lf 2105537)) (node (node (lf 157232243359766) (lf 138552290541646) (lf 157232243359766) (lf 157232243359766)) (lf 1414163272302936090) (lf 999919527894007962) (lf 3309875))) (node (node (node (lf 9887797121270329483274) (lf 3506557) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 8560118009301034123400) (lf 1876181) (lf 16175145161)) (node (node (lf 5570256915) (lf 105563719991326) (lf 5570256915) (lf 5570256915)) (lf 35737416605713) (lf 44535523139599) (lf 16443662549)) (node (node (lf 50029725442059) (lf 133053121708086) (lf 50029725442059) (lf 50029725442059)) (lf 1499191) (lf 14967054547) (lf 3383707)) (node (node (lf 10537345169) (lf 1966309) (lf 10537345169) (lf 10537345169)) (lf 35738221977629) (lf 139103053766869) (lf 3473729)))) (node (node (node (node (lf 873787397950750854) (lf 3277139) (lf 873787397950750854) (lf 873787397950750854)) (lf 827433) (lf 139101174472861) (lf 15101321375)) (node (node (lf 43432789794827) (lf 16107307024) (lf 43432789794827) (lf 43432789794827)) (lf 8633913991695816810658) (lf 14564335817) (lf 132507057873069)) (node (node (lf 1237015) (lf 1597475) (lf 1237015) (lf 1237015)) (lf 7084346957107568115856) (lf 132505178595529) (lf 15638143161)) (node (node (lf 120407194820747) (lf 15369502784) (lf 120407194820747) (lf 120407194820747)) (lf 35737953558581) (lf 1777877) (lf 3522845))) (node (node (node (lf 13355901063) (lf 3162467) (lf 13355901063) (lf 13355901063)) (lf 30239724216359) (lf 17248559293) (lf 17248821469)) (node (node (lf 113810124955787) (lf 15369175064) (lf 113810124955787) (lf 113810124955787)) (lf 12685025453) (lf 120410282221707) (lf 132507057660081)) (node (node (lf 100615985488007) (lf 16241680498) (lf 100615985488007) (lf 100615985488007)) (lf 133602810945683) (lf 12470512450370236071954) (lf 1153060609204256956)) (node (node (lf 14832345243) (lf 1966275) (lf 14832345243) (lf 14832345243)) (lf 12416639129) (lf 12765561280206010400794) (lf 3162411))) (node (node (node (lf 2885902347) (lf 3342709) (lf 2885902347) (lf 2885902347)) (lf 3825541159) (lf 696397) (lf 15638225063)) (node (node (lf 9731956873) (lf 123155772080156) (lf 9731956873) (lf 9731956873)) (lf 97318524477583) (lf 7315496973) (lf 134706483716275)) (node (node (lf 10268893321) (lf 138550143057966) (lf 10268893321) (lf 10268893321)) (lf 7852236853) (lf 6241820693) (lf 3162371)) (node (node (lf 87421577519247) (lf 128657491050586) (lf 87421577519247) (lf 87421577519247)) (lf 102816351084699) (lf 68725987057755) (lf 3522871))) (node (node (node (lf 95118293049483) (lf 85771570872336) (lf 95118293049483) (lf 95118293049483)) (lf 32438747488267) (lf 13893181639) (lf 1630362445917470794)) (node (node (lf 12013707411) (lf 119857371365406) (lf 12013707411) (lf 12013707411)) (lf 106114751783085) (lf 1504245711217672206) (lf 16980549845)) (node (node (lf 50031738740763) (lf 13087752250) (lf 50031738740763) (lf 50031738740763)) (lf 3825655831) (lf 14967054487) (lf 3244301)) (node (node (lf 12953264273) (lf 16913309820) (lf 12953264273) (lf 12953264273)) (lf 68723839311901) (lf 139103053766813) (lf 3178821))))) (node (node (node (node (node (lf 155655) (lf 3162439) (lf 155655) (lf 155655)) (node (lf 1008911880251703440) (lf 16913399932) (lf 1008911880251703440) (lf 1008911880251703440)) (lf 106115557187757) (lf 139103322218653)) (node (node (lf 112711552868493) (lf 100065222246416) (lf 112711552868493) (lf 112711552868493)) (lf 102816082665643) (lf 13893165191) (lf 129758144512202)) (node (node (lf 12013756563) (lf 16107421726) (lf 12013756563) (lf 12013756563)) (lf 132503030849705) (lf 1712209) (lf 942135)) (node (node (lf 87421711769739) (lf 15369453626) (lf 87421711769739) (lf 87421711769739)) (lf 101717107957927) (lf 14966907031) (lf 3424531))) (node (node (node (lf 4764852231) (lf 3359067) (lf 4764852231) (lf 4764852231)) (lf 1384611) (lf 9298023808194401632412) (lf 1826975)) (node (node (lf 43433863667727) (lf 10200834072) (lf 43433863667727) (lf 43433863667727)) (lf 4094009387) (lf 50033081294923) (lf 139104396091565)) (node (node (lf 10256632912558071889926) (lf 14630469667) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 1466419) (lf 132505178579089) (lf 140753059381432)) (node (node (lf 8043492070650799079562) (lf 13825065027) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 35737953542169) (lf 1777865) (lf 3490079))) (node (node (node (lf 9740205152083120300038) (lf 3457387) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 11745435815) (lf 581699) (lf 13060808269526108487714)) (node (node (lf 113811198828687) (lf 86871887822876) (lf 113811198828687) (lf 113811198828687)) (lf 15906218125) (lf 129207314768011) (lf 1153054011597390000)) (node (node (lf 1253401) (lf 105564793733166) (lf 1253401) (lf 1253401)) (lf 6863008549520194945170) (lf 16309248211) (lf 2097374)) (node (node (lf 14832607389) (lf 119860592590926) (lf 14832607389) (lf 14832607389)) (lf 12953526441) (lf 121510733373595) (lf 3457327))) (node (node (node (lf 10403045515) (lf 3342711) (lf 10403045515) (lf 10403045515)) (lf 11342766217) (lf 1679555) (lf 15570878630)) (node (node (lf 14027202705) (lf 133051376877596) (lf 14027202705) (lf 14027202705)) (lf 96768768688270) (lf 14832771277) (lf 134156727763122)) (node (node (lf 12416393353) (lf 113261912113206) (lf 12416393353) (lf 12416393353)) (lf 16443154611) (lf 14295916693) (lf 3293443)) (node (node (lf 15100797085) (lf 15369764960) (lf 15100797085) (lf 15100797085)) (lf 102816283967642) (lf 68725987057741) (lf 3506491)))) (node (node (node (node (lf 1335431) (lf 3359055) (lf 1335431) (lf 1335431)) (lf 417827) (lf 139100906021045) (lf 8265136760400524181660)) (node (node (lf 1171471) (lf 13087408144) (lf 1171471) (lf 1171471)) (lf 129205167038635) (lf 5973286983) (lf 129207784521898)) (node (node (lf 1220629) (lf 11678277678) (lf 1220629) (lf 1220629)) (lf 106114751766673) (lf 53331750395921) (lf 17248985273)) (node (node (lf 120407060603027) (lf 138550948364346) (lf 120407060603027) (lf 120407060603027)) (lf 828762948696850582) (lf 122060287819926) (lf 3424537))) (node (node (node (lf 79187223900077411688054791) (lf 3539291) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1482921) (lf 35738222010417) (lf 1585320401323098192)) (node (node (lf 87420906365063) (lf 102264782405656) (lf 87420906365063) (lf 87420906365063)) (lf 7315267629) (lf 58829174300683) (lf 9298240007368016167084)) (node (node (lf 10671562903) (lf 1335397) (lf 10671562903) (lf 10671562903)) (lf 63225878437907) (lf 8265082710607389065360) (lf 1711436585662906428)) (node (node (lf 1286173) (lf 15033172035) (lf 1286173) (lf 1286173)) (lf 101717107974297) (lf 14564368537) (lf 3227941))) (node (node (node (lf 900803498022609030) (lf 3244397) (lf 900803498022609030) (lf 900803498022609030)) (lf 100617059360903) (lf 1630403) (lf 893029)) (node (node (lf 7600842271574581174410) (lf 100066027552796) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 26941189349391) (lf 8634058123378647646346) (lf 7852679251)) (node (node (lf 48932092846101) (lf 119858445107246) (lf 48932092846101) (lf 48932092846101)) (lf 4094074931) (lf 8929206032956583854226) (lf 17249050817)) (node (node (lf 17044242358287) (lf 128656685744206) (lf 17044242358287) (lf 17044242358287)) (lf 1531963) (lf 999920078253867162) (lf 3244337))) (node (node (node (lf 13624369291) (lf 3375485) (lf 13624369291) (lf 13624369291)) (lf 12416524425) (lf 1876169) (lf 16175145129)) (node (node (lf 1812127763) (lf 95668115193886) (lf 1812127763) (lf 1812127763)) (lf 35737416622125) (lf 14832738445) (lf 13724904574675183108148)) (node (node (lf 32437673631771) (lf 15369420854) (lf 32437673631771) (lf 32437673631771)) (lf 12685058197) (lf 16443482325) (lf 3482023)) (node (node (lf 12953313425) (lf 138553498501216) (lf 12953313425) (lf 12953313425)) (lf 35738222026781) (lf 123709890977997) (lf 3350935)))) (node (node (node (node (lf 1597579) (lf 3539279) (lf 1597579) (lf 1597579)) (lf 1466531) (lf 139101174472885) (lf 15101321435)) (node (node (lf 43432789811215) (lf 9664503824) (lf 43432789811215) (lf 43432789811215)) (lf 129204361715851) (lf 14027399367) (lf 13429720636300764741676)) (node (node (lf 954862087250813074) (lf 12483584058) (lf 954862087250813074) (lf 954862087250813074)) (lf 132504104607913) (lf 132505178595533) (lf 17248887001)) (node (node (lf 102815008776339) (lf 119859653066816) (lf 102815008776339) (lf 102815008776339)) (lf 101167352037526) (lf 53332287234073) (lf 3293467))) (node (node (node (lf 11208351879) (lf 3490145) (lf 11208351879) (lf 11208351879)) (lf 1876149) (lf 175926222979120) (lf 123710025212121)) (node (node (lf 113810124972175) (lf 119856968712216) (lf 113810124972175) (lf 113810124972175)) (lf 12684992683) (lf 129206509478091) (lf 132507057856721)) (node (node (lf 100615985488019) (lf 1966115) (lf 100615985488019) (lf 100615985488019)) (lf 100617462112403) (lf 1728595) (lf 139104664527037)) (node (node (lf 10478164998020038606860) (lf 15704342595) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 12953526455) (lf 51133398278219) (lf 3162407))) (node (node (node (lf 1006739467) (lf 3391859) (lf 1006739467) (lf 1006739467)) (lf 6715398561535624495238) (lf 630857) (lf 1941733)) (node (node (lf 10035389073414974177288) (lf 13087506460) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 1360113478899384334) (lf 6241755211) (lf 7718199347)) (node (node (lf 10330573028832560988180) (lf 128654538260526) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 3825639445) (lf 6241853525) (lf 17248952545)) (node (node (lf 157232243359758) (lf 123159932829786) (lf 157232243359758) (lf 157232243359758)) (lf 1414162721943142426) (lf 1810525) (lf 3359031))) (node (node (node (lf 9887797121271134789642) (lf 3539325) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1400875) (lf 1026937276964864194) (lf 16175145129)) (node (node (lf 5570453523) (lf 10603749406) (lf 5570453523) (lf 5570453523)) (lf 35737416572945) (lf 1504246261309063238) (lf 16443662517)) (node (node (lf 50031738724379) (lf 138550679928886) (lf 50031738724379) (lf 50031738724379)) (lf 3825655859) (lf 14564352199) (lf 3457287)) (node (node (lf 12953297049) (lf 16241279077) (lf 12953297049) (lf 12953297049)) (lf 68723839311925) (lf 121510733455517) (lf 3506497)))) (node (node (node (node (lf 1105927) (lf 3293523) (lf 1105927) (lf 1105927)) (lf 434221) (lf 139100905971869) (lf 1827035)) (node (node (lf 43433863536651) (lf 133050571571216) (lf 43433863536651) (lf 43433863536651)) (lf 8633859947400709554314) (lf 15638077641) (lf 139104127639757)) (node (node (lf 17044108140563) (lf 1335363) (lf 17044108140563) (lf 17044108140563)) (lf 8855234388183685070992) (lf 114912858284177) (lf 140753864818904)) (node (node (lf 120409073901723) (lf 128655746220096) (lf 120409073901723) (lf 120409073901723)) (lf 31339772813337) (lf 14564368537) (lf 3359007))) (node (node (node (lf 13356032135) (lf 3309923) (lf 13356032135) (lf 13356032135)) (lf 30239724199943) (lf 12953526449) (lf 17248821457)) (node (node (lf 113811198697611) (lf 128653061865496) (lf 113811198697611) (lf 113811198697611)) (lf 11879686285) (lf 129206375243915) (lf 132506789224625)) (node (node (lf 10671546503) (lf 16912449571) (lf 10671546503) (lf 10671546503)) (lf 102816619585683) (lf 14698586323) (lf 1153060609204125884)) (node (node (lf 121506572230805) (lf 16241279043) (lf 121506572230805) (lf 121506572230805)) (lf 106115288703129) (lf 1558296054712647706) (lf 3309867))) (node (node (node (lf 5033385995) (lf 3162487) (lf 5033385995) (lf 5033385995)) (lf 3825606697) (lf 827469) (lf 15637995687)) (node (node (lf 11879456911) (lf 10469810204) (lf 11879456911) (lf 11879456911)) (lf 96218744414351) (lf 14027432139) (lf 134706483585203)) (node (node (lf 12416393367) (lf 102266795671606) (lf 12416393367) (lf 12416393367)) (lf 7852171285) (lf 7852433429) (lf 3187075)) (node (node (lf 999886538786652302) (lf 16107913306) (lf 999886538786652302) (lf 999886538786652302)) (lf 846779546229620890) (lf 53332555816989) (lf 3211577))) (node (node (node (lf 112710479093899) (lf 86871082516496) (lf 112710479093899) (lf 112710479093899)) (lf 58827831894059) (lf 13893181639) (lf 1630362445917470762)) (node (node (lf 14161191059) (lf 123155906297886) (lf 14161191059) (lf 14161191059)) (lf 97318524526737) (lf 999913480378728646) (lf 16980549813)) (node (node (lf 50031738707987) (lf 113262180548666) (lf 50031738707987) (lf 50031738707987)) (lf 3691405351) (lf 14564253847) (lf 3326221)) (node (node (lf 864778000343957648) (lf 16108044394) (lf 864778000343957648) (lf 864778000343957648)) (lf 68723570810909) (lf 139103322218709) (lf 3195205))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3211591) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 1008911880117485712) (lf 138554706460786) (lf 1008911880117485712) (lf 1008911880117485712)) (lf 106115557187741) (lf 139103053717661)) (node (node (lf 112711552966797) (lf 102264245534736) (lf 112711552966797) (lf 112711552966797)) (lf 96218878664843) (lf 13893165191) (lf 129758144512170)) (node (node (lf 14161240211) (lf 133051511095326) (lf 14161240211) (lf 14161240211)) (lf 106114751783057) (lf 53331750412365) (lf 25099649078)) (node (node (lf 102815008792731) (lf 128655343566906) (lf 102815008792731) (lf 102815008792731)) (lf 101717107957911) (lf 122060287918278) (lf 3277077))) (node (node (node (lf 2617434119) (lf 3391835) (lf 2617434119) (lf 2617434119)) (lf 1417379) (lf 9298010295745849426076) (lf 14966972575)) (node (node (lf 87420906365067) (lf 10939990040) (lf 87420906365067) (lf 87420906365067)) (lf 7315234859) (lf 58829174317131) (lf 132507057627309)) (node (node (lf 87421443301523) (lf 14631067738) (lf 87421443301523) (lf 87421443301523)) (lf 32439284441139) (lf 132506252353737) (lf 2072701)) (node (node (lf 8043618172539944263826) (lf 13826023502) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 35737953443865) (lf 14564270233) (lf 3522847))) (node (node (node (lf 9740205152083657170950) (lf 3506539) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 100616656707719) (lf 614467) (lf 16309379299)) (node (node (lf 6420178585566483398790) (lf 10469269532) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 8707709976289488486540) (lf 8634058124478226456770) (lf 1153054011328954544)) (node (node (lf 31337759301653) (lf 11677491246) (lf 31337759301653) (lf 31337759301653)) (lf 8929043885775664726162) (lf 14698569875) (lf 2105597)) (node (node (lf 121508719730837) (lf 123159127523406) (lf 121508719730837) (lf 121508719730837)) (lf 12953526425) (lf 122610245001371) (lf 3506479))) (node (node (node (lf 11476787339) (lf 3449251) (lf 11476787339) (lf 11476787339)) (lf 15637749927) (lf 1745091) (lf 15168225446)) (node (node (lf 7674638247921714299016) (lf 138548935098396) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 96768768655502) (lf 15906513101) (lf 133605831098546)) (node (node (lf 14564139161) (lf 119858981978166) (lf 14564139161) (lf 14564139161)) (lf 12685090997) (lf 14832836821) (lf 3326211)) (node (node (lf 10671562897) (lf 128657893703776) (lf 10671562897) (lf 10671562897)) (lf 1548349) (lf 53332555702301) (lf 3522875)))) (node (node (node (node (lf 1597575) (lf 3408207) (lf 1597575) (lf 1597575)) (lf 811043) (lf 103916399599773) (lf 9298167940976811344028)) (node (node (lf 17043571204107) (lf 113259361976336) (lf 17043571204107) (lf 17043571204107)) (lf 129204227498123) (lf 4899528713) (lf 1941613)) (node (node (lf 15944596496403) (lf 12214255651) (lf 15944596496403) (lf 15944596496403)) (lf 132504104607917) (lf 53331750363153) (lf 16443580633)) (node (node (lf 102814874558603) (lf 12885450816) (lf 102814874558603) (lf 102814874558603)) (lf 101167352135846) (lf 122059885166742) (lf 3522841))) (node (node (node (lf 11208302727) (lf 3318163) (lf 11208302727) (lf 11208302727)) (lf 1876137) (lf 1441187618913452080) (lf 193520556802136)) (node (node (lf 96216999387271) (lf 105563317338136) (lf 96216999387271) (lf 96216999387271)) (lf 7315365933) (lf 58829979607051) (lf 8855504637150434525356)) (node (node (lf 100615582834823) (lf 1876131) (lf 100615582834823) (lf 100615582834823)) (lf 92487031301390908245950482) (lf 8855446076609906966672) (lf 1711436585126035516)) (node (node (lf 33537051025429) (lf 15033983072) (lf 33537051025429) (lf 33537051025429)) (lf 12416639157) (lf 15101272265) (lf 3260709))) (node (node (node (lf 900812294115631238) (lf 3309933) (lf 900812294115631238) (lf 900812294115631238)) (lf 12282355879) (lf 1663171) (lf 958565)) (node (node (lf 7600842271574581174406) (lf 102265050841116) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 26941189316623) (lf 8634058124478159274122) (lf 7852679219)) (node (node (lf 48932092846089) (lf 123156980039726) (lf 48932092846089) (lf 48932092846089)) (lf 3557187605) (lf 1744981) (lf 2105585)) (node (node (lf 1288046537603203086) (lf 16107814990) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 1414163272303001642) (lf 999920078253801626) (lf 3326257))) (node (node (node (lf 13624500363) (lf 3391869) (lf 13624500363) (lf 13624500363)) (lf 15637881001) (lf 1745101) (lf 1908937)) (node (node (lf 5570224147) (lf 100066161770526) (lf 5570224147) (lf 5570224147)) (lf 35737416622121) (lf 8707854109071898132620) (lf 13724936101521842143284)) (node (node (lf 50029859676187) (lf 128655075131446) (lf 50029859676187) (lf 50029859676187)) (lf 16443220149) (lf 16443416725) (lf 3514795)) (node (node (lf 15100797073) (lf 15705350250) (lf 15100797073) (lf 15100797073)) (lf 68723839311931) (lf 139103322218715) (lf 3375425)))) (node (node (node (node (lf 1335443) (lf 3211601) (lf 1335443) (lf 1335443)) (lf 1859747) (lf 106115557073053) (lf 1843423)) (node (node (lf 43433863553039) (lf 15369109520) (lf 43433863553039) (lf 43433863553039)) (lf 129205167022219) (lf 14564270279) (lf 139104396091627)) (node (node (lf 954862087519248530) (lf 12885426211) (lf 954862087519248530) (lf 954862087519248530)) (lf 132503030800529) (lf 114912858316945) (lf 17248886969)) (node (node (lf 120407194820755) (lf 123158187999296) (lf 120407194820755) (lf 120407194820755)) (lf 100617260679318) (lf 1549287205720621080) (lf 3391773))) (node (node (node (lf 13355835527) (lf 3514795) (lf 13355835527) (lf 13355835527)) (lf 1026919682631073954) (lf 106115557171377) (lf 15101321425)) (node (node (lf 113811198713999) (lf 123155503644696) (lf 113811198713999) (lf 113811198713999)) (lf 11611234445) (lf 113813212455051) (lf 132507057856689)) (node (node (lf 10671546515) (lf 1966243) (lf 10671546515) (lf 10671546515)) (lf 133602945179827) (lf 63228026200147) (lf 139104664395965)) (node (node (lf 10537361557) (lf 15705071722) (lf 10537361557) (lf 10537361557)) (lf 101717107875993) (lf 51133398212635) (lf 3211559))) (node (node (node (lf 2885787659) (lf 3277173) (lf 2885787659) (lf 2885787659)) (lf 1384489) (lf 696393) (lf 2007269)) (node (node (lf 10035389090457605750792) (lf 113260167282716) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1360112928808026126) (lf 7315529805) (lf 13651113095330339110962)) (node (node (lf 10330573028832560988168) (lf 16107552814) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 7852204085) (lf 7852466261) (lf 17248952513)) (node (node (lf 157232243326990) (lf 14630559834) (lf 157232243326990) (lf 157232243326990)) (lf 103916399648939) (lf 53332555817045) (lf 3424567))) (node (node (node (lf 86321394720907) (lf 3383707) (lf 86321394720907) (lf 86321394720907)) (lf 32438747504683) (lf 1630279) (lf 15638012073)) (node (node (lf 82814444134824463330082835) (lf 13087522846) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11215841098488869093392) (lf 1504246261309063182) (lf 139104664576213)) (node (node (lf 50029859659795) (lf 105565599039546) (lf 50029859659795) (lf 50029859659795)) (lf 31339772698647) (lf 14564352151) (lf 3178761)) (node (node (lf 15100780697) (lf 16242221170) (lf 15100780697) (lf 15100780697)) (lf 35738221912093) (lf 139103053766861) (lf 3522881)))) (node (node (node (node (lf 2617319431) (lf 3178841) (lf 2617319431) (lf 2617319431)) (lf 827437) (lf 139100905906333) (lf 14967070927)) (node (node (lf 25840603750407) (lf 138548129792016) (lf 25840603750407) (lf 25840603750407)) (lf 8633913990596238000266) (lf 15638143177) (lf 139104127639725)) (node (node (lf 17044108140551) (lf 1597603) (lf 17044108140551) (lf 17044108140551)) (lf 8855301943827497320592) (lf 132506252353743) (lf 140753864818872)) (node (node (lf 120409073868947) (lf 16107700288) (lf 120409073868947) (lf 120409073868947)) (lf 35737953558569) (lf 15101272265) (lf 3408159))) (node (node (node (lf 7305658333200028598407) (lf 3342691) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10846928735012546469922) (lf 17248559281) (lf 9445746397716005191888)) (node (node (lf 96217938911367) (lf 16107372568) (lf 96217938911367) (lf 96217938911367)) (lf 15906250925) (lf 129207314800843) (lf 1153054011597586640)) (node (node (lf 12282224791) (lf 16912769148) (lf 12282224791) (lf 12282224791)) (lf 133603213631667) (lf 16309199059) (lf 1153060608667254972)) (node (node (lf 121508719730843) (lf 16241942642) (lf 121508719730843) (lf 121508719730843)) (lf 12953526453) (lf 1558296054712582170) (lf 3326251))) (node (node (node (lf 9597722763) (lf 3252619) (lf 9597722763) (lf 9597722763)) (lf 3825541129) (lf 827477) (lf 15235342503)) (node (node (lf 14026940559) (lf 15369207836) (lf 14026940559) (lf 14026940559)) (lf 792729753094504590) (lf 14832738507) (lf 133605898215603)) (node (node (lf 14563877015) (lf 105565330604086) (lf 14563877015) (lf 14563877015)) (lf 12416622771) (lf 14564368595) (lf 3195139)) (node (node (lf 10671595673) (lf 133055537627226) (lf 10671595673) (lf 10671595673)) (lf 103366643826858) (lf 68725718605853) (lf 3359035))) (node (node (node (lf 112711552835723) (lf 9663963152) (lf 112711552835723) (lf 112711552835723)) (lf 58827831861259) (lf 1646791) (lf 1630361895557480490)) (node (node (lf 10403111059) (lf 10604027934) (lf 10403111059) (lf 10403111059)) (lf 132503030849709) (lf 999913480378728590) (lf 16443416757)) (node (node (lf 85231410240267290920763402) (lf 119859250413626) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 3691405335) (lf 14967005383) (lf 3457297)) (node (node (lf 1008893188419813520) (lf 133056611369066) (lf 1008893188419813520) (lf 1008893188419813520)) (lf 68723570745373) (lf 123709890928797) (lf 3260741))))) (node (node (node (node (node (lf 1138823) (lf 3342663) (lf 1138823) (lf 1138823)) (lf 319523) (lf 139101174472891) (lf 139103053652125)) (node (node (lf 918828891648401546) (lf 105562780467216) (lf 918828891648401546) (lf 918828891648401546)) (lf 129204361732267) (lf 1630343) (lf 129758144315562)) (node (node (lf 14161436819) (lf 138549069316126) (lf 14161436819) (lf 14161436819)) (lf 132504104607919) (lf 53331750412361) (lf 17248985321)) (node (node (lf 120407194837147) (lf 16107651130) (lf 120407194837147) (lf 120407194837147)) (lf 101717107859607) (lf 122060287918230) (lf 3326229))) (node (node (node (lf 4764917767) (lf 3473755) (lf 4764917767) (lf 4764917767)) (lf 1482915) (lf 9298023808193998979228) (lf 1843297)) (node (node (lf 96216999387275) (lf 95667712540696) (lf 96216999387275) (lf 96216999387275)) (lf 4094042157) (lf 58829979639883) (lf 139104127393965)) (node (node (lf 100615582834835) (lf 15033172003) (lf 100615582834835) (lf 100615582834835)) (lf 32439284424723) (lf 132505178546321) (lf 1711436585663037532)) (node (node (lf 8043618172539944263818) (lf 14630469699) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 11511025036863824265240) (lf 1777817) (lf 3178789))) (node (node (node (lf 84122371432583) (lf 3539307) (lf 84122371432583) (lf 84122371432583)) (lf 12282306727) (lf 680003) (lf 8929278099347788546210)) (node (node (lf 7600770206283894702214) (lf 10940022812) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1433647) (lf 8043708269824413548682) (lf 9445818463007429755056)) (node (node (lf 31337759301641) (lf 13087653934) (lf 31337759301641) (lf 31337759301641)) (lf 8929061900174174208146) (lf 16309182611) (lf 17249050865)) (node (node (lf 8117414155484147122316) (lf 13825253454) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12416524441) (lf 999920078253867210) (lf 3522863))) (node (node (node (lf 13624270987) (lf 3187075) (lf 13624270987) (lf 13624270987)) (lf 12416589993) (lf 1679561) (lf 1974505)) (node (node (lf 1204243) (lf 10603487262) (lf 1204243) (lf 1204243)) (lf 96218677297294) (lf 14027432077) (lf 2007157)) (node (node (lf 7969822186296669536392) (lf 123157516910646) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12416622741) (lf 16443449557) (lf 3350935)) (node (node (lf 12953313433) (lf 16107962464) (lf 12953313433) (lf 12953313433)) (lf 35738222026805) (lf 68725987057693) (lf 3277117)))) (node (node (node (node (lf 1204363) (lf 3457359) (lf 1204363) (lf 1204363)) (lf 1368227) (lf 139100906021037) (lf 9298167940976811278492)) (node (node (lf 43431850270727) (lf 119856431841296) (lf 43431850270727) (lf 43431850270727)) (lf 102816082649227) (lf 5973352521) (lf 68726792478797)) (node (node (lf 10182981059645553156114) (lf 12215148598) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 132503030833297) (lf 12396576851988690042896) (lf 16443580601)) (node (node (lf 120407060603019) (lf 13087801408) (lf 120407060603019) (lf 120407060603019)) (lf 101167352135830) (lf 1777753) (lf 3244315))) (node (node (node (lf 13355786375) (lf 3375457) (lf 13355786375) (lf 13355786375)) (lf 1482925) (lf 175926223011896) (lf 193520556802128)) (node (node (lf 113809185431687) (lf 13087473688) (lf 113809185431687) (lf 113809185431687)) (lf 7315234829) (lf 99740291179273090748661770) (lf 9298226494919463764140)) (node (node (lf 10268893319) (lf 15704342563) (lf 10268893319) (lf 10268893319)) (lf 92487031319405306755432466) (lf 8855446076609906933904) (lf 141304224653501)) (node (node (lf 51131384569877) (lf 1597541) (lf 51131384569877) (lf 51131384569877)) (lf 106115288719529) (lf 15101272217) (lf 3309861))) (node (node (node (lf 900812294652502150) (lf 3285391) (lf 900812294652502150) (lf 900812294652502150)) (lf 11745419399) (lf 1728707) (lf 1876195)) (node (node (lf 7600842271574514024582) (lf 105563585773596) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 1360113478899417126) (lf 1679437) (lf 64329148424243)) (node (node (lf 10330428896601853558792) (lf 11677769774) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 7852171315) (lf 5973385299) (lf 2105569)) (node (node (lf 1288046537603203086) (lf 133054732320846) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 1414163272303001626) (lf 990912328639266970) (lf 3162419))) (node (node (node (lf 7453250302387237781643) (lf 3416479) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15637749897) (lf 1876173) (lf 1908905)) (node (node (lf 3422773267) (lf 102265185058846) (lf 3422773267) (lf 3422773267)) (lf 35737416622097) (lf 1695823) (lf 16980549875)) (node (node (lf 50029725442067) (lf 16107618358) (lf 50029725442067) (lf 50029725442067)) (lf 9002857885867424759956) (lf 9003002018649834406036) (lf 3547567)) (node (node (lf 15101075615) (lf 1966181) (lf 15101075615) (lf 15101075615)) (lf 68723570860061) (lf 123709890977949) (lf 3408193)))) (node (node (node (node (lf 1597587) (lf 3162451) (lf 1597587) (lf 1597587)) (lf 434217) (lf 139101174472877) (lf 15101321423)) (node (node (lf 25840603750411) (lf 128652524994576) (lf 25840603750411) (lf 25840603750411)) (lf 6862972516324592599178) (lf 15638012103) (lf 132507057873101)) (node (node (lf 954862087519273109) (lf 12886237248) (lf 954862087519273109) (lf 954862087519273109)) (lf 132504104607889) (lf 123709085573321) (lf 17248755897)) (node (node (lf 102815008776331) (lf 12885729344) (lf 102815008776331) (lf 102815008776331)) (lf 1515577) (lf 15101272277) (lf 3490077))) (node (node (node (lf 11208417415) (lf 3539297) (lf 11208417415) (lf 11208417415)) (lf 1368103) (lf 12953559217) (lf 15101305049)) (node (node (lf 96217938911371) (lf 10201374744) (lf 96217938911371) (lf 96217938911371)) (lf 15906218155) (lf 129207314784459) (lf 141303419347121)) (node (node (lf 12282159251) (lf 16241279011) (lf 12282159251) (lf 12282159251)) (lf 133603213615283) (lf 63228026183699) (lf 1153060609204256988)) (node (node (lf 12684861595) (lf 1966147) (lf 12684861595) (lf 12684861595)) (lf 12416639145) (lf 1558296054712647754) (lf 3326247))) (node (node (node (lf 1812062219) (lf 3309941) (lf 1812062219) (lf 1812062219)) (lf 3288670247) (lf 827465) (lf 15638225095)) (node (node (lf 9731956877) (lf 119857237147676) (lf 9731956877) (lf 9731956877)) (lf 97318524510375) (lf 5436448781) (lf 134706483716307)) (node (node (lf 10330573028832560971784) (lf 133052584837166) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 4094074901) (lf 5973385237) (lf 17248821441)) (node (node (lf 14966579355) (lf 15369715802) (lf 14966579355) (lf 14966579355)) (lf 103916399648923) (lf 53332555817037) (lf 3506487))) (node (node (node (lf 95117487743115) (lf 83572547584016) (lf 95117487743115) (lf 95117487743115)) (lf 58827831877675) (lf 1468213065706651654) (lf 1925227)) (node (node (lf 10403094675) (lf 113260301500446) (lf 10403094675) (lf 10403094675)) (lf 11215908654132547092496) (lf 1504246261309030414) (lf 139104664576181)) (node (node (lf 50029859659787) (lf 12482797626) (lf 50029859659787) (lf 50029859659787)) (lf 3825655847) (lf 14967054535) (lf 3260681)) (node (node (lf 12953297041) (lf 16912449637) (lf 12953297041) (lf 12953297041)) (lf 68723839311917) (lf 121510733389981) (lf 3547567)))) (node (node (node (node (lf 4764803079) (lf 3211609) (lf 4764803079) (lf 4764803079)) (lf 827445) (lf 7084401006900703232156) (lf 14967070879)) (node (node (lf 43432789794823) (lf 85772107743256) (lf 43432789794823) (lf 43432789794823)) (lf 1417261) (lf 15638012041) (lf 130307900154029)) (node (node (lf 30238650343447) (lf 13825064995) (lf 30238650343447) (lf 30238650343447)) (lf 8855301943827497287824) (lf 132505178595473) (lf 140753864687800)) (node (node (lf 120409073868939) (lf 133053792796736) (lf 120409073868939) (lf 120409073868939)) (lf 35737953558553) (lf 1843417) (lf 3440927))) (node (node (node (lf 13745036271623) (lf 3359083) (lf 13745036271623) (lf 13745036271623)) (lf 10846928731713944436742) (lf 1153027620096901296) (lf 1859683)) (node (node (lf 113810124955783) (lf 133051108442136) (lf 113810124955783) (lf 113810124955783)) (lf 12684992653) (lf 120410416439435) (lf 1153054011597586608)) (node (node (lf 12282159239) (lf 100067235512366) (lf 12282159239) (lf 12282159239)) (lf 133602945163411) (lf 133605361361107) (lf 9445872510601273245884)) (node (node (lf 12684861589) (lf 16912449603) (lf 12684861589) (lf 12684861589)) (lf 12416622745) (lf 1558295504352788506) (lf 3359023))) (node (node (node (lf 10403029131) (lf 3277175) (lf 10403029131) (lf 10403029131)) (lf 11879653543) (lf 11953940565911115726914) (lf 15571108038)) (node (node (lf 11879456905) (lf 128653330300956) (lf 11879456905) (lf 11879456905)) (lf 96768768688294) (lf 15906480331) (lf 134156727894226)) (node (node (lf 12416393365) (lf 12214362166) (lf 12416393365) (lf 12416393365)) (lf 12685058227) (lf 14832804051) (lf 3227907)) (node (node (lf 10671595665) (lf 138553095848026) (lf 10671595665) (lf 10671595665)) (lf 103366643826842) (lf 68725987057749) (lf 3391803))) (node (node (node (lf 95118293082253) (lf 10939924496) (lf 95118293082253) (lf 95118293082253)) (lf 90067113590792198824411146) (lf 13490512007) (lf 130307900334283)) (node (node (lf 12013723795) (lf 15369224222) (lf 12013723795) (lf 12013723795)) (lf 106114751783081) (lf 999913480378695822) (lf 139104664330421)) (node (node (lf 85232590957988797898440714) (lf 123157785346106) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 3691307031) (lf 14967005335) (lf 3490065)) (node (node (lf 1008911880251736216) (lf 138554169589866) (lf 1008911880251736216) (lf 1008911880251736216)) (lf 95509714816837451367415836) (lf 139103322218701) (lf 3293509))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11ca503c5430b09 0x124c27e4a098932 0x11d42c24a0b8a02 0x283e43a879a941b) (w 0x21d43f64a118fda 0x28560bc81d09427 0xf7a50bc0650189 0x1dbc3fa4a1981fa)) (q (w 0x10cc3b687f28feb 0x5e44bf4a1b8f46 0x287e322865e943b 0x1efa2d2c5a508e5) (w 0x283c4174a2190ea 0x18c2512c1d51447 0x21d43ee4a279446 0x1eba514c82f0fbb))) (q (q (w 0x28ae11087ff105a 0x289c0e84a2d88be 0x1efe50987be945f 0x1a0a518c4bd0b8d) (w 0xe3a519c44d08a2 0x150c2e34a35872e 0x28e601884fe946f 0x13fc51dc4db1411)) (q (w 0x145428d8472947b 0x29062768472947f 0xcfc372865d0729 0x291632286829487) (w 0x74c3d2c76f0f49 0x1dfe41a877e948f 0xf82524c29105cd 0x176c4704a4b84e6)))) (q (q (q (w 0x21443d04a4d93b6 0xfac4704a4f8f86 0x294e08c838e94a3 0x74a52ac6450d09) (w 0x28f42804a5782f2 0x2966123896e947b 0x23bc52dc27b05a1 0x93c3314a5d91d6)) (q (w 0x84c1a0801894bf 0x1e9c43387ce94c3 0x76a196c221065a 0xfb421647cf827a) (w 0x2996016804e94c7 0x299e24984990b15 0x1a1a534c2fd0d7d 0xbf434c82e300ce))) (q (q (w 0x293c0e94a6b850e 0x29be08f81d494db 0x1ce2538c35d0685 0x1fb2539c2b3056e) (w 0x10bc1e68a758fba 0x1a5435e4a7787da 0x1dac3e182d294f3 0x29f60ea87a114f7)) (q (w 0x199c53fc24d0cc1 0x26744a1895d1503 0x2a162d387229507 0x752543c6ef0dc5) (w 0x262a544c4311422 0x25d2545c9a1080a 0x2a2e54584190822 0x18bc436886f1061))))) (q (q (q (q (w 0x2a3e3b8886a951b 0x1fcc548c8351065 0x203a54ac62f1527 0x20d4408480f90a2) (w 0x1f5254bc7c51023 0x2a3c3cd47698ed2 0x1f56511862e8f37 0x21bc3f741cf839e)) (q (w 0x20cc3174a8f90da 0x1fcc2184a998eda 0x62419c8330eda 0x208a54dc18b031e) (w 0x2a7e4178a9d90ea 0x1f7a550c76d0fc5 0x2a963ce8aa390de 0x25f2550caa11051))) (q (q (w 0x2a6e4bc89131536 0x24964d489250031 0x2a6c0c88189031a 0x24f44e080189537) (w 0x263c48b8018954f 0x24a44d68018922f 0x25e448980189253 0x25e624084fa9227)) (q (w 0x17ee2ff85fb08e5 0x17fe2fa84b10b99 0xb7a2cdc59b0b49 0x1dac3e145a5849a) (w 0x1f0e53d87f08ed7 0x6960d3800f0349 0x6820d3c51108e5 0x62288c013002e)))) (q (q (q (w 0x171a3f8c473125a 0x1f4a496c44d089e 0xf3a3e9c7ed10ea 0x195439b4a7b8646) (w 0x243c00c4aa98ca6 0x1dbc3e3490f92c2 0x2aae14282e28f8f 0x11ca556c24d0729)) (q (w 0x21bc4364aaf8bea 0x1db63b687a29563 0x1bbc3d1c5a70e3d 0x99411a4ab3878a) (w 0x1f6c43487a8956b 0x30c17147db8442 0x2ae63fc845e956f 0x2aee32986550e71))) (q (q (w 0x24f64fc893d0469 0x1d9e11087670f61 0xd4e22f83531455 0x1c7a3d8c06305cd) (w 0x18543a14a2b8dde 0xf723a4c749157b 0x2afe201843f0562 0x1c8c32a86f31569)) (q (w 0x1b8255ac20f0e3e 0x1a41ee4ac18caa 0x1941f14ac387be 0x2b1e510882e958b) (w 0xe52564c0b9122d 0x76a565c20f0426 0x2b3e0cb8acd816e 0x1632564cac91321)))))) (q (q (q (q (q (w 0x13da568c44b089e 0x1dc641787711016 0x2b4e061862503b5 0x1b8256ac307087d) (w 0x1d5c3a14ad78dde 0x1f0c21847578c2a 0x2b6e30b874295b3 0x202a56ec24d05c9)) (q (w 0x2b7e417880b90ea 0x280a570c86f1049 0x120427f4ae38cce 0x2b9e377871a95cb) (w 0x13dc574c80f0f41 0x90c335866295d7 0x13ec03380c495db 0x12fc2e34aef89fe))) (q (q (w 0x2bce126866295e3 0x239257ac24d05cd 0x262257bc3ed07d6 0x199257cc8e307d6) (w 0x75257dc44b08a2 0x1f6c1d34afd9436 0xa3c3d883e0874f 0x242c4a380188f63)) (q (w 0x2b4456580188fb7 0x269449080189597 0x2bfe1b081149243 0x2c0646c816d13a5) (w 0x2c0e32786550dbd 0x2ec582c28f05c5 0x181c20e81c6960f 0x90417f82e49613)))) (q (q (q (w 0x100419883dc9617 0x194432a871c961b 0x49c19d838e961f 0x126424e86c4824f) (w 0x27ac2ee89d29623 0xb043434b1391b2 0x1ac258bc2b3162b 0x14c258cc65309ca)) (q (w 0x20fa58dc46908da 0x121427f483f90ea 0xfbc13d83d090eb 0x2c7e1778432963b) (w 0x1afa590c7c30865 0xcec1ef4b238d1a 0x2c9e547842e964b 0xf7a594c6530d5d))) (q (q (w 0xf3a595c35d06ca 0x1d62596c42f14ea 0x143d38b2f90ce 0x21bc4294b318442) (w 0xb443df843090a7 0xe2e191838a8f7f 0x1d663ad87590009 0xa723adc03909fd)) (q (w 0x21bc3e04b338562 0x66c2e547df8fbe 0x146628c8472966b 0x1cb23b7c76f0fc9) (w 0x1f7443547e58d1a 0x1a4035868a966f 0x2cee25e85009673 0x1afc361849b0a55))))) (q (q (q (q (w 0x194033868a967b 0x2d0613982e6967f 0x1cda5a1c56b0c15 0x17c45574b458d2a) (w 0x172a557c5c70be3 0x21444214b47833a 0xdb439b47e18fc2 0xae41714b498e7a)) (q (w 0x97c1714b4b8566 0x2d3e03482e6969b 0xf425a8c329079d 0x21bc42047e18fc2) (w 0x2d4e3b783cc9083 0x17425aac6690d79 0x205a5abc44d089e 0x1cea40bc7f910ce))) (q (q (w 0x1b144ce4b59880e 0x2d76177889896b7 0x150c2e84b5f92aa 0x2d8e240850096c3) (w 0x233a2f5c5eb08e5 0xec2c64b6587de 0x15942394b67806e 0x138c533858716d3)) (q (w 0x264405f8ac894cf 0x2dae11783209593 0x165e2cb859d08e5 0x16325b6c2b9083d) (w 0x157c2394b6f8906 0x1c8c1b4870096e3 0x17a42f54b738e36 0x2dde31c874296eb)))) (q (q (q (w 0xc7618f82290639 0x69a18fc35d0791 0x30c28041a78a2e 0x147628e84fa8a2f) (w 0x229645788a50031 0x117c0028b2f0ff1 0xc941938b308ff3 0x88e1118018864f)) (q (w 0x2dca292c52508e5 0xe52597c71b0caa 0xcf41f14b79867a 0x2df620183e096f7) (w 0xf3a5bfc5670e6d 0x20cc3164b818ede 0x1834236860e9707 0x183e03585008c1b))) (q (q (w 0x1b7a5c2c5430b0d 0x14fc2e58b878ad6 0x2e2625e84fa8a7f 0x2e2e33a85a30e35) (w 0x2e3638d826d0e3d 0x2e3e2c684950b0d 0x2e4627184eb01c9 0x2e4e0e88a230c59)) (q (w 0x2e562e884dd0b95 0x1e725cbc33d0dc9 0x12a43fc4b9990de 0x124c3314b9b8946) (w 0x191436f4b9d8936 0x2e8655283d0973f 0x13225d1c59f0b0d 0x2e962e585c700d6))))))) (q (q (q (q (q (q (w 0x1aba5d3c3f9085d 0xc4c35f46af89d2 0x2b7c3154ba98eaa 0x185c28e4bab89ea) (w 0x185e33386c48a3b 0x2e644124bad8e82 0x5e42de8a15104b 0x148629085249733)) (q (w 0x1496253816d0b79 0x1b1435e82bd0d5d 0x210c42888268d5f 0x210e253867d0b6e) (w 0x90c00c82850469 0x1a942394baf849e 0xf725d8cb110d7e 0x74a5d9c36306da))) (q (q (w 0x24c2848a27944e 0x2ede0b581d0976b 0x1134239853b098d 0x1884240858c9773) (w 0x2ef62ec85bc9777 0x13f25a6cb4d05cd 0x18b25dfc06b00c6 0x1a6c3414bc1953e)) (q (w 0x2f1619e86e09787 0x2f1e3188adf09e5 0x2f26123866b0cc1 0x21bc5e5c8310c59) (w 0x1764393886d90da 0x2f3e37886de979b 0x117a5e8c4111191 0x5a40e848019002)))) (q (q (q (w 0x2f563228bce97a7 0x10bc5ebca8f0e59 0x140c3174bd987da 0x2f763aa874297b7) (w 0x29825efc7510e85 0x3c14b4be1852a 0x28a43174be38686 0x2f9659b872c9453)) (q (w 0x2e9a511ca2303a1 0x1f625f3c8370fea 0xe42c347d98fee 0x2f9c3164be98b0a) (w 0x2fae1ae871e97cf 0x1c8a5f6c3ef079d 0xe41c94bef8b1e 0x163c3164bf18076))) (q (q (w 0x1d3c2cf863c97e7 0x91c5f08be297eb 0x19bc32f86610076 0x1b943458363046a) (w 0x137c34f86450dbe 0x25444858bd508e6 0x2f941e64bd5928e 0x2a7c3174be387da)) (q (w 0x2a36546872697cb 0x139431e4bf78dce 0xe4a31ec47309d2 0x4041c74bf984ce) (w 0x2ff63a2874297f7 0x19bc33082610e45 0x30063a7874297ff 0x300e33782470cc1))))) (q (q (q (q (w 0x301637983350dc1 0x16da603c53d08e5 0x12143324c099782 0x199c3a6871a9817) (w 0x255434b8c06981b 0x2f565ea894712a2 0x301e3a286ef0e6d 0x9cc607c4a10d0d)) (q (w 0x304e0bc83d29823 0xe4a60ac03b0b11 0xcd43714c178772 0x5e42de4c198de6) (w 0x1ffe3ff845e9837 0x18ba60ec74d0e85 0x308627a8c1f95be 0x1b8a611c5090126))) (q (q (w 0x2f444a04beb97d6 0x117a5e8c17902da 0x1dc43184817902e 0x20a641a88288ee3) (w 0x18ba612c19f0ba1 0x284c4114c278ba6 0x2cc2984823885e 0x1a0c03684c69427)) (q (w 0x1cdc4ac4c298d0a 0x13da615c5d30bb2 0x2fa400c4c2d9022 0xacc14b4c2f8206) (w 0x18545fa4c3187aa 0x11cc26e84db17eb 0x1a0c4a38951179e 0x62619cbd50c8a)))) (q (q (q (w 0x30bc29f4c3581fe 0x159c37289471216 0x251c263861b0dbe 0x161229fc46d00da) (w 0x30de3108c2f8902 0x1b7c52a85670a7e 0x14fe5ea86450d06 0x19845b38c350b0d)) (q (w 0x251c3a187090e0e 0x1c1e48586e50dbe 0xfb41e68b370e55 0xa2c21f89411286) (w 0x19bc38782350562 0x1b9c13989511216 0x94a59bc3630646 0x15dc00c8bff067e))) (q (q (w 0x2cdc32f86610076 0x1d0439e89590bb2 0x1b940368c310dbe 0x30cc4a6890b14aa) (w 0x11cc25b894b09ba 0x1a0c4a889470a7e 0x1cf229fcbd50c8a 0x14fc383490b8e8e)) (q (w 0x2954322868300da 0x199c35e453f97aa 0x2cde04981d28e0f 0xe32618c47509ed) (w 0x74a619c38f006e 0x30d60498aeb95d6 0x299261cc3b30e3d 0x3e457f4a6584c6)))))) (q (q (q (q (q (w 0xd1e109834695ff 0x1c02129c20f04a5 0x85432347018caa 0xd1610983448c8f) (w 0xa5a2a5c44f0a95 0x84414c42978422 0xa76108829c8533 0x131a14dc2110535)) (q (w 0x84c1a144c7889a 0x132e22684ca8687 0x1322356c6530d59 0x113426244c9889a) (w 0x133622684cc898b 0x1ac251dc44d1475 0x194c35446b18ca6 0x1aae32986aa8d53))) (q (q (w 0x29c22ffc61d0bfd 0x186c5b04a718426 0x25e6310897896c3 0x145a599c2111665) (w 0x110c23b45178c4a 0x12be22284ae88ef 0x1bb2140c2090501 0x193437546ed8c9a)) (q (w 0xcbe105832e8dd7 0x14e2349c64b0d25 0x82413f4539888e 0x8fe103823e84ff) (w 0x190a11ec2070479 0x8343204643841a 0x2c260428b088c83 0x2dba578c61d15e1)))) (q (q (q (w 0x18745184b6f8c42 0x30ee311858a9463 0x299a196c20b0659 0x8445d74a6795a2) (w 0x2e6e2228b9a975f 0x123b1c7630009 0x1d7400247658eca 0x1d7e3af80048ebb)) (q (w 0xaa002c7610009 0x1e0c07a402b8ee6 0x1d863d3822081eb 0x8823b9c7a90441) (w 0x1eb411047838f56 0x8863d782208f4f 0x117a3d4c7fb08bd 0x217c382445f8ffa))) (q (q (w 0x1eb643087048f57 0x1c123d7c8630e09 0x21bc3ca470590b6 0x1e2e432878a8f2b) (w 0x1df207ac86501e9 0x2144015477d90a2 0x1e5e41a87968057 0x1e323c0c7f70f01)) (q (w 0x1fdc3cc478d8fee 0x1fde43388388f33 0x1eca3fdc8671005 0x219c3dc47b390ce) (w 0x1c1643387048f73 0x1dca3aec8690eb9 0x21a43d4477390d2 0x1d7e42e875e8f53))))) (q (q (q (q (w 0x1dda3c1c85d0f05 0x213c0024777909e 0x1e9e42787a6800b 0x1e4a22fc84f08bd) (w 0x20b44044793905a 0x200e416881a8ffb 0x1ffa3b1c82d0ec5 0x1fac3bd47ff905a)) (q (w 0x1e1e3f587868ef7 0x1ef23dbc7eb0f6d 0x1fac3e647bd8fd6 0x1fa63f587e88f9b) (w 0x623b2c7eb0ec9 0x89c00c420f841e 0x85610a8018844f 0x62108c2110031))) (q (q (w 0x89400c42138426 0x1fae48d8018844b 0x62404c92b0031 0x24e400c481b91d2) (w 0x20d649a8018905b 0x6241cc8c70031 0x21fc00c484f9262 0x2e00582348033)) (q (w 0x8d2008c0110469 0x247411a4015802a 0x190e2248642846b 0x190a320c4490c81) (w 0x192432046438c92 0x191e32786468c83 0x1faa10ac4510429 0x26bc40447eb8882)))) (q (q (q (w 0x8d64d882349013 0x20b240dc8f51035 0x26e441a482d937a 0x20e64698838906b) (w 0x62427c9b5109d 0x9441a140199116 0x216e30a8c0090a3 0xf3a42ecae11019)) (q (w 0x5cc5f6485f9546 0x218e3d28a1490c3 0x84a432c38514e1 0x10ba433c0110016) (w 0x1a414d486987d6 0xf7c159829a90df 0x3c082887f87c6 0x234e41281d2918f))) (q (q (w 0x1e723e8c7630fa1 0x157c5c3485f90be 0x1b842b086e491d3 0x247657481d29237) (w 0x19c265492b89f2 0x2ca2498c4ff09f6 0x24d635e86c5057a 0x1ab249cc8250b7d)) (q (w 0x1d9a4d8c73b0582 0x1bc46064b8787ee 0x30f62ee852497db 0x1cb25ebcbd70861) (w 0x19414d4c3f87ca 0x1cb43cd81d29883 0x310e17484308f37 0x4400a800b0fb5)))))))) (q (q (q (q (q (q (q (w 0x311e29986e2988b 0x9cc5d94c498646 0x247648e84f49897 0x13945fa4c4d8126) (w 0x1abe33386ae989f 0x2f5a51ac3231469 0x1af4362868d05d2 0x101c39e4bd78cce)) (q (w 0x4dc09f87da98a3 0x3156243858c98a7 0x1caa62bc5a917d9 0x14dc5cd4c599562) (w 0x317623a84f298b7 0x10ba62fc68d0e4d 0x31643ce4c618fea 0x319641285ba98c7))) (q (q (w 0x16ea633c80f09f1 0x31a639588610d9e 0x1cea635ca11085d 0xadc3584c6d8822) (w 0x31c608c858a98df 0x294a639c033041d 0x1ffc4264c758646 0xab6156884d8d26)) (q (w 0x2b6a63bc16b166d 0x26c439b4c798e9e 0x161a63dc6f91363 0x1a6435f4c7d8a66) (w 0x17740b98c6898ff 0x5b42ee85ba98d3 0x320e1b6873c9903 0x1afa642c0350b19)))) (q (q (q (w 0x2a443184c439886 0x310e6218c878fe6 0x310a622c9511889 0x311433586bd0a06) (w 0xf9420c841d1286 0x1a84615873d0dee 0x30ae2ed88c90ba6 0x11da40bc8170a71)) (q (w 0x27c3fc4c438046 0x181430384729913 0x2f44464873d0c0b 0x2f464a8894702da) (w 0x2dfa645c5330b6d 0xc3c6224b7f8aca 0x1614080854a991b 0x212c3494c8f8b16))) (q (q (w 0x11f4334865e9097 0x324e1b183de9923 0x324264ac47d0cbd 0x3c429c4c978c8a) (w 0x1b0c24d86be9933 0x14e4401883a9937 0x16dc33c80f10c86 0x21ac54e883f177a)) (q (w 0x94433248038e4e 0x10cc4a14c9d890e 0x16da64fc2e9062e 0x13ca64ccbbd1932) (w 0x2202621c4f51886 0x140c28486c3193e 0x209c3fa880f1886 0x201440c8c991056))))) (q (q (q (q (w 0x200c34787a908be 0x32662538945129e 0x327e3aa83170d89 0x201429c84551885) (w 0x3c4002875d1032 0x16f42db80570046 0x202c54e84f309ea 0x1b7a22ac62b105e)) (q (w 0x310e2b388058a7a 0xe4a37ac6f51009 0x12dc3414805848e 0x1d1c53c4ca18d2e) (w 0x328e09f8c5494f3 0x1caa652c47d0b09 0x1d1c3a14ca790da 0x287c24e85849953))) (q (q (w 0x1732655c53f08fa 0x173a656c19f0986 0x59a2e7c19f0986 0x128427a4caf95fe) (w 0xf8c207829a9963 0x4643d281d09967 0x32de20383e0996b 0x18b265cc3eb1705)) (q (w 0x13746144cbb8bce 0x162a614c645148a 0xd7c1a24cbd890e 0x74265fc3e307c2) (w 0x127453c4cc18faa 0x6341f04cc38932 0x231a663c295198b 0xa2c35848c7820e)))) (q (q (q (w 0xf82664c68b0d06 0x33362018ccb8516 0x333e3ce8ae11901 0x742668c33d0719) (w 0x1d9c42c4c6598ca 0x2c8e1748b2290b3 0x334e2fb85f308e5 0x1a0c34584e918dd)) (q (w 0xe5c373871c98df 0x1fd4558842f0e56 0x140c31788371062 0x4ec65e4bd797ae) (w 0x1d343338bd699ab 0x335e60e895497af 0x162a66cc61f0e85 0x1d4421f4cdb88fe))) (q (q (w 0xec1294cdd8766 0x3386350873699bf 0x337e3308cdf0cbd 0xe541c9835d068d) (w 0x339609c825119c7 0x162a357c74d0d5d 0x1c7a673c47d0b46 0xe5c2194ce98b1e)) (q (w 0x162c0458c3099d7 0x157451d4ced83b6 0x99c646852a99df 0x1c72646c6bf0d7a) (w 0x1a5c3414cf1872e 0x33d6338847299e7 0x33de2d1859908e5 0x325267cc66d0cbd)))))) (q (q (q (q (q (w 0x4fc65e4c958cda 0x33f63a6895499f7 0x335a675c7f519d5 0x322267fc94b0c36) (w 0x15ac5b94c898132 0x3406333874d181a 0x28262b284e31411 0x1d34234867116e5)) (q (w 0x341634b86bc9a07 0x1c8c15c82671889 0x199c48586bf0df6 0x341e3a28695168a) (w 0x342634e8b170e79 0x1d14685c61b0e85 0x343e1e287229a1b 0x10cc622830d1285))) (q (q (w 0xe5c64d82e904ce 0x343e3a88d0e9a23 0x52606a814903a9 0x3072689c3ed085d) (w 0xfb42184d158c36 0x346609881fe9a2f 0x1bec68dc3ad0e39 0x12dc5e14d1d8e8a)) (q (w 0x1a74207873c9787 0x1bec205873a9a3f 0x40c1a24d218e8a 0x3002691c3dd07c2) (w 0x2c943ed4d258c26 0x349e19d8394964b 0xedc49f4d29826e 0x323434c8c450e06)))) (q (q (q (w 0x2dcc39186fd08da 0x25443338c0d1a06 0x255c66b874109de 0x34ae32d85889a07) (w 0x1c8c38f83930ac2 0x1c7a696c3b90262 0xcc41ef4d2f875a 0xdb43804d318812)) (q (w 0x340e68189549a67 0x34d634e841d0e79 0x32343178a931a21 0x1c8c37d850309c6) (w 0x199c60686bd0ba6 0x253427786951a0e 0xedc3914a938e8a 0x2552688c66f1a0f))) (q (q (w 0x1c8a549cd031526 0x1a5433986bf04ce 0xac418c4d038e8a 0x2a4e42d8a929a6f) (w 0x2a6269cc66712a9 0x1b144388a998a06 0x1a3435482bd0e4e 0x1aa464689548d53)) (q (w 0x1b9c37e8d11188a 0x1c8c49f846908da 0x25443818b730e36 0x33fc2ec895709de) (w 0x2a4c4a689591a72 0x107462246a999fa 0x140c62e4b738836 0x1cf262ec6bd0cbe))))) (q (q (q (q (w 0x32542398c8d8d4e 0x1bec6888b73188a 0x1c0c38d893f0df2 0x25442e985db1192) (w 0x2a4c3238cff12ae 0x1aa43a2894d128e 0x140c60f4b739a72 0x311435386bd18ba)) (q (w 0x1be423986fb1a22 0x251c4a887450e36 0x1c0c49f8c9512aa 0x129c4a3864712ae) (w 0x253467f8a9312a6 0x216c5b98d390d52 0x2a4e29a8c5a8d53 0x5540a88351021d))) (q (q (w 0x46409e88eb02da 0x55632c839282a3 0x1e1455c848d02a1 0x143ac858d0e56) (w 0x14cc36585350a6e 0x16dc23a802300ae 0x2ac427984f5177a 0x20c43c6880b153a)) (q (w 0x253c3158837105e 0x24fc2ec8909128a 0xcc41c741518e06 0xeb432f89410af6) (w 0x31143238b8307da 0xc3c34b82e9062a 0x33dc2c786bd0d8a 0x327c4a1894712a2)))) (q (q (q (w 0x255444085358e9a 0x2c923c2c5030a12 0x250439583e5198e 0x5e40b486cb1192) (w 0x16dc323825102da 0x197c33188eb177a 0x251c0a885770c46 0x2a744ab8703127e)) (q (w 0x18ac4188ab1105e 0x2e0a0a8c58f0bb2 0xcc4622494f87da 0x314c1c9838f048e) (w 0x30fa592c2950516 0x2dce34383e10d1a 0xa2c59283ad1889 0x5a40bc894116e6))) (q (q (w 0x25542918534964b 0x91c5928b371102 0x15dc311866311d6 0x1284253895319ae) (w 0x20c43d28ab102a2 0x34e43c2862b106e 0x33dc2d384cf114e 0x251c2ec8703127e)) (q (w 0x163c4ab8cff12a2 0x2ff44ac41518d52 0x232229ac94d02a2 0x18ae2e985db1a6a) (w 0x18b43c2ca9f0b79 0x1a6c6228bd10c56 0x197c3318647048e 0x188c4758d391a3a))))))) (q (q (q (q (q (q (w 0x163c67f85350aee 0x25340a889590e8a 0x254467b8703127e 0x1aa44ab85a3128e) (w 0x55638c81548c57 0xad450480cf01c9 0x311468482b1051a 0x198c532824704a2)) (q (w 0x2ed444081551a3a 0x188c2bc88eb17a2 0x1a0c34385350aee 0x128425389530d36) (w 0x33dc2d185a70c56 0x25444a38703127e 0x163c67f895709de 0x5444ac87450d52))) (q (q (w 0x15dc32f4151929a 0x18ae2908d048a6b 0x546354859f02a1 0x287c24a85730a7d) (w 0x1aa60a8853f9a72 0x34ba464c5030d85 0x2f942db4b258de6 0x2c9e593872a96e7)) (q (w 0x250419e828b07b9 0x311459383e507da 0xe5c1d983b71286 0x2f465ff8cde9283) (w 0x1b9c37989410c8a 0x34e467e871b0e46 0x256435481510bb2 0x150c30d8caa8d53)))) (q (q (q (w 0x307e2a486e49283 0x253435489411295 0x30a460346a982a2 0x1c6c4a3866d17aa) (w 0x1d1427785b10a7e 0x17c4603453f8dde 0x25064a8894717aa 0x2f5624a849d143d)) (q (w 0x2f5461fc66d0e35 0x1bbc29f894b1282 0x14fe0a886a90e8a 0x1bcc41b8ceb0e39) (w 0xc3c18a8c450c5a 0x327c362894305d2 0x14244aa88810e9a 0x24244a284550a06))) (q (q (w 0x208a22ac1510d92 0xc3c36346a987da 0x129c22a46c78d4a 0x17642c7890992a6) (w 0xfb45eb49419a72 0x14fc4a089589297 0x30ac4aa4941929a 0x251c67b8d3908aa)) (q (w 0x163c4a984a712a2 0x25344a081510e8a 0x176448444558a7e 0x1a3464c490992b2) (w 0x1b242c985911006 0x200e2ec84a702a2 0x20fc2198b230cf1 0x250641b882f0fea))))) (q (q (q (q (w 0x142449a86c71101 0x18fc4a0862f0a06 0xf1466f8c451286 0x200c45383b9078e) (w 0x1bcc2ec84a71212 0x1b9c4aa8723072e 0x254c4ac8d390e36 0x1c6a363ccfd02a2)) (q (w 0x1b1c3a286ef1a72 0x14fc4a6845502a2 0x115608f81d082a3 0x14fe27484df0b8d) (w 0x33fa363c5f5180d 0x9441c9415182a2 0x14fc67b412d825a 0x11ca401c5430c36))) (q (q (w 0xcf41ef488189c6 0x1bcc19b86e2914f 0x33dc40186c69213 0xa2c58b83e08d8f) (w 0x1ce4208860a9007 0x25063778745180e 0x5424a3c6a30e71 0x100c21f415190b6)) (q (w 0x254640984f6929b 0x31a20e5c1cb0b75 0x1a5c239495387de 0x2566240865e92ab) (w 0x1c7a591c2b7052d 0x1dcc3e44c2b8dfa 0x28e42c547c985ea 0x2a42804a398906)))) (q (q (q (w 0x316e2b0847298a7 0x1b0a62ec4a116e5 0x11ca634c699061e 0x334c2e64c7b98f6) (w 0x11a423c8c8e9933 0x33ae2598cf29957 0x74a679c4690c15 0x215c3754cfd82d2)) (q (w 0x13745b448578ffe 0x1bae42c86ea99ff 0xd661ac855510ad 0x21662a381370b0d) (w 0x1c9a682c53d179d 0x17421acc72d06b2 0x1af2684c549033a 0x1d34333897909be))) (q (q (w 0x12cc27d4d398a26 0x144e28985189a77 0x11ca28cc5470b0d 0x330e34a8cc316fe) (w 0xd0a69ec2670d89 0x19ac5d44d3f86be 0x350619c86e29753 0x335a5b8c4dd16e1)) (q (w 0x5460a889490c42 0x32f266bc66712b1 0x9446054d438062 0x94424286629a8b) (w 0x351e2ae854a890b 0x18842c58101185d 0x3f45dd4c2f8902 0xf1c3914d49820a)))))) (q (q (q (q (q (w 0x11ec67c4d4b8cde 0x9f613e8b3099f3 0x28ba6a6c25f04a5 0x29841ef4d4f8a06) (w 0x2a8655083d09aa3 0x354e2a184790b09 0x1c7a6aac3230719 0x1bec39d4d578df6)) (q (w 0x356e08f8b989ab3 0x30f26aec8111089 0x234c2924d5f91a6 0x358e01b81409ac3) (w 0x1af26b2c3c30e45 0x359e35087370e1a 0x1c026b4c2e9087d 0x35b638e8d6b8ace))) (q (q (w 0x83a6b7c1730b75 0xb926b8c0370202 0x4ec0ed4d73849e 0x35de241858a9aeb) (w 0xf824a7c5d9129d 0x1d344b74d79851e 0x135c2ab83529af7 0x6cc0d8825b0552)) (q (w 0xd4e2f38be68553 0x18ba5f3cc2f0191 0x12743314d7d906e 0x163c23a87709aff) (w 0x1dc63a085870b1a 0x345a6c0c29107c5 0x1a2a6c1c5d9152a 0x163c2c34d858c8a)))) (q (q (q (w 0x10bc1aa872a9b0f 0xbb43b0435587e6 0x5dc3b14d8985d6 0x2a7c2dc4d8b82ea) (w 0x1d1c36145b98c5e 0x18042fe84729b1b 0x36462ed8cb89b1f 0x364e1f383a3085d)) (q (w 0x365617582ed0441 0xf846cbc35f07c5 0x54008890e9b33 0xb646a64d9b92d6) (w 0x2c6cd42d98066 0x366e05682e49a9b 0x310a6cec29107c1 0x1aec1724d9f8c8a))) (q (q (w 0xbf41714da18cb2 0x369605d85009b47 0x1af26d3c35f0e75 0x15942f54da98cae) (w 0xb9459982e68bd7 0x173408285c69667 0x1c1e3a687069b57 0x1d342d4862b0b2d)) (q (w 0x18ae3a38b448b53 0x131a265c4db0995 0x36b6345868509be 0x35326d7cadf09e9) (w 0xd041ef4d4d92d6 0x243c5308c1e9b63 0x1bcc3704db392c2 0x90c16f4db5866e))))) (q (q (q (q (w 0x100c2008d4c9b6f 0xf8408183dc9b73 0x36f615c86c29b77 0x13fa6dfc16d03a5) (w 0x172a6e0c483015e 0x8dc1694dc38be2 0x16146b8858a9b8b 0x1f863f0867c9b8f)) (q (w 0x2ca435c82b705c5 0x372e3e382d09b93 0x136c2954dcd84e6 0x11cc2b285ca9b9f) (w 0x4d40ca81da9ba3 0x37561af84269ba7 0x351c2c54dd78572 0x376e09d89289bb3))) (q (q (w 0x22026eec0ff0425 0x22062e885cd0abe 0x1b9436f83630685 0x132e26584fe9bbf) (w 0x33be27f8cef0b15 0x1b926f0c5430dc9 0x378e2a186df06c6 0x1b92598c2a31661)) (q (w 0x37962a18de30686 0x32fa6f3ccf70e3d 0x2e546e84cbf851e 0x37a612683929ba3) (w 0x37ae108820f05cd 0x37b6225844d0a2d 0x145a6f7c2b70d7d 0x30c171806d0902)))) (q (q (q (w 0x199413282529be3 0x1d543624df38cbe 0x2dbc2ae858a9beb 0x13a43584df78906) (w 0x1f7e3ef83cc9bf3 0x2c8e3458b230d05 0x22026fdc4810cc9 0x37f628084fd0926)) (q (w 0x37ca6ffc47d08e5 0x13a43054e018902 0x381639d87391c07 0x381e327865112b1) (w 0x12045b18cef1775 0x3826240866299df 0x382e24e84970b15 0x1c63af877900e1))) (q (q (w 0x1ac239ac7351a65 0x1f7c16a47798582 0xcc01a86649a67 0x161c23e8dd09c1b) (w 0x162a6e8cad10b1a 0xf943df4e0f88fa 0x384e1778d169c23 0x3552659ccb307bd)) (q (w 0x4e46ee4d55846e 0x1b8a09cc393071a 0x199c3304e158202 0x359e3a68d669c2f) (w 0x25526bfc47b1afd 0x4340d849559622 0x1bbc5e2410d82de 0x1a241ea83429c33))))))))) (q (q (q (q (q (q (q (q (w 0x1cdc39c84dd06be 0xf543444e1b8d36 0x170639b87390b82 0x41c70d844f19ed) (w 0x1d1437786e10dbe 0x25042d083c88d13 0xd0c39c85c1080e 0x8cc1168653161e)) (q (w 0x41c70d8c430d12 0x1d1437786e10dbe 0x1a7420787388b43 0x29c41ae865110ce) (w 0x1d1438f8b8d0e36 0x1b7c22781070b42 0x1a2a2d0c6ef0dc2 0x21ea2e0c68509be))) (q (q (w 0x2232344c0950146 0x250634488f70122 0x23526d7cdaf0c61 0x386e4bd88f702d6) (w 0x261c481816b11c1 0x387e2b887429c3b 0x47c57e4e218dbe 0x389634c86849c47)) (q (w 0x131a713cd0508e5 0x1d0c1f0862100d6 0x1a2c34282c10a86 0x219c538828b0b82) (w 0x19445c6871f06ba 0x113c0838e210e36 0xf82710c6e10dbe 0x1de62e086850ef2)))) (q (q (q (w 0x38a624c849b0e41 0x38ae4c880a311e1 0x1eee13f87630f75 0x20b2628c74b18a1) (w 0x38b64fa80110016 0x38be17f82f90015 0x38c617f82f910cd 0x260c008800b1225)) (q (w 0x38d60cd83e29c67 0xb7a42ec85d09e9 0x440058211041e 0x18c6394e37846a) (w 0x38ca639c2e305be 0x65c1f04e33802a 0x38ee6dd8c729c73 0xf8271bc0151c6d))) (q (q (w 0x38f61418e3b9c76 0x38fe47a88ff1c6e 0x23fc00580111035 0x245a720c8ff002a) (w 0x26640058011002a 0x391605e89169c87 0x1afc36284e51651 0x391605b8e449653)) (q (w 0x391e0c98197122d 0x39261f182b307bd 0x308628484a71841 0x1982725c6450cc9) (w 0xd941ee4e4d8c8a 0x99c13082de9c9f 0x394e2078d229ca3 0x17445ca80c30991))))) (q (q (q (q (w 0xa0c5a583e09cab 0x393e1ae8e4e9caf 0xb76133826105b9 0x239272cc5091399) (w 0x81272dc5d90bb6 0x14bc5204e5d8b3e 0x2d3e5a781da9483 0x397e4bf85db1199)) (q (w 0x13ca730c80b09e9 0x129c27a4e63894e 0x225c17d88669ccb 0x2e542644e6793da) (w 0x2f40ed4e698ba2 0x374a735c6230276 0x39ac10885451caa 0xa3c311819b16ae))) (q (q (w 0x319c4134e558522 0x2b2a633c5b708ea 0x92c1ca4e6b827a 0x30bc38c89589cdb) (w 0x2940558aca9cdf 0xf82055c13d0c46 0x3240ed4e718336 0x235c2f389de9ce7)) (q (w 0x1bbc39c4e759cb6 0x39e634787269cef 0x311a73dc06716c1 0x39d45894c478dce) (w 0x161c5f481409627 0x39f67068d729ceb 0x139424d86b30a51 0xc401b82e48d67)))) (q (q (q (w 0x1bec20e8e409cff 0x176c48388c30e7a 0x3772740c7410bb2 0x17c43054e7f9cfe) (w 0x15ac30284e30bf6 0x3a1634c86869d07 0xaf4114822f1c7d 0x63c2e64e3f8582)) (q (w 0x23e44618e878986 0x1d042e985d90bce 0x1a1403686829d13 0x14b4233852e9d17) (w 0x14be236852a8a5b 0xdb45d9806907bd 0xaf416f4e8d86c6 0x19414e4e8f856e))) (q (q (w 0x8a47288e9185ca 0x3902749c26704c2 0x10fa74ac30f062a 0x97c7204e97880e) (w 0x1d1c35e86c50d46 0xd443fd87609d33 0x10c412e801f08ee 0x1fb406a84f70866)) (q (w 0x1f14510877f1022 0x144c47b894105a6 0x12243348e990a06 0x239c47f88f508d2) (w 0x97643d823711fa 0x13dc248801f0089 0x11628480d50c62 0x124634a8c831689)))))) (q (q (q (q (q (w 0x1dfe351874716a9 0xc34475825d11e1 0x198c64d82e905fa 0x1dfc24d84930a4e) (w 0x1a8c3a3829f045e 0x1ce4741873c84bb 0x204633386be8eff 0x23fc47a877f0572)) (q (w 0x36f25a2c6a30e8e 0x320e5a286a30e8e 0x240447b89411841 0x21ec475868712f2) (w 0x1b0c74a82fd0562 0x11cc47d88f909ba 0x174c2b585fb0be2 0x2d1464187390e7a))) (q (q (w 0x1d1c11788ff11ea 0x68212ec25d0d46 0x1c0c4764b4580d6 0xedc641c9051843) (w 0x1d1c5c687230dde 0x1d1c69e4dbd8ce6 0x23d447f8a090ce6 0x1c7439886bc9d07)) (q (w 0x23d46de8a091d06 0x3a0e339874711fe 0x1cdc74ac6a119ed 0x3a6e3a388ff11ea) (w 0x36f472086fb1819 0x3a761b2871c9b7b 0x3a5274fc6fb0e8e 0x3a7c39c88f511fe)))) (q (q (q (w 0x390274ac7470df6 0x199c6de8e951d06 0x191c74c86609d07 0x23d453c8e9b0dde) (w 0x23ec419863094f3 0x1dfc5bf83e50a42 0x163c3a388ff11ea 0x1ae447884990a06)) (q (w 0x20ce53c82e90626 0x20dc3fa8cf1085d 0xf0c38e4b7f8c62 0xf945bf88f119e3) (w 0x11cc47d86f90e76 0x20cc35f86a10b2e 0x163c3a388ff11ea 0x390453c84990a06))) (q (q (w 0x165e74186671b7a 0x165c37d8e9d0e75 0x165e3a386671d06 0x11ca419c4a70b79) (w 0x6442e54a798a4e 0x36f620d873a96ff 0x23e233dc27b0cf5 0x3c5914e838bb2)) (q (w 0x390412382430686 0x1b7c37286f317c2 0x198274ac64511ea 0x186c6e84e998cde) (w 0x121c2a3881a9d37 0x250417480e49d3b 0x1b1274fc2d5059e 0x142448188fb0ea6))))) (q (q (q (q (w 0x39443d868909ee 0x198401d8e948d13 0x291415b8e410cde 0x1c1c4814e958c8a) (w 0x170474a84db09be 0x1bc447f88f508e6 0x3a7423e86450de6 0x3a8638a83929d2b)) (q (w 0x191474a8e9d0dbd 0x1a745398a549d2b 0x1b8419a8c031c82 0x191437785a10e8a) (w 0xa3471289029d3b 0x3a8e3228e951c4b 0xcd46018e251c81 0x1de2712c6451d2a))) (q (q (w 0x38fc7204ea58e9a 0x19b47528bff17a2 0x17040358473092a 0xd0c5f0868b0d0a) (w 0x23fc47a86f10de6 0x3a5400780070c8a 0x23ba5e8ce251d3a 0x3a241398be117c6)) (q (w 0x23ec478868d0b82 0x1d3c3a88e8b0d62 0x2f447518e210e9a 0x191447a83231c4a) (w 0x3a7474a8007120e 0x1a2454b8e9e97a3 0x2c64475825f04c6 0xadc14980611c82)))) (q (q (q (w 0x1a2611b88f704e6 0x23fc47a85c11bfd 0x2c663228bd11236 0x2cfc24084750d11) (w 0x19bc330806d148a 0x3a5458c828d1c82 0x2f4437086f31d3a 0x2c445ff46898c8a)) (q (w 0x1a2434b874d08e6 0x3904337866104be 0x2c64036828d148a 0x2f44370891b0de6) (w 0x191447f88f51d2a 0x2c6634b8cf48d13 0xa346f98c051c81 0x199413280070526))) (q (q (w 0x2f463448a1f0c8a 0xa5c083824f1035 0x1bcc6da86df0dc2 0x99415b8e4117c7) (w 0x1a2450f86450cca 0x8bc5f14e2597a2 0x2f4434486450cca 0x2146428881a97c7)) (q (w 0x1f1c4154e3f820e 0x383401685b71d3e 0x371c47d881b1d02 0x12dc47c8bf50a8e) (w 0x11cc5b884b309b6 0x1b8448d866d0e1a 0x23fc47a85331c7e 0x12845e88273046e))))))) (q (q (q (q (q (q (w 0x23ac15a8e25148a 0x2f8c720828b050e 0x287c322866504ca 0xcfc6f9491b8d12) (w 0x214633288510012 0xa2c428891b0dc9 0x2f445f18e41050e 0x287c322866504ca)) (q (w 0x19b471348518d12 0x21442e08689143e 0x1a2647a88ff0c8a 0x6a2428c66d08e5) (w 0x8bc211491b80d6 0x107439f44218842 0xecc39144238c0a 0x1b6c08383468e7f))) (q (q (w 0xd8c1c64b7186c6 0x2b5656a890297a3 0xd1a5f1c06505bd 0x38961c9838d01fe) (w 0x24025f1cbe305c9 0x297416884f51822 0x21ec47b89410a12 0xc3472048eb91d6)) (q (w 0x1a244824a5d8626 0x1c742b389549823 0xb924aac7231652 0x2ca2713c26904ca) (w 0x125c3914e3f8ce6 0x2dc5824e818b0a 0x193c1218e369d13 0xf841478ddc9d17)))) (q (q (q (w 0xc346a64e9587be 0xc446a64e9d8626 0x13943434e9f8616 0x3a9605189629d47) (w 0x42c19186e706dd 0x2ac40d883cf0e56 0x3a9e1f787951546 0x17aa37fc6ff08e5)) (q (w 0x114432345eb8b3a 0x35c62278d708c8f 0x281a39ac56b0e69 0x188c3e74a078c36) (w 0x2d8e3108b628f9f 0x3a5a39fc7510e7d 0x113467f4e978e96 0x39de3a28e7699ff))) (q (q (w 0x37026e9c6231ba5 0x544334dc18c42 0x37de3108df690cf 0x39b2742c2871d09) (w 0x188451c4e6d827e 0x32ae3108caa9473 0x2c626a9c6211aa5 0x168c7404b198ca6)) (q (w 0x2e964968ba49d03 0x339240bc447102d 0x193442b4ce58012 0x33be3108cee90af) (w 0x1eea440cb571101 0x8c421147bb8412 0x38fe1148e3e8847 0x34b25d8c2311761))))) (q (q (q (q (w 0x18746fe4d2d8b32 0x399e4da8e669bfb 0x31ea72ec1651cb9 0x188c6764c7b8e8a) (w 0x32c00380cc99db 0x1a1403684c68197 0x18745c440cd8d06 0x219e11a88669713)) (q (w 0x124261cc7511871 0x168c65544918e8e 0x330e3a38cc29957 0x38fa65fc00f197d) (w 0xadc3564ea98e9a 0x38ce4c18e328d5b 0x338a642c0311909 0x1a544b74eab8496))) (q (q (w 0x3abe272852a9d5b 0x3ac64e885091139 0x3ace43c850911a9 0x3ad60098017122d) (w 0x33275bc4db098d 0x3aee2378eb98ca6 0x194c35f4ebd8c9e 0xd7c1c74ebf8ca2)) (q (w 0x3b0e15985a49d83 0x233a762c0310725 0xcfc1ca4ec783c6 0xa141124ec98266) (w 0x3ad419a833f1c86 0x3b2e0348c729d6b 0x1a14341806d052d 0x1b415882969d9b)))) (q (q (q (w 0x197a767ca55148a 0xd8c1c74ed18c8e 0x9341c64ed38e3a 0x1a142e086b09dab) (w 0x3b6600a8dea9daf 0xbfc11a8e2f0022 0x188c5684e2f85f2 0x129c33e4edb827a)) (q (w 0x3b7e07e81a29dbb 0xb945f18031018d 0x3b8e07e81409dc3 0x13a772c28705bd) (w 0x100471b4ee7893e 0x21bc1ef4ee98806 0x10041178b0d10df 0x3bb6098838e9dd7))) (q (q (w 0xf72777c6a30e79 0x5410a4ef1856e 0x3bce327800b0022 0x83a77ac33110cd) (w 0xbe44a64ef7802a 0x3bee2b087009df3 0x10fa3f3c7a70fcd 0x3bfe1e18efd85fe)) (q (w 0x36ec1f0806b0345 0x11342318cc89e03 0x18742e84cc988a2 0x3c162a186de9e07) (w 0x1d92783c54317d1 0x3bd47754f09823a 0x3c3618482e29e17 0xf8c1f0840d1de9)))))) (q (q (q (q (q (w 0x3c4605682e69e1f 0x3c4e18583111de9 0xf6a78ac33d07b9 0x3bd41c74f178312) (w 0x3bfa78cc037048a 0x18c40d4eff8ea2 0x2b4424a8b689e37 0x198a5b4c5870b1a)) (q (w 0x170c7804f1d890e 0x34009881a9e3f 0x3b160198ec49e43 0x3c8e24d84990e45) (w 0x3c9619e83310e01 0xf741f180631695 0x3ca615c8be29e4f 0x1a1278dc0311e35))) (q (q (w 0xe3a795ced7057a 0x91c77a4f2d826e 0x1caa797c38f0726 0x1cfa623c5bb188e) (w 0x4fc1c94f319ada 0xf943f286be9e67 0x100c2008e410626 0x140c31788311562)) (q (w 0x241c47d85e70eaa 0x199c20288c3080e 0x100472083130c2e 0x1d0a3f2c7550806) (w 0x1a244804f358c42 0x1c8a79cc9051e6f 0x1d443378bf397e6 0x1f944814f3b8786)))) (q (q (q (w 0x1c746b587228fcb 0xf0c79fc66f1e7b 0x3d0e09e8de89e83 0x1a8c6e480dd018d) (w 0x3c35f84e50d32 0x94c0a0830d1bea 0xe1c01b8ef30792 0x197c331836904c2)) (q (w 0x15e42c18723181a 0x188431186670e9a 0x33c41de8ef29b93 0xedc7794df58e3a) (w 0x102c1ef4f45875a 0x1a40368b609e8f 0x10b63e1842c9e93 0x22e400880151149))) (q (q (w 0x1b8a3e1c8b90016 0x2c42748b9918e 0x3d2e4f680150022 0x3d3600a800b0421) (w 0x3d3e30d86211385 0x54008800b1241 0xc4c21f4f519392 0x1d1c21f4f538e8e)) (q (w 0x1ce435a871c9eab 0x129c5d54f578e8e 0xccc1c64bab812a 0x3d6e0b588d69eb3) (w 0x3d527aec1d314ae 0xe3474e4f579eae 0x3d863338cde9ebf 0x8d410787031ebd))))) (q (q (q (q (w 0x440058e2d061a 0x1bbc37d8867002a 0xc347a98f570caa 0x1c0c7164f539eaa) (w 0x54779886715ae 0x104c20b8747161e 0xe346a64f559ea6 0x54005820f1eaa)) (q (w 0x1d1c587801110ce 0x3d4c2098417046a 0x1c743998ba89eab 0x3d547a986730e8e) (w 0x3d4e377871c9753 0x22144bd85db1755 0x2614466897f12fa 0x271425389d29757))) (q (q (w 0x3d5e0bc8f5a9eab 0xecc7adc7031a99 0x4400a800b105a 0x3bcc329886715ae) (w 0x2ea41e183bd0d46 0x2e662538b989ebf 0x3d827b1c4070e71 0xf0c77983b3058e)) (q (w 0x38da7b2cba9077a 0x3d9462283071d7e 0x2ea41e183bd0e8e 0x3d9604a89ce988b) (w 0x1ce4387830d0d7d 0x311420b8ba90e8e 0x1c0c4b24ba99ebe 0x3d7e3818966988b)))) (q (q (q (w 0x2c4944f6793d2 0x230a7b4c011002a 0x273a7b5c17302f2 0x23327b6c9630e06) (w 0x39944b14f6f82da 0x293c52b4f7192da 0x4400c4f7385a2 0x3da64f18f689eeb)) (q (w 0x38b2563cac705a1 0x2a5c27a4e2d802a 0x2447b94a9785a2 0x25ec2848baa9eef) (w 0x295a5d5c8850c4e 0x9ec7bb4f798122 0x186c2a18dd09eef 0x125c24e8a069ba3))) (q (q (w 0x23a432b8a06892f 0x2d8424b847319fe 0x186c2e58b9516ae 0x28c27c44978a86) (w 0x3dee3858bc4893b 0x3caa7bec39f085d 0xe3a7bfc6850d6e 0x38527c0c33f1c2a)) (q (w 0xecc1c64e159bba 0x20463a688109f07 0x3e16094812f0421 0x3e1e3a8866f1ac9) (w 0xdb47468a19041d 0xda41c6838f006e 0x37244f34e8d86c6 0xda41b1838f1dda)))))))) (q (q (q (q (q (q (q (w 0x3e2e05189c49f13 0x7527c6c0a314f9 0x1bcc4f44f8f8146 0x3e267c489670e06) (w 0x3e46177809115f9 0x33a27c9ccf908e5 0x3e56395862d0dce 0x3e5e32a86510e35)) (q (w 0x266a7cccb5d1339 0xb7a7cdc9ff14c6 0x3d427cec3dd0706 0x1b8a7cfc3bf078e) (w 0x1d2c7b14fa1867a 0x3e8e07f85869ec7 0x3a3a550caa10b79 0x177c3ff4fa5849a))) (q (q (w 0x2e1e1f98b869f4f 0x3ea62f185df1001 0xb3a7d3c5e31f4d 0x1b2471247df8fbe) (w 0x302e1278c0a9f57 0x3c9a7d6c7650f5d 0x128460d4f27851e 0x3ec60c483de9f5f)) (q (w 0x2d1a7d9c11903a1 0xa4c1714b478a92 0x29c5824fb5967e 0x3ede2ec862e960b) (w 0x1d94403c80708ed 0x198412f8cde9f73 0x29de1918a769f77 0x1c7a7dec6670e39)))) (q (q (q (w 0x90c74c45af8b5e 0x212e3c1884a9d33 0x3efe40882b71651 0x3f0634b84b30d0d) (w 0xd627e1c48f102d 0x123c42b484d909a 0x18b419284d10a9e 0x2ef42dd872b0c5e)) (q (w 0x2b84558882f079e 0x17643ce8a0f1546 0x315e62b85209f8b 0x311e5588ae1188d) (w 0x36da7e3c08b05c9 0xfc0694fc99d22 0x123c2ad88569f97 0x18bc0d8872b09aa))) (q (q (w 0x3f362f3862d0e5a 0x3f3e37983bd0e3d 0x843fcc48f0ff1 0x135c029855b01d2) (w 0x744316862f0e56 0x21ac0d981b103a6 0x1f743cb876d1522 0x5ac2f383cf0fc6)) (q (w 0x1764660405387de 0x2a54219455b82f2 0x3f4e41285249fa3 0x3df27eaca0f03a5) (w 0x11547ebca0f0fda 0x3f6e2ed8d6e9fb3 0x1c8a7eec6951021 0xf1c35086730b36))))) (q (q (q (q (w 0x3f860b583ce9fbf 0x9f27f1c6130b95 0x1bbc39d427784ee 0x10bc1b983ce84fb) (w 0x3f9e5ed86c29fcb 0x3fa634685030e0d 0x1f74167837b0799 0xddc3ef4feb9442)) (q (w 0x3fac3f68a6306e6 0x13a423947df87da 0x337a531c6c31622 0x3b3e3228ecf0d6a) (w 0xc9a7f5c37503a9 0x9d413c823b0472 0x9d62ec872a8477 0x168213cc6a108e5))) (q (q (w 0x2e745aa43278c8a 0x2d5617482d28b43 0x3fb604e80970ec5 0x298a7f7c6951b19) (w 0x2442164a638aca 0x293c168442d85de 0x17640bc8c469fe3 0x2cfc0348dfc9fe7)) (q (w 0x29ec7f94dfd8d16 0x1fbc3ee8ff382f2 0x129c60d4ff58fda 0x1eae22f87aa9fef) (w 0x207e3d4881f0b29 0x3fe615882bd0d0d 0x1b0c36286a519e9 0x29e62918a7899eb)))) (q (q (q (w 0x2f8c73f4ffb99ea 0x93473fcde9071a 0x3ffe34c88109ffb 0x1f7450a8c75079d) (w 0x5e421887ed141e 0xbf414385a498eb 0x400e64d877ea003 0x1b12802c11902cd)) (q (w 0xe32334c6690a4e 0x1a1a803c35f06ca 0x28c52b4cb19962 0x402e2ee8c46a013) (w 0x389260fc33f183d 0x4641c9500d8482 0x1afa807c1d5046e 0xabc038495592aa))) (q (q (w 0x46c08e84d900aa 0x2edc0d983d10e5a 0x1e943cc876f1562 0x5ac1f788371062) (w 0xbbc04a82d080ab 0xcba038c9a113a2 0x92c73f42af8fa2 0xa3c662432f801a)) (q (w 0x33160c68f0e8fa3 0xe52808c4750cc5 0x540058011041e 0x71a809cef5046a) (w 0xacc2135015856a 0x5fa80bc3df07c6 0x1cb280cc75f0f1e 0xe646ca87ff09aa)))))) (q (q (q (q (q (w 0x75452782d4a037 0x407615b83e0949f 0x24453e501f8582 0x28440e9502185de) (w 0x2ac43a08f94a047 0x3e56507882f0f3a 0xb34812c2e502a1 0xb36174808b046e)) (q (w 0x3be10580ef055d 0x2444a0861d111d 0x409e33986c4855f 0xbce1ce82f30865) (w 0xffa1ced01507c1 0x24454447e78fce 0x40a632285c0a02b 0x2552815c3f911a9))) (q (q (w 0x40be18a902d8ce6 0x542818c4cf08e5 0x40ce04580a31cae 0x2732788c2911e21) (w 0x187c46b50358cce 0x40de72d85e71186 0x204281cc66712dd 0xb9a81dc2c10572)) (q (w 0xbbc80a503d8182 0x40fe06e8f0ca02b 0x1982820c58f1f0d 0x41167de90438db2) (w 0x2262816c3132059 0xac45be50479cb2 0xe4a824c741129a 0x5b45c9504b84ca)))) (q (q (q (w 0x1d0433390449727 0x19843378f68a08b 0x40b2826c6451b6a 0x5841b7502d8e82) (w 0x198a827c7410e3e 0x2746c550518cde 0x41560dc83dea0a7 0x15ac79250578386)) (q (w 0x416e337871ca0b3 0x417633983150d89 0x417e14182fb05c5 0x4042752cea511d9) (w 0x248c80c5011846e 0xc0412082e4a033 0x9045fc82e4a0c3 0x8d40088f4ca0c7))) (q (q (w 0x348413e83449e9b 0x419620881890372 0x419e37d83bf0e3d 0x1a6c04350698e82) (w 0x3c088829b038e 0x9f439e8345056e 0x3fc0b340878e82 0x28ac37c834515fe)) (q (w 0x1d0402483c7171a 0x1d047cb4111a0d2 0x41a4088886695ff 0x9f47018e768223) (w 0x44657f8110a0d7 0x12602483c702cd 0x1bbc56b8b8d1de5 0x440d1506d8e82))))) (q (q (q (q (w 0x103c008506f802a 0x102c7b450719586 0xddc1695073881e 0x1fd43e39075963e) (w 0xc3c18a8866a0ef 0x3bc62078ef0a0f3 0x27d25c9c5db1725 0x21c1ef507b9606)) (q (w 0x21be43783dc810f 0x1d0433983150d7d 0x38b64fa8e2ca0fb 0x4072665c40f1995) (w 0x2b1c317501d881e 0xbbc04a87be958f 0x1be48018cf4a0ff 0x40741f089470562))) (q (q (w 0x3bba801c741081e 0x41f2777c741081e 0xe327efc7411fbe 0x2c008901d841e) (w 0x11c43058aa8a0fb 0x1992238c74108de 0x16242b087010dae 0x127c026802d005e)) (q (w 0x2a14114822f02ce 0x127e3a085a70e3e 0x24842ec8509039d 0x2a6c494881b0032) (w 0x127c08c812f154e 0x25040c68189036a 0x75c0b483cb0402 0x28c253892a836b)))) (q (q (q (w 0x73e4ed890313f6 0x1b6c2c48475139a 0x8bc1ee8dbb068a 0x169c38f81d702d2) (w 0x73c7b6449f8e82 0x162423a86570dca 0xf6403481a3118e 0x75c0b48667093e)) (q (w 0x1d0454285a703e2 0x15b408a449f82a2 0x1b5c323411581ee 0x73c23a85890cca) (w 0x38412986c3139a 0xae41608167008e 0x5a41148151093e 0x169c38f811503ae))) (q (q (w 0x11e11781f10e82 0x8bc1a286d91be5 0x2ef2070c7410e3e 0x23e44808a9d094e) (w 0x3304417890711ee 0xae407285030c5e 0x1dc03180e11586 0x4a40ac85830346)) (q (w 0x5a40238119025e 0x11e2d381f103ae 0x2c9c7ca837903a1 0x258c4c888d507f2) (w 0x1a2a03bc9d111ee 0x36ec78083450db2 0x195c2c440e187ba 0x68c0828129022b))))))) (q (q (q (q (q (q (w 0x2c5c160806b0d0a 0x7c40eb828b01c2 0x28c6b04167845e 0x274c4e288d913ca) (w 0x1c7c0b3804711f6 0x1d0458985a7150a 0x6d40f881d702d2 0x11e30d862102a2)) (q (w 0x59e50185d913b5 0xb443e28a910c5e 0x6d60a890471f32 0x73e44e85d9111d) (w 0xbbc03885d91325 0x20bc168862f039e 0x1c6409880b0f8e 0x1c47c28c310b11))) (q (q (w 0x11b423187010db6 0x19c436185030a56 0x25043a09035036a 0x1c62d3815104e6) (w 0x1c41a2c66713cd 0x1d042d38a850e3e 0xac414482b70c36 0x77420683e107be)) (q (w 0x11e023822f0c42 0x11c038c6230401 0x23540b68076808f 0x3e5203bcf4f11ee) (w 0x36fc501849f87f2 0x276c48188e10146 0x1dc380c667133a 0x1b9c54281e502a2)))) (q (q (q (w 0x7c43a085a70e3e 0xfe46318dbe918f 0x274c4e288d90146 0x231c4f588fb132a) (w 0x2c4c2d3871f0dce 0x7940f881510e82 0x11e31080470c36 0x1b9c3938fe90c5d)) (q (w 0x1fcc6068ab11522 0x176458f89cd0fde 0x3d3c4e88991111a 0x10cc0e988f0918f) (w 0x18bc41b87f50f4a 0x5444a090471f32 0x20042a68cf49537 0x141c2828b87001a))) (q (q (w 0x224c44e80190a06 0xba4176888910fa 0x10cc58f842f0c5e 0x8c43a087ed105e) (w 0x142454a8b1e9127 0x224c50781d310f6 0x74c28487d49127 0x2a6c44988f1110e)) (q (w 0x25040b4818d0312 0x3e64563489382a2 0x14aa54dc151208e 0x2a6c64d86c309c6) (w 0x9cc15882b5038e 0x1d04449901f07c2 0x224e0a88941081a 0x117a563ce83120d))))) (q (q (q (q (w 0x2c7c41084d3132e 0x203c3f6859509ea 0x283c221848b0aa6 0x74c61a8bb50f42) (w 0x5a41ce4c318a12 0x174c0e78ac71862 0x250420688c71126 0xb4a449c61b02a2)) (q (w 0x231e3f68a2106fe 0x22441778b1f1f22 0x224c47d899512ce 0x18840a181dd1282) (w 0x57c0b2839702a2 0x3f32449c071008e 0x2a4436481b106b6 0x1fcc7b687951562))) (q (q (w 0xfe45d38b270fde 0x26444d188d502da 0xd6e7a789d111ee 0x2a445de84f10c5d) (w 0x2e9c3f687f3153a 0x28c48388f91186 0xfe45014c319c56 0x18c0d14c6391c2)) (q (w 0xadc1618dbb01ca 0xba42818c630d86 0x10bc219862f07ca 0x33d63a087ed105e) (w 0x2404482828b1b09 0x2c9c25084a70d96 0x230c5de85bb07f2 0x2a740e9890711f2)))) (q (q (q (w 0x33d60b48cf5141e 0x153c25185071099 0x32045de862f0c5a 0x2ac441787030a4a) (w 0x74c3ce8a0f15c2 0x23c44c988cf12ba 0x33d44cb898d1342 0x213614f81691862)) (q (w 0x2a442ca85070c5d 0x2c9c3f9881d0aaa 0xfe41a98ba70eb2 0x23cc47c88c302de) (w 0x26c618890711ce 0x232204dd0330142 0x10cc3178c6305d2 0x1d043f6882f085e))) (q (q (w 0x23840b689da903b 0x407c18788109863 0x240c61881d299eb 0x26c40e8a0f19ea) (w 0x186c1ad884d203e 0x33d44ce409b82a2 0x2c4c1ad884d0136 0x2e9a04dc1510c36)) (q (w 0x186c58080a32046 0x23ec4ca89c511b2 0x7c40f2809b13d6 0x11c1cb81631126) (w 0x11e0a886210286 0x20bc3178667208d 0xde44b7409b941e 0x140c62f86c282c7)))))) (q (q (q (q (q (w 0x1d04417886b0c5e 0x14241bc888286b7 0x24343ac8848903b 0x1c9c1bc83f70d26) (w 0x133c80c84a70e56 0x1624227856108e6 0x16c23a80271562 0x13d427b8831088a)) (q (w 0xd6c405881d0c5e 0xd6e07581190dce 0x24f21fbc4091925 0x19cc338831906b6) (w 0x7540e98aff02c6 0x3e647e841638136 0xf8a1adc151208e 0x19cc349c8671e9a))) (q (q (w 0x5a41fb816306b6 0x6ac1e5809b03a6 0x199c481409b95fe 0x40d44a0809b02c7) (w 0x1ddc410409b82a2 0x20bc2ca8255008a 0x122c433877d101e 0xf743d08a0f0aa6)) (q (w 0x6dc0e98bb5186a 0x4052022c50902d2 0xf940df826f200a 0x1141f183e110ce) (w 0x11617781431766 0x3d340e9816907ed 0x6d43e286730eda 0xbbc022827305a2)))) (q (q (q (w 0x250404d81cf158e 0x40d42d3871f15fe 0x5440ee8741150a 0x352c3798e42808b) (w 0x1144ae8703133e 0x1162d387410e3e 0x3d341ee81b707c5 0x1141df83c710ce)) (q (w 0x11c31085a715fe 0x2c7c7f582d2808b 0xbbc3fa87c70f4a 0x11630d80448137) (w 0xefc7c48337209d 0x352c4f48f690812 0x1144b385a70e06 0x11603880470e82))) (q (q (w 0x3e7c38f86e700ed 0x240a038c5a70e82 0x230c03bc3f917ae 0x219c80b41b5920e) (w 0x1d043808a8486b7 0xf1c837835a87ef 0x2bfc03883f7077e 0x1c630d8b130b4e)) (q (w 0x27941cb8ab52099 0x1c0c2928ba713d2 0x1e745078ae10fda 0x28c58989d303a6) (w 0x23642d3861b1602 0x23ec4ca89c512ce 0x7c40f2807113d6 0x18843a08047008a))))) (q (q (q (q (w 0x1e9467e404582a2 0x18bc139883707c2 0x3032023d0471536 0x1c0c4e780718dde) (w 0x35f21adc963139a 0x226a1fbc5090136 0xfdc380c70300e2 0xa8c12c87e68eef)) (q (w 0x10c416882d306a2 0x20dc3fa87c7163e 0x220c28482ef0c5e 0x11a40ec969121a) (w 0x1f9a3bbc1510eee 0x10c416883990546 0x1fd43e38b1f05e6 0x1424177862f106e))) (q (q (w 0x1ddc47388fd10f6 0x250439283cb103a 0x340c72142f382a2 0x5a425390031336) (w 0x1e9440581d309ea 0x14243178837105e 0x264c443898f008e 0x250457f82f311e2)) (q (w 0x1c0c4f9404782a2 0x122c2ca882108be 0x18c422284d30aa6 0x204c41b84f509ee) (w 0xf8204dc5090136 0x3c82043c411010e 0x1f14239876d03a6 0x3e6454282d10cea)))) (q (q (q (w 0x9cc34a869b078e 0x3bc41ee886f1e9a 0x21c0b4818920ca 0x174c39d873d0df2) (w 0x6ac208835b008e 0x41a457f82011282 0x1d042d386230c36 0x11e02281510c42)) (q (w 0x21e4098ead1ee1 0x279c381807113d1 0x11402389670b4e 0x23a429e8114808f) (w 0x1c6c30d906b04fa 0x3e7c20787410dde 0x1d047b68a2b02b6 0x1ce2038c5a703e2))) (q (q (w 0x1d0434e828b01c2 0x4a407b804881c3 0xf741ef81a31e9a 0x41a430d81111586) (w 0x176c7e940498b4e 0x276c4fd80a303a6 0x3de47089031862 0x1be436185230c15)) (q (w 0x3bbc4a386a3061e 0x3f4c6df41158e82 0x3da1adc5db05e7 0x11c402480e1022a) (w 0x3862d390690c36 0xe664b787031401 0x19d67a6906f07c5 0xf1c54286730731)))))))))) (q (q (q (q (q (w 0x103c088906d0cea 0x11c4834807101c2 0x7c43a0861b0b4e 0x4544f3407183ca) (w 0x12630d89e30092 0x1248398fdf13cd 0x7c403889ad13c6 0x1784400404983ca)) (q (w 0x12402340718bca 0x1163108151008a 0x34aa023c7411a59 0xcf41c980470a96) (w 0x3bb42d38131150a 0x199c39140478c36 0xee409380468093 0x30b2022c0450e82))) (q (q (w 0x1e946df404788ea 0x1fb40b48fd481c3 0x1c43338bf28223 0x2bf411c83970ece) (w 0x25dc488874114fa 0x9742cb41159302 0xe9a11cc903024f 0xb4c1f883f504b2)) (q (w 0x1f143f984310866 0xc8c5298bb68733 0x3abc40843a79f2a 0x270c0b988d487e3) (w 0xe3c0ae80488bcb 0x38ca0aec3b90e82 0x9f48348b8d083a 0x176404d898b0dde)))) (q (q (q (w 0x50c3a083f70ba6 0x11c3e2477792fa 0x8dc5b882d30b12 0xee41c9838f0e3e) (w 0x169c3bb895b0262 0x1424177861b0e82 0x2504442862112f6 0x11e31182010c42)) (q (w 0x1dde3b587ed20e9 0x295c17787a1141e 0x25044b18f4f111a 0x10b240ec6230c42) (w 0xfb480a837906fe 0x25ca216c96513be 0x360c3d08a0f0eee 0x1424177842d2012))) (q (q (w 0x2e34433906c885b 0x26c13e86ef083a 0x2bfc3a083f70ba6 0x203c0438cb08137) (w 0x1e843d2896d04e6 0x25948048f771ee6 0x142421690690136 0x3f12043c14305de)) (q (w 0x296c44b409b87da 0x227438083271f32 0x1dac381889b0136 0x22240bc90090f42) (w 0x20740438883111e 0x188c31089410c36 0x2dc469540878b4e 0x3bb4542871f0726))))) (q (q (q (q (w 0x21c1fbc1310772 0x21e0a887410b4e 0x10cc11b83970725 0xfb47f9442d85a6) (w 0x21c02347019546 0x188c100804502a2 0xc9c38189e8808f 0x21e4f589e512ce)) (q (w 0x21c3bbc131182d 0x1fb41698e13046e 0x1e845078f770ed6 0x274c448900905de) (w 0x2504023897f138a 0x1884311804502a2 0xdd408a40478c36 0x10cc21882a306a2))) (q (q (w 0x2eb2043c2d105a6 0x1e843b5808705d2 0x20bc31785030fda 0x262a043cdbf141e) (w 0xee4174849f1fde 0x50c043895b0732 0x140c3b689811222 0x36fc507882f0c5e)) (q (w 0x18bc4c28507130e 0x283c570882f0a4a 0x28c72f8dbf0f3a 0x21e4bd897d119a) (w 0x1f8c21882cb07a1 0x135c3fc41158fe6 0x18bc316855701d2 0x2a440d881b3142a)))) (q (w 0x176c08a87970eda 0x3d3c2f288d507d6 0x25c4d1891f138e 0x186c310809d0146) (w 0x1d3 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(21,128450951049373550557331463),(34,8265145753304449794201),(35,554664542298627313493231542303),(36,140753663361208),(41,2535548817783202240660741470543901),(42,58654720843010786032086032033536745488),(56,123314123386407213708361757),(59,47757181997696025540935709),(67,2497987030332364791039567923689525409604821023),(77,47688589932263962165024123857087684634),(85,824246152782291087),(101,927837191354318991),(102,8707921672962785788108),(112,1950108668511100942),(116,552168409207205689857002430479),(119,282270278373146871828672757766),(122,127242468005662085500534803),(123,594281949060922058405206155311),(134,85837127803408787347546131),(136,176482018385934),(138,129357461045743320324849679),(147,139104395444254),(150,101167351931015),(156,7158165463547197513866),(164,5801442612927300169785577878724622),(168,1425454),(170,1049463522311200918),(174,1085490118025167001),(177,15637659678),(179,1135039062123225181),(210,981886983952629915),(211,8412728724089973891266),(218,76168156509463804583092254),(229,104575478007447634317598735),(231,9298140877039728304144),(263,873790146729820294),(264,873792345753075846),(265,873796743799586950),(266,124804368777350),(272,14905419600110310195234),(273,873791246241448070),(274,873793445264703622),(275,873797843311214726),(282,107214464712872),(284,16979836958),(285,2028404386284037923464322595741730),(286,1324087980348211239),(287,1324087979945549830),(297,819750800968704134),(302,1139543208487010334),(314,14020088509750865256508),(315,17780452848009533727295386665674227718),(316,76473450488747293545136322),(318,1153060609137017020),(319,10994520702001000833034),(320,10994736881380184383498),(331,837765199746654346),(332,1053944579064430763),(333,1053937981860438154),(334,1053944578930204810),(340,25942769225122153660684405521167855167062856146970),(342,269902968788159846498022473789),(343,67403444263210696227151887),(358,3288653839),(364,100067437764751),(366,833262149740863630),(377,32342160285471891861512206),(398,1080969475564880016),(399,7084382990303103352984),(403,139104530292918),(406,282280554095039643588122443794),(407,828762948562706567),(417,837769598330101906),(418,15638200416),(419,1089973376486105234),(425,4612122915974116999197),(426,14020966716625669070901),(428,63140865383266934065693321275441217602),(429,32342344752912628957028366),(453,828762947891413043),(462,66497856896844568011686036),(467,303562447249370634272329566855332161118237),(504,72846045714492014896480400),(507,1153040264346394777),(528,1135012671898730652),(529,633901773675279393490155708573),(534,792372905794208187097280798734),(554,1288059732078313497),(559,14794739153262386675778),(568,9335083948771970334876),(571,179225227747334),(578,127557241856135),(584,1139543212648267957),(587,1094502817858281626),(590,12322780866295170981919),(599,12175328513094859710474),(610,1053962173398221003),(611,981897982156300426),(612,1053955576194228362),(613,579423041812259353445935464586),(614,1053962173398212746),(648,878304192523108507),(649,8892357580805304344770),(651,932356186829086879),(652,1094496769738457235),(654,1085491219147604166),(656,8892357587952331268290),(658,104576031414278396255133725),(662,1080987069898670224),(663,8265100726655300206736),(666,127558517252313),(668,1522279351851835410),(671,1067475172176052429),(677,1089990970819895442),(685,37782510941179011878084630),(715,1139543208419901470),(717,1026940025743884441),(720,1153054011597332646),(722,100617126535338),(724,72846451646456524242100418),(727,1153055660126437529),(732,29319845736436971480891418),(736,129207784546474),(743,8670960626972128403595),(754,8043708243427744768027),(757,8412728729038447386818),(760,9335079443522806939842),(765,9335079445721964413122),(767,1139531116141191322),(770,9335079443521531822237),(774,1135030266232520860),(775,8191286722711960797323),(779,140753663295664),(789,1139544862318485724),(798,5192883711030522651565709531349186),(800,23757406307),(801,23757471843),(803,16242262243),(820,1153054009248317585),(826,4624929188013632979045581614989468),(829,13355929156955920621615),(836,133606434652190),(841,8412557569709464420506),(852,1562817794536857656),(853,1135039063399415980),(854,1080994218401956011),(855,9298244509317973385424),(856,1135039063399170220),(857,1067481219825541326),(867,9335147001365508333762),(885,289712427268365146958739079202),(886,1675407238955171892),(890,139104530219221),(895,76473598022154291630325941),(896,1032515439619671655611617468447),(898,26106282038),(899,16175169744),(922,134706416558269),(927,127557845917879),(932,2072801),(939,1843393),(940,14351864145614343323654),(941,8191291231259122057351),(942,14499438098204019736582),(943,14647012050793696149510),(944,14315123789751604543522),(945,14942159955973048975366),(946,15089733908562725388294),(947,15089887040847405711394),(948,3449143),(949,3481903),(950,3514655),(951,3547451),(952,77681232218344158275428366),(953,14499591230488700059682),(955,12282282137),(956,76171182131347188388020378),(957,3350797),(958,3481873),(959,633901773380095464461989068988),(960,3547409),(961,14647165183078376472610),(962,1589821252104175642),(963,3350805),(965,3449113),(966,3547417),(969,3318043),(970,3416349),(972,3547421),(973,37782916774041236120223758),(977,140753864425625),(978,3547423),(979,14794739135668052885538),(980,14499591248083033849922),(981,34458075586175828362805302),(982,27112914998),(983,27381350454),(984,846779546028261515),(985,3186983),(987,3350823),(988,3186987),(989,163425616307353245215308726278),(990,3350827),(991,2398346971951317467150),(993,810742502202212376),(995,3547439),(996,247603725700719154157431570448),(998,3350833),(999,100615985512590),(1000,846779546028187787),(1001,2629943),(1002,157786428899408),(1004,3547447),(1005,783706608773414958),(1006,3383611),(1007,37781330205429361757511722),(1008,32342381569829139229523994),(1010,8265010643666361106462),(1011,2515266397298923014271456770277404),(1012,3350845),(1013,80273610948675),(1016,64080595611984007657504902),(1018,3547457),(1019,3187043),(1021,3187015),(1022,3318091),(1023,14942313105852063088706),(1024,15052993570294320398402),(1025,1058456975657246874),(1026,101167352062102),(1027,224305204486150),(1028,80273610948709),(1029,3383631),(1031,3481935),(1032,16175169712),(1035,34458075586179676921987090),(1037,711649014735487006),(1039,30226429389155004641198104),(1041,190769629986872),(1042,2842911),(1044,3514715),(1046,1089951383434608754),(1049,12765628834750780792858),(1050,131951194357894),(1052,702641815480746012),(1055,3383659),(1056,3416427),(1057,32342381650910976496230442),(1061,269902968788123804504984715298),(1063,1053922586415644778),(1064,1049464071731642562),(1065,3416435),(1067,35365286459720864111280180),(1068,1094496769738727571),(1069,225),(1070,1562793056464879630),(1071,1292566082363998234),(1072,11585118278274758623261),(1073,1950108670390165526),(1074,837771247530205330),(1075,1026919683100868776),(1076,1441187618846343197),(1078,209463475404888),(1079,8633923006042299809964),(1082,999913480378237063),(1087,8633918497494601515146),(1088,68916963058805820916039834),(1106,684627416971264024),(1107,1094478076094898330),(1116,73753441168057331587858579),(1123,11843057419692470886414),(1124,1153054011597127761),(1129,190767348006926),(1140,133605831188693),(1141,454667425350373421740721181635997675683870),(1156,133604757168309),(1157,1139543212715376828),(1159,819735405792378934),(1161,837749804301860922),(1163,864771402066083904),(1165,8043694749126906568850),(1166,2951834876848101343246),(1168,927821796849270862),(1170,981864992377716826),(1172,1008886590141939808),(1173,2914918868503522131982),(1174,122060556427459),(1176,70730351783723615630491846),(1178,77380550699845585422909644),(1180,1292583126337929242),(1184,927828394320977935),(1189,8891893646813913686075),(1190,9445602263284059603117),(1191,37782510941183410327478320),(1192,1945599024791339022),(1193,940939013525403965817992208413),(1194,5192920853160968408148034513666220),(1196,15571108047),(1212,13960339658),(1240,77380587606847830393323724),(1283,133605361385670),(1284,1026942225639678146),(1285,999912930287362190),(1286,122060287918151),(1287,3383583),(1288,2629919),(1289,594278926414552331282430550159),(1290,1288079525166702614),(1291,6420237140058287759494),(1292,846779546229465235),(1293,157784281120816),(1294,8264979067335235330075),(1295,133606435258566),(1296,3383599),(1297,194065882890262),(1298,194065882857486),(1299,3579064711049407315982),(1300,173179591688272),(1301,1153060609136984248),(1302,2028448957264014187371642338213922),(1303,3579064711049407315990),(1304,1058466873409683663),(1305,15839617219),(1306,100615380738099),(1307,1094496770007457994),(1308,118761216139399),(1309,1026940026280878283),(1310,564567761303963822196887404686),(1311,8412670175645416308881),(1312,2676410688265589827272813925255976131308421260),(1313,8966063485158279004307),(1314,133606502392010),(1315,238046348001294),(1316,1058448728514674830),(1317,103366643630123),(1318,1080983767806124125),(1319,1734183115005848895502),(1320,1080949676838461499),(1322,133606502391978),(1323,1288079525166702606),(1324,131952738099254),(1325,11142315338119512449038),(1326,8892199937224012447774),(1327,127556637810823),(1328,8965991420966902775942),(1329,633898146307457194596303913136),(1330,109962371203209),(1331,8412715218238961229974),(1332,9445818463007429484717),(1333,1085496714558021771),(1334,166578092195854),(1335,1288059732078305294),(1336,837771247731761298),(1337,1153060609203740843),(1338,2629947),(1339,6604497364079528575018),(1340,8892357580805304238225),(1341,1414228693312036890),(1342,1771099121151404851214),(1343,127558516924591),(1344,132506319249583),(1345,1017919073197408302),(1346,140753059119257),(1347,139104530088114),(1348,2398346971950243561486),(1349,851266649557827642),(1350,4612208495364301094992),(1351,3121473),(1352,3514721),(1353,2332724719933924086383570313297926),(1354,176478126571600),(1355,24181431311148993462222862),(1356,235859270705244),(1358,3383643),(1359,2892123),(1360,27808651491857247890653210),(1361,3416379),(1362,2580767),(1363,1134987379708313724),(1364,140754468774108),(1365,792729753295634571),(1366,100617260753046),(1367,626466576841461225469628711106),(1368,3416445),(1369,1153060609136795801),(1371,932341891634380959),(1372,14315123807345938333762),(1373,140754468774076),(1374,2097377),(1375,9445602263284059619501),(1376,133606032556210),(1377,103366643826827),(1378,842270997189091467),(1379,9298140884736309698590),(1380,7084265876919165763648),(1381,8191178609932020826246),(1382,8191142586083341156491),(1383,8191196638075298168971),(1384,14899765398),(1385,932341340804694166),(1386,77378373745326615828873246),(1387,139104530219186),(1388,2398346971951317434382),(1389,17181712591),(1390,100617126535310),(1391,2892111),(1392,3416411),(1393,16913342588),(1394,122059751022734),(1395,1153060609137115352),(1396,2744607),(1397,2951834874649078087694),(1398,132504440135849),(1399,549708249223172657682385600646),(1400,990912328639307915),(1401,127556637876399),(1402,100617059385486),(1403,1134992872366907451),(1404,8929061886975671803965),(1405,1597606),(1406,2398328957551734079502),(1407,15369756888),(1408,8265123215508995563547),(1409,16309330130),(1410,842269899086766219),(1411,932347939015483531),(1412,9334975834338937225364),(1413,869295345141883022),(1414,869297544702107818),(1415,17181745336),(1416,1153054010322264240),(1417,1135030266030686301),(1418,1058456975791464618),(1419,129206173802669),(1420,8892398125847945052354),(1421,1080987070167130256),(1422,94905289007684416478355482),(1423,1441187618644942865),(1424,2398328957552807952398),(1425,8670987639222433071242),(1426,1153055109766635701),(1427,4612208486566060326968),(1428,77380550699845585422647468),(1429,102816753819802),(1430,2398346977999235465242),(1431,9445868005901865779412),(1432,16616688737389691836617105506075492358),(1433,8633913992245169733770),(1434,8191345281055680061599),(1435,1288072926217846801),(1436,129207784136843),(1437,8670969634171181908110),(1438,633898146602618604526956314768),(1439,129207784038539),(1440,96218408665131),(1441,9039913523944877555868),(1442,7490215850328657715346),(1443,8966117539901095764115),(1444,1153060608667254965),(1445,103915594293390),(1446,96218677321870),(1447,67101840096722676924661899),(1448,11585073225236054728730),(1449,1950091627960090666),(1450,1360184397399375886),(1451,122060489121946),(1452,9445872510600199282875),(1453,9445777915214936014912),(1454,1080943079768596527),(1455,1080959577744744497),(1456,133605361270938),(1457,13893189774),(1458,7084252354570109820987),(1459,122059884912775),(1460,8412715218238961189014),(1461,8855301946026721869968),(1462,7084401006900703273116),(1463,115462613680263),(1464,134704335896755),(1465,3579082731498653745226),(1466,8412728729038447247554),(1467,15101313245),(1468,1094477526070509718),(1469,1094477526070542490),(1470,869297544030929050),(1471,8191345281055680061597),(1472,1950091627960090650),(1473,3579082729848245289008),(1474,1094496769940324502),(1475,123617277192009961460531234),(1476,1058466322915647686),(1477,140753864564905),(1478,140753864687785),(1479,122059885191318),(1480,8154384215269987958920),(1481,3579078226246335963158),(1482,999919527894032538),(1483,1094498968359362743),(1484,32342160285471893740576790),(1485,2028466290842674116885172300431366),(1486,14027399334),(1487,134156727967954),(1488,1292566082363932698),(1489,123709958013078),(1490,70730351792736862400528588),(1491,1441220604597829661),(1492,16980517057),(1493,38884340952089902338810253204984905775),(1495,68915929865478613935382674),(1496,633898146455013130037752103085),(1498,3579064710499651502097),(1499,1288061931101593622),(1500,68916557171886655438127242),(1501,14094557334),(1502,12765709902292852490266),(1503,999913480378343563),(1504,190771777732696),(1505,1139539913509396685),(1506,1099011914909311159),(1507,3579064711052628934726),(1508,132506319249577),(1509,228704928890968),(1510,4612208495364301086808),(1511,133605831123154),(1512,1103483076057931942),(1513,157240564899862),(1514,133606435135689),(1515,8891893646813913686076),(1516,4612172457769041354808),(1517,193528073035868),(1518,16175055041),(1519,1818817),(1520,73450914385104509913620614),(1521,96768768655499),(1522,190771777732688),(1523,65288414388235946016456838),(1524,122060287918215),(1525,9445831977653528838325),(1526,133606837780693),(1527,140753059119193),(1528,109413756493959),(1530,15101296848),(1531,9039467605451239817296),(1532,824256049930616982),(1533,950360688727310483),(1534,2072798),(1535,140752656728233),(1536,1843422),(1537,15168102569),(1538,133605830877365),(1539,139104530301148),(1540,3579082731499056414794),(1541,124258706907271),(1542,16376537304),(1543,129758144053323),(1544,129203220398110),(1545,11584965138294637936671),(1546,972892979441352839),(1548,133604757135541),(1549,12765561280205473407007),(1550,1974494),(1551,1094498968963309715),(1552,100066162270238),(1553,3579082724901046706193),(1554,8191340772507713495179),(1555,193528878342224),(1556,73450951463258936370118850),(1557,1153040266158342325),(1559,14497210515),(1560,1080983767805583387),(1561,101167352135815),(1562,2951834874649078087697),(1563,14497235151),(1564,134154915684535),(1565,118760544657558),(1566,104576695564619044209549341),(1567,140753864687817),(1568,1053937981860438159),(1569,133605831155925),(1570,119858982183002),(1571,1032515441575152628765896966170),(1572,134156726722611),(1573,134702725242923),(1574,2951834876848101343249),(1575,130307229188301),(1576,1139540462862344379),(1577,8191286724913869758603),(1578,122059884773511),(1579,8966203112692465148098),(1580,1878069771875614780),(1581,9039931532844889342146),(1582,7489814993673575350352),(1584,238048629981240),(1585,1135039057962213437),(1586,3394610782210705539094),(1587,60147454136610015368790030),(1588,9445818462456063041681),(1589,157784281153592),(1590,9445872510600199233693),(1591,9298240006267967611082),(1592,122060287819799),(1593,7158129430352400441490),(1594,455617246170867498827846647839),(1595,10551893426970099425297),(1596,1843407),(1597,626470204061682465020520759490),(1598,122060287426643),(1599,9445818462457673679021),(1600,12765709898993713274909),(1601,133053122068510),(1602,122059884716167),(1603,176478126538832),(1604,16617053865335653605904364094353457167),(1605,1558361475721683018),(1606,9445872497405053075629),(1607,8929224050653963911366),(1608,16175087817),(1610,1851593),(1611,133606837936329),(1612,564567761377705758646892470426),(1613,1153054011597332656),(1614,15168102535),(1615,1085495067505336465),(1616,1085496717980950733),(1617,122059885043847),(1618,122060287918281),(1619,4612208489316651565116),(1620,16980517086),(1621,133055538389193),(1622,8670969634721742938251),(1623,534854176828931903333271257224),(1625,76473192009122789901680778),(1626,238054401105946),(1627,1139516821147566234),(1628,29319845722916825340444701),(1629,1585335794821431325),(1630,122060287426695),(1631,8929066404873044705419),(1632,3579082725447916797974),(1633,76473450479740094625972418),(1634,68915671624569631903293579),(1635,1058449279075721355),(1636,1135039063264878779),(1637,1139539910891774106),(1638,1058452027854921882),(1639,10588994098295986184221),(1640,1094477526137757862),(1641,8412710713539151020189),(1642,122060287500423),(1643,16175087823),(1644,17181663391),(1645,999917878022160519),(1646,106115490046128),(1647,1044959370579132584),(1648,9445872510601608790221),(1649,8929061901822569136274),(1650,1089973376687267975),(1651,14899814550),(1652,140753864425561),(1653,1085496717980852429),(1654,100953275647418391828496463),(1655,125358218330254),(1656,1153055660596273321),(1657,8265136760399987286172),(1658,1085470326144581777),(1659,125358889861314),(1660,15168299209),(1661,122060287697031),(1662,157240564899854),(1663,1026942225639629000),(1664,9298249016765891453144),(1665,1139543212648235177),(1666,16309305557),(1667,1153049062452682921),(1668,8966117539350199099539),(1669,2097371),(1670,2072795),(1671,127557845917849),(1672,140751985369257),(1673,1441220604597854264),(1674,1974491),(1675,1441220604597854256),(1676,8265006136766252679319),(1677,1153055660596191413),(1678,139103791669429),(1679,9445872505652396908717),(1680,139102986395829),(1681,8929070911221921120426),(1682,1843419),(1683,842273746773524627),(1684,102816619479187),(1687,1153055659522449589),(1688,842273747780214938),(1689,18136064235225958058344462),(1690,9445872505652396794013),(1691,7084346957107501006992),(1692,16174932173),(1693,8670969628123868012742),(1694,9445818460806795698345),(1695,851282596369686674),(1696,1099011913835520147),(1697,122060287369351),(1698,124258706972807),(1699,1089990971155439762),(1700,13892804755),(1701,140751985254553),(1702,819754099772031030),(1703,7711175920355039723542),(1704,73449401725068866288173190),(1705,1094495120471482569),(1706,101167351095335),(1707,1153060607324782773),(1708,1153060607593250997),(1709,27808651491856697866313753),(1710,2974031),(1711,309517351944682982885281710094),(1713,6715367030839668039826),(1714,1153049062452764841),(1715,9335137989768072790221),(1716,1153027620096901169),(1717,1135041812513890484),(1718,77380550704348084531822772),(1719,12765561280206010277917),(1720,116009685147786),(1721,96768768458887),(1722,999886538786586759),(1723,999917878424813703),(1724,846779546028163211),(1725,17248469046),(1727,119310904795302),(1728,1058448728716075162),(1729,37782510941179012280967216),(1730,133606435012778),(1731,122059884773465),(1732,117269494144196338226946082),(1733,122407096840658888262115334),(1734,1139543212715278512),(1735,8412728729037172129949),(1736,29319808829428677921341469),(1737,1441187618846318617),(1738,122105197422654854925770786),(1739,851283146058317978),(1740,102816485294234),(1741,792729752825897095),(1742,1058449279075868826),(1743,133606435135701),(1744,8892380107049778143374),(1745,1085463729074946190),(1746,8191286724913870004363),(1747,9445872510600199184563),(1748,9445818463007094210759),(1749,999920078253801619),(1750,8670987648019868237962),(1751,3579064711052628934670),(1752,1094478076094660755),(1753,601707171482019217629267410998),(1754,133605830910133),(1755,96768768688297),(1756,7121294495598012334134),(1757,103366643761299),(1758,9445872510600199184541),(1759,1288079523287638030),(1760,114363102011527),(1761,626466576841461225469494444186),(1762,1360178899908419598),(1763,8191327255111224582282),(1764,132506117669015),(1765,1950085030084952078),(1766,1950152650117210126),(1767,8265082710607321956496),(1768,1094500068474699926),(1769,120407194755214),(1770,9298023808193931870364),(1771,9298023808193931911324),(1772,73148203422954522642923666),(1773,8264857500385557954656),(1774,873796744135131270),(1775,8966135548799832473746),(1776,133605831172274),(1777,133605831172277),(1778,8966135553747634798738),(1779,9445831969406386192568),(1780,101167352111254),(1781,7158124910807975280774),(1782,113812541137055),(1783,9445818460804648116395),(1784,932341891634290827),(1785,1017922379652120710),(1786,9445831971606952943788),(1787,117111881121927),(1788,1135039063399309484),(1789,15168299174),(1790,581900735574761486513669161099),(1791,1026937276964856002),(1792,1017927327454445702),(1793,8744765618765524795548),(1794,633901773675225360191439995036),(1795,1876175),(1796,15570952358),(1797,128108004450454),(1798,15167774855),(1799,122060287844502),(1800,6973162020229423120398),(1802,73753440987893553203069062),(1803,16175087782),(1804,1139544311555645623),(1805,7600896314770914394139),(1806,1080966175754780699),(1807,17181647059),(1808,9445831977654804037814),(1809,19647110851798349423779854),(1810,8929061902373466046630),(1811,128104850071694),(1812,134154445988024),(1813,7600923336362504347663),(1814,1089970077414260850),(1815,8412584591307564245134),(1816,564559297937638673671957897362),(1817,837768498281513018),(1818,986391134678106271),(1819,8412526042313250930856),(1820,846779545692659851),(1821,7158183480145401471146),(1822,7158183480145401471149),(1823,9445868005352243855529),(1824,810742502202261534),(1825,864790096045736000),(1826,7084337941660231131200),(1827,7084391984856363483200),(1828,102816283992218),(1829,133606434980006),(1830,133606435258534),(1831,102816753819818),(1832,101716571013289),(1833,76473487157030168680571050),(1834,986391134476787871),(1835,842269349196808334),(1836,1080977166776803345),(1837,1134992874514653275),(1838,977386684672082064),(1839,8264979100320718872634),(1840,1860030631871332366),(1841,12322906976431257542726),(1842,12322906976431257542670),(1843,4746529559774594979481672800354320),(1844,70730351788228314701971594),(1845,8191178614879823151238),(1846,100617260753031),(1847,124258706989203),(1848,986391685037899935),(1849,4503205015900996322278172613755014),(1850,67103352927907749632868498),(1851,139104530301116),(1852,14020088509751536353357),(1853,1094495116310208651),(1854,124256626532487),(1855,7158165463547868733606),(1856,1153043564492038328),(1858,1085496716369977517),(1859,8670969634721742692491),(1860,842269899086880907),(1861,8375632554165831827623),(1862,1103488573884522677),(1863,130303873360038),(1864,70729023428980979902275750),(1865,1053944579802652841),(1866,58639839069350577686372486),(1867,1139516821147680944),(1868,15168037033),(1869,1026941125657837718),(1870,8892199938323725557814),(1871,7121262966551994310710),(1872,1157553209621135510),(1873,1058460825156141226),(1874,7600878300365559554063),(1875,8458230325794783856397525666996250),(1876,1135039612953428137),(1877,73146875099735434166681735),(1880,9298086833846011830353),(1881,7600761199081552486428),(1882,4929100957977402469016370397888576),(1883,981899631557959818),(1884,8671001163217602461900),(1885,1058471821681836238),(1886,129207985979598),(1887,140753663467696),(1888,851281496925184150),(1889,851280946699559085),(1890,101167351849095),(1891,1013415479945461788),(1892,1094475325906346131),(1893,7158129430351393734795),(1894,8707921672960638042284),(1895,601711705544134079250368413864),(1896,133056612335814),(1897,9445777902020192542870),(1898,101167352135855),(1899,9298240006267967209642),(1900,4624869764775942602002249773301894),(1901,13087727775),(1902,13355924648408021327914),(1903,8043492070650799120522),(1904,62266173752288553118916752),(1905,6715326496793754263686),(1906,1058442681200779430),(1907,1049431082355728518),(1908,68915893012529460567990440),(1909,70729281732942006387622062),(1910,101167352135833),(1912,1139541010403442861),(1913,124806650757288),(1914,8412557571359201657000),(1915,564559297457987292910505246854),(1916,9445602263284059594925),(1917,1135041812513841332),(1918,9445602263833815408809),(1919,106115489980585),(1920,65893947393870761792094364),(1921,986403781008244890),(1922,134156727894235),(1923,1094496769940324487),(1924,1012654900665982928595003260938),(1925,4746648406249975715556685142917288),(1926,1085463728873414798),(1927,68915671624569631903293594),(1928,8670811983992216232071),(1929,68915893003520062491336849),(1930,1094478076094898346),(1931,6936818042713054355603),(1932,68915671629080378624761991),(1933,5829869268257387700254),(1934,15570616455),(1935,547230857286301562250231775387),(1937,140751515754680),(1938,9298262511619103187123),(1939,842270998598623371),(1940,851276548451647627),(1941,9298240006267967250602),(1942,101167352135827),(1943,8412557571909225906326),(1944,633901471370019495290552639668),(1945,101167352037511),(1946,2097359),(1947,133601266843678),(1948,86869069873182),(1949,1585373183048687708),(1950,9445868005901865517236),(1951,9445868005898644258985),(1952,9445868005899248238761),(1953,101167352111263),(1954,124806986391724),(1955,1139513522210095258),(1956,133605361016971),(1957,1053941280395296874),(1958,1026919682631098536),(1959,14966014030),(1960,927840490828922958),(1961,1153060609137115320),(1962,8265123242997524987979),(1963,981870484633411611),(1964,828762948898177171),(1965,819754099772031091),(1966,10552519480646496935950),(1967,123157517066336),(1968,1085491767225467048),(1969,1139544861982597307),(1970,8929151935873978343439),(1971,133055940837472),(1972,1008905284121591904),(1973,711654509138894875),(1975,6862891406993494630427),(1976,827014676003959742973000204302),(1977,27505239328232134907518990),(1978,564555065922452710034360025104),(1979,32342123247851515010080785),(1980,10551947470166701629457),(1981,9482720952853525373111),(1982,1441187618913443865),(1983,9482761490200591212714),(1984,1099011912090706067),(1985,106115154460838),(1987,14497095849),(1988,1103505068974841952),(1989,8265069139324829949967),(1990,2914801762269296582678),(1991,1288072927291629590),(1992,2398328957001978265617),(1993,8412733227689467019458),(1994,86748655633937575168409660),(1995,17181745368),(1996,1080969473349263407),(1997,792357796103220073476047437872),(1998,56826413437437686773571754),(1999,927843239607869518),(2000,1099011913835569335),(2001,999917878626377875),(2002,130304410247341),(2003,122408351372412926619615298),(2004,123315045737123898500644930),(2005,6863017558368784269427),(2006,34456821072447733923659782),(2007,12766061180315008196639),(2008,846779546229514387),(2009,157240296464410),(2010,1058470169058599051),(2011,1585335794821455952),(2012,21763284487978060213207046),(2013,1044959370579157166),(2014,140753864892600),(2015,77380550699845585422647467),(2016,1085496716705767594),(2017,282280555386455861530536280082),(2019,96768768655375),(2020,70729023428980979902259366),(2021,82209907325445914880999431),(2023,1153055109766717621),(2024,3579082725450198745136),(2027,1292568831210217497),(2028,2398346975798534291481),(2029,12765583798204147130397),(2030,139104396075184),(2032,11584825526706189361181),(2033,1013430877135978650),(2034,96725650417215588662698010),(2035,106394917944550371044892764),(2038,122406174417886809864421391),(2039,1139543212648169648),(2040,1292559484488859662),(2041,8458542304514273450104985848602655),(2042,794830952076878642830650073119),(2043,104576031414278396255363103),(2044,129206173704365),(2045,633898146307416649553126203537),(2046,873799495061995695),(2047,132506923172013),(2048,1085496715094909101),(2049,626470506071753907500370731162),(2051,103916131229862),(2052,10551947481162623344671),(2053,1032515441575152628214060523546),(2054,73146875104243433854066857),(2055,10552366373101231136782),(2056,15569838119),(2057,68915671624575129729958038),(2058,2398346971400487747601),(2059,76169411027718040785748122),(2061,2329486767356351424437063343924869841002446768916767563810),(2062,58639691477385238230941830),(2063,130304678666394),(2064,2398288419657529606161),(2066,96768164479022),(2067,1153054009718079657),(2068,133606435037354),(2069,7600761188634916823101),(2070,5111763976136156339822389051621545),(2071,5192920853160820681067559143153809),(2072,1026937276696379469),(2075,76170554586208780323364894),(2076,15637856310),(2077,16174784685),(2078,932341341542989959),(2079,1085482420906836113),(2080,12953395289),(2081,1103515514939269286),(2082,8966203109940934369446),(2083,1080977169931051089),(2084,8228117154419229171866),(2085,1049439880529387670),(2088,13288939686),(2089,1002758937318736161087940681743),(2090,995398884292706461),(2091,121508585685149),(2092,9298262516566905512115),(2093,140753864425641),(2094,1153054009718022289),(2095,842269349196734606),(2096,824254950418817166),(2097,824254950418858126),(2099,1153060607324758169),(2100,1139533315768230041),(2104,76472970648195005167239307),(2107,130868618297737561342353422),(2108,8892357563211104788625),(2109,15369650290),(2110,4624869765985163605556354891448466),(2111,2914878330610391531537)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576232,get4 s2576232 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576232 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3cc26b86d31f85 0xf3c317862d0a9e 0xfac2ed8fdb0366 0x271c7a785e511aa) (w 0x2a12165c61b0c42 0x276c1cb83758cce 0x1d0446b83eb085e 0x3a47ae8a0f0fda)) (q (w 0x303407b43998c36 0x26c47286ef064e 0x2344465870311c6 0xdcc4b4832c8137) (w 0xbac176834d0da6 0x10bc1e781b101e6 0xfac2ed8fdb0862 0x2b8455187950136))) (q (q (w 0xfdc50787ed0f3a 0x169c165839902f2 0x2a8c3ca86230e82 0x283c417879d15c2) (w 0x186c0a880e91eba 0x18840228151010e 0x21e02381f10c36 0xe5c1b98eed12cd)) (q (w 0x1fb41e78323085e 0xfac3ce8a0f1546 0x274c46c8b012012 0x7c4043897f138a) (w 0x18840228151008e 0x303448140478c36 0x1c0c48286ef010f 0x26c1fb88ec8137)))) (q (q (q (w 0x360c48387410b4e 0x23e431088f70a12 0x23bc0a882ef0c36 0x11c47d887b0c46) (w 0x6d204dc623008a 0x23e446185db0472 0x3ce0b18a8481d3 0x7c4311861b01d1)) (q (w 0x188c02388fb0136 0x122c2ea881e808f 0x26344cb8bb50c5e 0x13d42518509186a) (w 0x26540a188870a12 0x18844c8862311e2 0x207a04dc61b1326 0x18bc31685070a9e))) (q (q (w 0x128c2ed898d132e 0x233c2ed8fdb1836 0x203c417809b03e2 0x1e743d08a0f15c2) (w 0x38ac4c98a5702f2 0x26544ba88f11322 0x188c310861b008e 0x1160a1804502a2)) (q (w 0xab2023c5d31215 0x26e393872b09aa 0x3a6228844b0cbd 0xf820dac33710dd) (w 0x240d142398512 0x318c21742ad800e 0x4477a8f468597 0xe664338674869b))))) (q (q (q (q (w 0x272478782891ea1 0x67449043f79a62 0x103411c449f833e 0x8dc33782708473) (w 0x13565c38fa88947 0x135e00580151ee9 0x155e205840f0d25 0x1b0a2f2c36310cd)) (q (w 0x6a233acc9b1b9e 0x3d823cbc0070012 0xc3c63f47f99de6 0x19cc391481d8e82) (w 0x1d043038c8c9093 0x994712484d883a 0x224e3a087231456 0x4072488c86720f9))) (q (q (w 0x6341fb493d8426 0x1fb47f243f79242 0x251e3ce8a0f1546 0x260634e841d1ced) (w 0x2012529c4a70501 0x30cc10843b5876a 0x31a254dc3dd1586 0x355416a4ab58e82)) (q (w 0x1a641624bad879a 0x1a1a5d9c07f0516 0xa2c5f9c69d098e 0x305e30d8621109a) (w 0x5f2616c2610cc1 0x3c6078875f0f1e 0x5f6476861f12c9 0x3ce311874101e5)))) (q (q (q (w 0x16ea3afc7031821 0x21223c7c5bd1526 0x20e2424c741078e 0x2a4e008800b002a) (w 0x30d63a08b0f205d 0x4400580151069 0x27bc4db8a2c98bf 0x17644ec4a2d9266)) (q (w 0xacc7664c6993fe 0x41c5384c7f8d0a 0x1e8a538c6df0dc2 0xc3c44347a38e82) (w 0x1d0428185090d86 0x324e379871c991b 0x304a658c61b1325 0x176c4674c1384f6))) (q (q (w 0x34b635087069a57 0x35564ce86a31919 0x3d326b0c5db0a49 0x384e1348d7d8562) (w 0x4400a87031059 0x74a741cd4d0016 0x2ea44b74ead82d6 0xf1481c8a849d5f)) (q (w 0x3bbe02287410e06 0xd6a070c0e11055 0x186c48289dd0146 0x27f40f988e30c46) (w 0x5440228eef139e 0x3c860518dbe9ddf 0x225a777ceef1ecd 0x3d1e4c289011ef2)))))) (q (q (q (q (q (w 0x240446f80a31d59 0x3d727b3c9851396 0x25f44e188f90146 0x105c2098ef29edb) (w 0x176c3ea8dbe9eeb 0x1143a08ab29ef3 0x219c4374ab39dde 0x6d47c2c313061a)) (q (w 0x74c48141b5861a 0xdb43704fc38f4a 0x199c5944fc586be 0x3ef27e6c741086e) (w 0xc4c3fc4fd38e82 0x3f3421f8fd30de6 0x10fa3fcc3c50e82 0x1fe47e6c30d2076))) (q (q (w 0x2acc7778741078a 0x36fc7b647f9808a 0x261c13d89fa9fa7 0x262c52b89069fab) (w 0x3de47ae88cc9fbf 0x20dc3d28f6d01e6 0xf1430d8b130c5e 0x7e40f38941208e)) (q (w 0x54402287f903e6 0x14ac49a40f39566 0x1fe6235846f0ca2 0x10fc11984010369) (w 0x6d63a084010776 0x253449ac61b0731 0x1d0475f83c51d52 0x3e127f2c1e703e6)))) (q (q (q (w 0x6d47f284370ff2 0x3bbc022874103f2 0x3e1a0dac0f31566 0x1d0458783990b4e) (w 0x10fc200861b078a 0x1d044a68741078a 0x9a45424eef878a 0x3f961e287410636)) (q (w 0x18bc41b8a4702c5 0x5a430d8a851626 0xf147778fe52092 0x7e40f390471282) (w 0x2acc07981b503e6 0x3ce0a880450e82 0x186c4e980e11879 0x23ec4a08ab313d6))) (q (q (w 0x7cc0fc81e711b2 0x11407989c513ca 0x11c443340e182a2 0x3de430d89d881e7) (w 0x240444b88df0a12 0x5448841b59396 0x32bc7764911846a 0x5641384a478262)) (q (w 0x244412383b50cd6 0x3afc21f84170826 0x38402283b10e82 0x157c60a82269567) (w 0x182c03784650aca 0x1ce42748089098a 0xe4c19983630e76 0x186c0988eed034a))))) (q (q (q (q (w 0x186c77680f30e82 0x10dc18683130532 0x32c1d881f31566 0x11407081f903ce) (w 0x20dc13d8b528113 0x2442079c6311756 0x4c42388393048e 0x3841d881f30c36)) (q (w 0x6960228413082e 0xa66115822f0635 0x2a44559cc270e79 0xb4c18d87c5057a) (w 0x4c41c9823704be 0x22482381e71282 0x10fc174815103f2 0x3841d88741034a))) (q (q (w 0x25040da4089808a 0x11b42c78a46834b 0x140c295804d01e6 0xb043618c9b025a) (w 0xc8c1af84250452 0x2240d2861b1dda 0x79c21f83e503e6 0x3841d881f90e82)) (q (w 0x1fe2026c151008a 0xd8c7de40f38e82 0x3cc488874102ba 0x7e4026830d0626) (w 0x22402280e10762 0x25ec05188ee809b 0x5760fc80448113 0x1e74551827b1759)))) (q (q (q (w 0x34ca0dac7a10ed6 0xc8c11b898704f6 0x2504098838f0726 0x291e09880e08ff3) (w 0x1f143b68e1d03a5 0x291c1c9823705a6 0xf9421f82e91206 0x79c4a081a50ff2)) (q (w 0x1d04026815d03e6 0x11407083b102a2 0x3e14198886e809b 0x101c74b8abb061a) (w 0x4c41c9415d8e82 0x100448881a584ca 0x1d044a6843f1652 0x1fe61d881f901e6))) (q (q (w 0xc4c77a8eeb1221 0x57407987f9061a 0x11407083b103f2 0x186c07b404d809a) (w 0x186c58940f3939a 0x79c0f980f281ef 0x1360228151009a 0x1dac1f28d6914b5)) (q (w 0x3ce3a087a1036a 0x79c46c8c7711f5 0x25407981b583e6 0x3ce1d881f91122) (w 0x2ca420081a51ed1 0xec43a0894d087e 0xc4c7858f68834b 0x25fc0ae81a5061a))))))) (q (q (q (q (q (q (w 0x1141d8815101e6 0x27144f389e513c6 0x31fa026c0e1009a 0x3b3c4e740e18ca6) (w 0x23dc46a80530652 0x247c4e3896313a2 0x3f12079c97b1346 0x19d458b415d8c8a)) (q (w 0x1e8a0d2c7410d32 0x10dc0d2842506da 0x23b2194c1f903e6 0xfbc7ca44378ebe) (w 0x20bc3178eb31d62 0x3de233acf5d141e 0x2214466897d0a12 0x186c58984370cea))) (q (q (w 0xca421f831301e6 0x2ea40a889410e82 0x1340f981f903ce 0x3f4c46640f3808a) (w 0x18ba33acf5d0653 0x19d4507882f149a 0x7cc026861b086e 0x411c0a881e71282)) (q (w 0x3ce079804503f2 0x10fc0d2815d0849 0x8ec4f482d305d2 0xfbc1e883cf16a2) (w 0x27843a08ba913d6 0x25fc4b389ab124e 0x2a8c3b589e711b2 0x6d40b5879d0f42)))) (q (q (q (w 0x25fc46c889111f6 0x79c4a080f3138a 0x54402681f303f2 0x194c62f40f3808a) (w 0x3ca0aecef31d9a 0x2d0a079c045078a 0x21220dac73909ba 0x10fc20089350b4e)) (q (w 0x79c3a08ebf129a 0x3c046c2423b83e6 0x100c14586759a46 0x186c3a08ebf0732) (w 0x7cc11d83c10776 0x1d041ba423b83ce 0x372c41b862c86eb 0x3bcc75d83988ebf))) (q (q (w 0x36b475d8f4c8ff3 0x331c30d88499de6 0x24d630d87f8924f 0xdd41dd8435124e) (w 0x8ec189830d03ce 0x8ee0798045009a 0xdd620084031269 0xa2c7fc85c51e01)) (q (w 0x10fc0fc831b199a 0x1d040f981e706ea 0x8ec0798045009a 0x249e20283748477) (w 0x24d24f0c1f30089 0x19d249ac3bb03ce 0x361233ac28b0776 0xa2c69186750b8a))))) (q (q (q (q (w 0x249c4f08935199a 0x13411d83bb03ce 0x2a12079c0f3008a 0x8ee1e087410cde) (w 0x9c2079c04501e6 0x69448843c1846e 0x219a0d2c7411d7e 0x69415c8ef301c2)) (q (w 0xec40fc8eed06be 0x386022804d01e6 0x2a8c27a83cf12f5 0x74c7e1879d1026) (w 0x398470d41a59282 0x240c31781a5105e 0x7e44a081f3208e 0x105c2508b1313ce))) (q (q (w 0xc8c1af815d162e 0x3840f9861b1dda 0x79c0a883b107ca 0x386022804d01e6) (w 0x1a5423885e50e71 0x2184477415d8e82 0x3f7c3178eb31fa6 0x2a8c3b68a911eda)) (q (w 0xb4c4a087c10f8a 0x217c7ae41a59282 0x2c044f588d907de 0x2c4c0d2897f11f6) (w 0xc340ae41a59282 0x3fe40da873c82bb 0x6940ae831b057a 0x3bb41c98323046e)))) (q (q (q (w 0x1340f381510262 0x10fc17481f903e6 0x3cc1d8874101c2 0x3fe2070c61b008a) (w 0xcc43fc828b1e02 0x3e3440d415d9dda 0x46411b849f0fb6 0xe3461983df1586)) (q (w 0x342c0ae41a5871e 0x7cc0f38375087e 0xec4026874101c2 0xed2022c04501e6) (w 0x11607980450262 0x112026c2470719 0x104c48840458c42 0x2b0c0d140e1882e))) (q (q (w 0x4645db40f387be 0x14c1f783a682bb 0x26dc4708987036b 0xdd6501893313de) (w 0x275449189a70369 0x6d64be88d713be 0x22cc45590091141 0x14d45ff43a79162)) (q (w 0x106c72143b18e82 0x1d04603873b0582 0x2c49243b58dde 0x389224fc0150022) (w 0x1d04123866f1ea6 0x38420384130a6b 0x2b0c76f838e81c3 0x10fc0fe8f1307be)))))) (q (q (q (q (q (w 0xc5c0fe45c58e82 0x27c462f45e5887e 0xe3c50c81a48ceb 0x1d0421f82e91e26) (w 0x1fe6526862c834b 0x1cec39c85991c05 0xc4448886fb1872 0x1d0421f81fd0616)) (q (w 0x3841d9861b08e2 0x11430d84710766 0x127a070c627058e 0xc3459e449f93ae) (w 0x1d0442681f70d46 0x21860dc873c90bf 0x2aec48882bd2092 0x249e3a08419087e))) (q (q (w 0x1f1c3d2900f05a5 0xaf48238ab2926b 0x10643a0862710be 0xb1c5d4831a90bf) (w 0x10fc0fb883710be 0x18c24f0c7410832 0xc4c134904717de 0x250449a883713c2)) (q (w 0xecc21f81f705d2 0x278607084190e82 0x20bc3e3880b11d5 0x249c15e885f106e) (w 0xba40fb88ff1222 0x217e3a08419087e 0xe4c493c5830cc5 0x217c4f1c25f04d2)))) (q (q (q (w 0x217e3a08419087e 0x7dc42f8ba90531 0x10643a083b3087e 0x3864f082c701c2) (w 0x5263d287810291 0x129c4ba8ccb1335 0x5a430d899314ae 0x1e9440581d309ea)) (q (w 0x31ea14cc837105e 0x1a8c42fc647192a 0x174c1da873d1a6a 0x355420e82990c5e) (w 0x26643a08e43109a 0x140c5ad43b5931e 0x295c4ba49e18e82 0xedc1d683b4948f))) (q (q (w 0x3844788e2b1322 0x1bbc42f43b58c42 0x1cf439d8d350d46 0x107414c862f0ba6) (w 0x26443a0884d1aaa 0x23c4715898f1332 0x264a14cc62101c2 0x5a430d8d31148e)) (q (w 0x174c6ac485f83a6 0x355a523c7410c5a 0x283c4178a470b1e 0x38ac3a0841b10be) (w 0xed431080e111e2 0x25d45458a4a948f 0x264c11b8a5705aa 0x4640b4861b0726))))) (q (q (q (q (w 0x1f1c3d281d503a6 0xc5433589e09497 0x18c4284899d110e 0x163c68849e19322) (w 0x390c525883713c2 0x1d041da8299148e 0x3844788e2b0e4a 0xeb46ab42998c42)) (q (w 0x38414c81fe876b 0x189c16380450c42 0xa6644a84d681c3 0x2912070c62301c1) (w 0x3d4226bcd85056e 0x22419448958c42 0x186c7b6432991de 0x3de31380f693c3))) (q (q (w 0x1e944f0c62113c1 0x33dc61c4a47906e 0x1c9c18d86970dce 0x296c34682bd1e8e) (w 0x24d447a88ef11d6 0xb1c4a08fdf0bb2 0x1f1c3a082e9161e 0x20bc40588370f4a)) (q (w 0x23ae31088311562 0x18c431685d91d61 0x2a2e333873e9497 0x411c31785d91405) (w 0x2ace525858f1516 0x23e2475c8eb0c42 0x20dc4a089350c36 0x223a594c2e90c42)))) (q (q (q (w 0x2cf67a785090c36 0x2a2c5a1c61b13b5 0x2cf659e86310b1e 0x10fc0fb88eb1652) (w 0x2382475c3b30e82 0x2382594ca030bce 0x38744c386751d4e 0x3dc4f0879d1406)) (q (w 0x6d658981b481ef 0x27441f78f951429 0x29f47c6808911aa 0x4643108e5b1206) (w 0xd8c1c6838f046e 0x163c57f8c391222 0x1524f0ce5b0c5a 0x402446a89d1123e))) (q (q (w 0x390202ac8370f4a 0x15448388c31d4e 0xca47b585bb088e 0x20c42d88e5b074e) (w 0x20bc54e88370f4a 0xc2c07b89e10c42 0x23ac2f281fd01a2 0x1d041d9843f05d2)) (q (w 0x15631382c7008a 0x59a07bc58f0e7d 0x18c431690470c3a 0x250449a890282cf) (w 0x3dc0b388370c42 0xba4188831304d2 0x1d0402a83af087e 0x2c4c4f881a480ab)))))))) (q (q (q (q (q (q (q (w 0xc5c0fb86270c5a 0x171207bc741087e 0x163c57f81a5834a 0x11459e81f701ee) (w 0x3de02a8627058e 0x7dc18b89f10b89 0x11407b85b11566 0x10fc02a8627058e)) (q (w 0x3de1d986210e82 0x6960fb80450349 0x23fc4e480a31269 0x10fc17482c7034a) (w 0x373458641a58e82 0xba449a8a5c874f 0x8dc79982128b8b 0xb4c19d818d11ea))) (q (q (w 0xc6c55f9049126a 0x25040fe83a70b8a 0x1f1c1638045034a 0x18843a0843f05d2) (w 0x3dc41b83b30c4e 0x278c21f405580aa 0x1563a08055075e 0xdb41c785791871)) (q (w 0x189c0da40f786be 0x40dc7f341a58c36 0x1d040d289071206 0xb0415c8415148e) (w 0xdd448141a580aa 0x1d0431785030d86 0x2c5c7b341b59cb6 0xf442de827b0942)))) (q (q (q (w 0x1dbc54e83291ed6 0x6d441b882f0f4a 0xb040d285b11cb6 0x3dc48884150572) (w 0x1541f28741161e 0x2c3c48840f78c42 0x1d0407b84010806 0x409a07bc3b300aa)) (q (w 0x18c40b385030626 0x17044ec41678e82 0xf3467b827304f6 0x1b6430d897d1352) (w 0xc8c39f871d1e62 0x4641c9838f04ca 0x8ac1f2874103aa 0x250420283af045a))) (q (q (w 0x40b448141a583ee 0x1e943b781a511ea 0x8b41148167106e 0x3dc0fb8055075e) (w 0x1cfc3398b4282cf 0x59e07b81670b1e 0x30e438e85792095 0x3f7a0d2c3af0e82)) (q (w 0x20c43d28ab104ea 0x410452541b5906e 0x59c0d286e7036a 0x3dc1f281f71282) (w 0x59e3108055080a 0x276a0dac1191e5d 0x8b430d89a9205a 0xca607b8229075e))))) (q (q (q (q (w 0xca40b38e5b1e75 0x3c844e8437581ee 0x2ac439583a791ca 0xdd441b88310f4a) (w 0xca472d81a50dce 0x59c21287e507ca 0x189c07b82290456 0x223a02ac62100aa)) (q (w 0x15207bc9c3012a 0x401c71240558c46 0x696322898482cf 0x18b4194c5d91961) (w 0x38ac42f8a0f105e 0x38402a88f11342 0x37244ce43758c42 0x163c38f8363071e))) (q (q (w 0x38402a874106ea 0xeb431382c7008a 0xe3c3ce8fb286eb 0xc8c1d6816b1d4e) (w 0xdd446785e700a6 0x265c4c689151342 0x38402a88f112ea 0x267455a88868b8b)) (q (w 0x18bc4cd85030a12 0x283c570882f1066 0x5e42ec90090f3a 0x186c31089931322) (w 0x179647889a112ea 0x390c1ba84210b89 0xdd607080550bca 0x128425384d71335)))) (q (q (q (w 0xdd631183748843 0x264c46781911a61 0x233a2e2c5d90bce 0x34ba2f2c85f1b7e) (w 0x283c417862d0b1e 0x264c3108e2b0bca 0x1d0474685c50c36 0x154478898f1342)) (q (w 0xca44d045c581c2 0xb5412b823e8653 0xf843da827305a2 0x5a40bb875d081a) (w 0x74c075811d119e 0x1f1c3d281d51b7e 0x24541b8862d106e 0x22b41948993131a))) (q (q (w 0x1541638627008a 0x209441945e581c2 0x5a43f2c1d30e7f 0x323455a901f1336) (w 0x140c284899d110e 0x141427a485f8c5e 0x5dc3b28b9b1002 0x7540e980eb023a)) (q (w 0x20dc41787a51016 0x17942c8859310be 0x264c31089911c56 0x171472183290c36) (w 0xb1c02288ad11e2 0x265c4c689150c4e 0x188c1ba80e100aa 0x267461a88868653)))))) (q (q (q (q (q (w 0x283c417862f0a12 0x26442ec9009076e 0x23c430d86211326 0xca4114898f1342) (w 0x188c070805512ea 0x1e940da81d486eb 0x17644cc862d106e 0x26720dac9a11326)) (q (w 0x6d42c78d070ce6 0x186c3108e2b076e 0x38402a874111e2 0x188c1ba83290452) (w 0x219c3a88b0e80ab 0x6d64338ad681c3 0xca6214805517bd 0x105421f82bb038d))) (q (q (w 0xdd632e858c8577 0x17164c5817913bd 0x22122f2c08b1449 0x244447885f82f2) (w 0x852475c1d503a2 0x25e247fc137027e 0x142444d49158a06 0x38c2764935939e)) (q (w 0x262c13d89fe93c3 0x28962608c5293c7 0x3982523c3311dd5 0x323a525c82f0a12) (w 0x2ace2408c370ac2 0x1a2a55ac4810b15 0x2c77b4aff852a 0x270a59ec011046a)))) (q (q (q (w 0x744051808902f2 0x113451e4b4383aa 0x25f251ec48116c6 0x137c4984b519cbe) (w 0x2d4e24089790d86 0xc6a5adcf6b079d 0x5b44be4b9b857a 0x74c7ae8bab919a)) (q (w 0x2edc50a88d6975b 0x3056108868a97df 0x2a4a536ca6d05a1 0x94409c48dd91ba) (w 0x2e46774139927a 0x6645818dd09527 0x3d9444d4c278a86 0x9be1378ee698a7))) (q (q (w 0x3d4a62fc61b1e0d 0x76478d4c778e8a 0x125e328849683b3 0x28aa13ec74504f9) (w 0x1d347de4a2b8e8a 0x8e60c6823898ff 0x16ba59dc61d1675 0x72415745af8e9e)) (q (w 0xec633783b0855f 0x2862646c3ad1da5 0x8ac7a04a1981fe 0x32be3a88df49937) (w 0x305a658c0091c29 0xc3c5d94c178472 0x28f63108a3c9767 0x22e2666c3651d81))))) (q (q (q (q (w 0x192c42548b98682 0x34be11890029097 0x14d2449c3b71125 0x8a461a4535876e) (w 0x2ace3108ab2986b 0x3fea64ccb571931 0xecc7984d338462 0x35a678f83e09aab)) (q (w 0x25526e5cba92059 0x3f40ec49559d7e 0x326e3a88c9a83b3 0x2eca658c0171961) (w 0x8ac4494bb3881a 0x14d611585349127 0x34ca531cebf14c5 0x1d446aa4d33861e))) (q (q (w 0x372e1168dca9aab 0x13d24aac74d12a9 0x11a42974dcd8a12 0x321401a8dd88a5f) (w 0x223c2ed88789bb3 0x380e15b8f4c9beb 0x1b7a2d4c5a91515 0x2446df4e15889e)) (q (w 0x38961608ed69c37 0x38ea72dc33b0425 0x3ff272fc2911992 0x544730c24d15f6) (w 0x3a9e2ec862c9d1b 0x35ba638c47518e1 0x1f7454e83cf1892 0x3ace115900c9adf)))) (q (q (q (w 0x3f8275dc2f9087d 0x32942394ec187de 0x3b365f188fe994b 0x221263ec58f18f9) (w 0x386e4be88cd1c36 0xcb43da8003047d 0x19ea001c20b0ee6 0x95c00186490c96)) (q (w 0xf4416a82a70696 0x1dac13d8a5b1826 0x1e743d08aa31082 0x3a4416f400382f2) (w 0x95e1d78e368417 0x4022196ce1b11dd 0x3cb2001c0a30006 0xb5c1ee434b8676))) (q (q (w 0xa0c7a64649871a 0x192677a86488ee7 0x39ea70dc33f1e59 0x39ee7a482e318e6) (w 0x392748c2111dad 0xf941ed4ecf8382 0x3b4e25e8daa87b7 0x21b62ec886d04e9)) (q (w 0x3b5e1ca810719c5 0xd32773c1e5208d 0x37aa775c3e1081e 0xa241a64ded9bda) (w 0x17fc239434d9dd6 0x9cc70845ff88f2 0x842708c3e307be 0x3bae1f083df0676))))))) (q (q (q (q (q (q (w 0x20e60c981851071 0x39aa776c4bd1645 0x79445e4eef832a 0x3c0619d83e29def) (w 0x172a695cd2b1325 0xd840e34f078bf2 0x3c6e05b87ce9e17 0x71a78fc13315a5)) (q (w 0x3dfc7da4f218ada 0x90416f4f318526 0x35e47754f338606 0x41e0838bfa9af3) (w 0x13ea5fdc3631b4d 0x24b460a4da78a26 0x3bbe0cc8eee982b 0x3cee08181050dc9))) (q (q (w 0x3d06480883311ed 0x1f3a7a3c8e90c11 0x37427a9ce7100ca 0x28d41e74f65826e) (w 0x1f8e3f987e3085e 0x28d612580c11665 0xb9417382670ee5 0xa2c34f86868ee7)) (q (w 0x37dc2a58b6e8d3f 0x246ec4df78012 0x198c38c83909bb3 0x37b21c8cdfb0dba) (w 0xa3c1f14ded8186 0x3db603384fe9ecf 0x2aae7178aab0021 0x3e5a659c33b1965)))) (q (q (q (w 0x171a7bfc74f0b3e 0x113427d4f858972 0x112c2c24f958896 0x71c0fd4fb3889e) (w 0x194432986bc83f7 0x371c10a8dfa9f6b 0x2e92617c481185e 0x47c45d4f859f0a)) (q (w 0x25e42608c2e9f7b 0x167c7d94fc39472 0x146609a85189f8b 0x3a4610a82251d21) (w 0x37fe5038fb31bfd 0x1c7c5c6831f0dc1 0x198412f8ea8863f 0x1c8a754cf610cce))) (q (q (w 0x2ffc33386fd0792 0x65c41a4fd3981a 0x5c6ef4fdf8326 0x44a7f0c451089e) (w 0x2bd40a840fb81f6 0x274441989de9fcb 0x13742624fe793fe 0x206412d87a69fd3)) (q (w 0x345c1aa82a10c9a 0x10bc39585510a72 0x24845cc89248543 0x46409f881b109e) (w 0x213e0bc85ba8f4f 0x23ea412ca15104a 0x279445a8f551ab6 0x3ddc4464d5b92ce))))) (q (q (q (q (w 0x3dde47b89cb1386 0x2a827f5c11f1731 0x3fee253817307de 0x2672801c1e10c19) (w 0x1a44375494f929e 0x96c49989ef0aa2 0xd5468982750e5a 0x16dc4a7899d07da)) (q (w 0x2a7441b87f5094e 0x18b44188ab1105e 0xf4407682a0929f 0x5e450a884f07da) (w 0x253c480892f1336 0x1e943b78a9d1562 0x20dc41788310fea 0x240a076c9db0c5a))) (q (q (w 0x29ba150c9db1fee 0x1d4c55e4ff78126 0x2c745528f5ca00b 0x3ae258ecf570146) (w 0x11a43044eb98c9e 0x188c3a1446988ce 0x41fa807c74d201b 0x18ba80cc88f04f6)) (q (w 0x142404a8a4b9496 0x408e3798c0ca03b 0x18227dacfb50d5d 0x3ed67da84e317da) (w 0x1a341ac502da00a 0x13a47a3502f8d86 0x344a7a3cc290c8a 0x2cda53ac3cf14ea)))) (q (q (q (w 0x127a819c5090faa 0x40b281ac315061e 0x40b63a690051e8e 0xc5c1838f7702a1) (w 0x19cc6834f7785d2 0x2dde30a8b769a0f 0xd0a652cb031949 0x214438d50378a8e)) (q (w 0x1d3c2fe86011f2e 0x15542838856a083 0x14cc253894f0b72 0x1b9c4f389b70dc6) (w 0x1cac191834f0d1e 0x1dbc43583cf0e5a 0x1b24419882b153a 0x141c40b434f93f6))) (q (q (w 0x2a442db862f2097 0x41363f687f3153a 0x345c1aa825b0dd5 0x253c2aa904d1a26) (w 0x1cac3478691094e 0x1414825468f8e5a 0x2a442db862f0a9e 0x1a3c4358871153a)) (q (w 0x24cc4f784a7129e 0x5ec4fd86c913ce 0xd3e4e6899d069e 0x3d1c1a783ed1339) (w 0xd3e81685d310b6 0xd3a347c0ff10c9 0x188c66a46eb83de 0xd3c375900290cb)))))) (q (q (q (q (q (w 0x33563ab834e8dd7 0x1e74801caa31fe5 0x1c6c32b86dea097 0x40cc4198896a09b) (w 0x20bc54e890302f2 0x7dc4f390470c5e 0x18347a389cd209f 0xd3c81685d319aa)) (q (w 0xef481b434f8dd6 0x30e438f86df0dc2 0x28c0a846eb8ea2 0x40de826858499ab) (w 0x280c816834f13b5 0x40b631b834fa05a 0x306a076c0ed13cd 0x1c045e54bc19782))) (q (q (w 0x279c4a789fa9797 0x3d1c35789cd13b6 0x11bc2c786c90ba6 0xd3c2b2860909c6) (w 0x2f2c47b494fa05a 0xa5e14b86869797 0x27144e18bcb1321 0x33747bb89cc9797)) (q (w 0x7441f2811f12c6 0x20c43d2876f1fe6 0x23dc0bc862d106e 0x3dde2c785d31162) (w 0x253a7f9c46f0d5d 0x1c3436f494f97be 0x41ae58186aea0cb 0x3b636480ed1795)))) (q (q (q (w 0x2f2e4e28f771385 0x276a150c2a113f5 0x3b45e5860d209e 0x15c45818a0920d6) (w 0x188c2d385d30b1e 0x3b61a7894f0c66 0x2f2e4e9900911f5 0x253c3198f4701d9)) (q (w 0x27e435740ed869e 0x27e45048f471406 0x3b61a7902d01da 0xd3e0b983eb1541) (w 0x19a2319c30905c9 0xc3c43d46af8612 0x2c0c2be865e929f 0x182a4fcc64f0ca2))) (q (q (w 0x30a432284e90dea 0x30a62338cf29543 0x54266dc13f19b5 0x19b42fd4cf38526) (w 0x1d14377871b1f2e 0x40b65fe80ec9eef 0x1812827c3b903fd 0x1a3c543506b8cda)) (q (w 0xb7c022506d8afe 0x107c1e482b914e6 0x16242af8e0506ca 0x185453886590cae) (w 0x41be826858894e3 0x2e3438d904f14e1 0x28ac83687450dde 0x41ac31186150796))))) (q (q (q (q (w 0x1d14377871b1f2e 0x210a827d02d01da 0x47c527506b84f6 0x16148368588a0e7) (w 0x19b432b84730abe 0x1bac7ba8e7709d2 0x28ac7cb871b171a 0xf2c827874b0dde)) (q (w 0x16742fd46eb81da 0x18b454887e28b3b 0x2946528899c9eeb 0x542827c1311bd1) (w 0x387c371507595e6 0x20ac3b783cf0646 0x279446c81731066 0x1bbc2cf8745138a))) (q (q (w 0x13a4271870691b3 0x1bac2cf85650c16 0x2d6c62485ba9c3f 0x2a7441b876f1ed6) (w 0x40b4311862d105e 0x38141f288d90b1e 0x167c3a286ef0aca 0x23662e980ed0dd6)) (q (w 0x276a5adc1731add 0x266246cc8d91c3e 0xf9420c85b71046 0x2aec2998397094e) (w 0x27245818b0f13da 0x174c46c860513ae 0x1bac2d180ed0e8a 0x3b42cf8aa09047)))) (q (q (q (w 0x181246cc8230dd6 0x208c46c86071d72 0x3b607686eb0b46 0x182c30a86371f65) (w 0x3f1231bc46308ca 0x118c23286090c2a 0x16242c78bc088cb 0x4c225844f0f4e)) (q (w 0x26b476d88f5002e 0x26944d489b5094e 0x119439886030d06 0x11347f086df0c6e) (w 0xf2c0768451089e 0x2af430640ed8ba6 0x18de81589d08c07 0x180e30686390c05))) (q (q (w 0x23944ff8525120d 0x5b422a463993a2 0x23bc667832c8dd7 0xcb64be898b119a) (w 0x1e9e46a8c8111ed 0x129c46f8c811201 0x23da3d3c5b70f4e 0x357a411c8d51b7e)) (q (w 0x23664fd89031862 0x240c4b784a320e5 0x2dc03744a3917a 0x15947f98608936b) (w 0xcdc14188669393 0x2f062538c2293db 0x3542624cfa31ce9 0x1d347da4c818fa2))))))))) (q (q (q (q (q (q (q (q (w 0x15c04780f09aa3 0x2a7427a85b71066 0x1424317882f1016 0x23cc473887b094e) (w 0x27b41ef408f9202 0x93c6cd40f187c2 0x74c39f889693db 0x298443f473fa066)) (q (w 0x162c2998c669abf 0x4fc5bc4c678b0e 0x6241084d6f84a2 0x366e78a88a700d2) (w 0x159430484e31391 0x1d3468349c99aa2 0x272680289c89a0f 0x32046a8c1890429))) (q (q (w 0x32546c74e1f8fa2 0x41046528f970dae 0x17f4300874f0b3e 0x70c70f45fd8c2a) (w 0xdbc779460197d2 0x6ec14187150cde 0xf7c1ee848714be 0x6ee36b86dd1c3e)) (q (w 0x2ebc3378f1d0429 0x10341f18f4d051e 0x1b740dd81bd0812 0x18040ddc64f0a8e) (w 0x297a1b7c9870e86 0x6144da4601890e 0x22c8238770936b 0x36dc0a0806f0602)))) (q (q (q (w 0x26d40de801113ce 0x387c10a840d07aa 0x1b8c1a089cd0c02 0x33dc384871309d6) (w 0x2424327836f0b4e 0x17f44c387430376 0x9343858cd086df 0x1d0c0dd836f1f42)) (q (w 0xa0c77941bb930e 0x198c018866f05ce 0xdbe243824f0b12 0x160c14781090429) (w 0x1c8c33186d91ca2 0x3bcc121866f171a 0x387c0de81c5081a 0x7163a0890906de))) (q (q (w 0x9cc4e6884313f5 0x3bca1b7c63f07ba 0x2e341b78409081a 0x71429986dd0dae) (w 0x23a0e2c7410ba6 0xb9c04589e70e7e 0xa0c16282fb02d2 0x3c743378ef301e2)) (q (w 0x193c0d58e1f049e 0x1cfe121905086df 0x3bcc206836f1399 0x13a427589090e7e) (w 0x71467b85710aee 0x261c32781bb0c46 0x19920ddc5d30bfa 0xf720e2c487049e))))) (q (q (q (q (w 0xdbe53081890422 0x1a4a3e8c7d11902 0x1f440de840d1d32 0x36d4304846f038a) (w 0x3b44c381bb11d2 0x180c2fe89c91fd2 0x1a4e54787268377 0xf741f0818d14c1)) (q (w 0x297e04a8898936b 0x10cc3f68a2105a2 0x39d40ef8f99133a 0x1b643908397078e) (w 0x3bcc50c829b1586 0x9cc0a885871212 0x29847d882108537 0x366c4da829b0512))) (q (q (w 0x161432b89cd17d2 0x272430181bb130e 0x3b744fd429b81da 0x18b4417883f136b) (w 0x6341f0827313ce 0x2a3e2c7863f042a 0x320654781891b61 0x27ea652c18d1aa1)) (q (w 0x363e27c8d51894e 0x17f42e98c811399 0x1e947c789029903 0x27344f3862d106e) (w 0x163408c813b02a2 0xa6c2c78c81090e 0x180c2fe81bb130e 0xa6e2e980ed1392)))) (q (q (q (w 0x2e3438f822f0791 0xa6c36e90549903 0x3b44e48603130e 0x41bc54789cc8537) (w 0xf7c0a086dd0db2 0x2a3e6cd8ca51b62 0xf2438f86d920ad 0x162401b86630cde)) (q (w 0x261c6b784871212 0x387e3a0804501da 0x1b7436b8c8110dd 0x35bc02287411c3e) (w 0x27ea640c0ed130e 0x9cc4da4e1f9066 0x20fc70f816907c2 0x279c316882f153a))) (q (q (w 0x2a3c640858f139a 0xa6c3a08623008a 0x17f40dd863f130e 0x174c07689c90c06) (w 0xcf47a2804c8537 0x180c0e1829a809b 0x6340c489208537 0x32066b78d9a951f)) (q (w 0x10cc16783970781 0x18bc41b87f50f8e 0x3d3433789e7208e 0x29841398289133a) (w 0xf8418e8f990096 0x6140ee81df07be 0x6341b7404b82a2 0x1b6c616872086df)))))) (q (q (q (q (q (w 0x23a1e0c66f1cea 0x2e4408c8f991f1a 0x8dc12f82630b0e 0xf1c39086610db6) (w 0xa247a6866f0782 0xf7c1f08a6100ca 0x6ac2e9836f1b62 0x12c4f38db508de)) (q (w 0x17f44c389cd1b6a 0xf060a8846f0ba6 0x1c2438dc70cc9 0x70c4c38c810782) (w 0xf1e11c80108783 0x21fa1b7c36f1abd 0xdc2c486db0372 0x121c6b78665063e))) (q (q (w 0x6f41b7431f930e 0xec41e3831f1abe 0x11bc1e08741008a 0x6f62fe89871b6a) (w 0x22f418fc11f1f1d 0x1e941b7c96f1206 0x279c31688370783 0x163c0a889cd1723)) (q (w 0x36d402585a71b36 0x18b454f8e1e8097 0x163c4e6816913ce 0x22c3af89e6953f) (w 0xf847cc81db04e6 0x3dc23afc1df0276 0x1d7c5c8437f86fe 0x35bc0a889cd153e)))) (q (q (q (w 0x11bc2fe85d30096 0x197a025c5a70b1e 0x1d7e2b8857720ca 0x6f43af81c30095) (w 0xa6c4748609130e 0x3b42fe84690376 0x27244ed89c90c06 0x7dc61188848097)) (q (w 0x129c3a1862311de 0x1d444bd898512fe 0x27e40dc80f08377 0x10143a887431dfe) (w 0xb541bf8f8e837b 0x20bc3e387a51016 0x2504047862f106e 0x7dc1f0904704e6))) (q (q (w 0x10140d585d30372 0x7840a889cd13ce 0x6ec20281bd1902 0x12c4ed85fd0ba6) (w 0x12e4e4860301da 0x38ea047c28f0421 0x6ee21782e907ca 0x12e0258b771e8d)) (q (w 0x3dda0dec29311fd 0x3b402589830b3a 0x23bc044835a83c3 0xe7c630429b92f6) (w 0x3814455883707ca 0x163c2b285a70c5a 0xdfe4bf87450ba6 0x1c6c3a1906d14e1))))) (q (q (q (q (w 0x256c1bf8a2b171a 0xdfe377874512ea 0x1814234ccf7187d 0x1d14377837f0c0e) (w 0x3b40f089830096 0x12c5d4898683c3 0x1f920f0c1e101da 0xbcc4cd437f8146)) (q (w 0x35ec3a14565919e 0x1d24550459d8c46 0x180e02281fe8bfb 0xe620ddc1bb0865) (w 0x12a185c3110616 0x3bcc0da431197fa 0x185431181fe836b 0x39dc15e8e3a8e93))) (q (q (w 0x2e341cc840f0506 0x1d242d39069008a 0xc4430a862308e2 0x12c377874503c2) (w 0x11c633986bc8733 0x382a3a4c571150d 0x7bc2fd82ad0282 0xab40a041ef8c2a)) (q (w 0x157c81b906f0c46 0x32dc6dd81ef1c0a 0x2e341de83c51c06 0x13a467b8a2b0e36) (w 0xe642038f631576 0x12c377874503c2 0x104455d846883df 0x181430387450dde)))) (q (q (q (w 0x7bc3a284111576 0x16da0f0c04b03c2 0x3c520f7c4a710ba 0x2a221ccc8a700d2) (w 0x380c6c6446987ca 0x163c1848f0d164a 0x18bc3168503130e 0x2a74045882f20c2)) (q (w 0xa6c292835b02a2 0x308c44289830e8a 0xa6e4bd84a711de 0x33dc38d8671130d) (w 0xa6c46686070c0a 0xc4430a862312fe 0x1d140f085d3130a 0x25f44c1804b0dde))) (q (q (w 0x2c94719429b81da 0x26043028cf71716 0x260c37787450c0e 0x784076829b0bfa) (w 0x13477940ed8096 0x8541cc840b081e 0x3e842a38e191ade 0x12c0f080ed0dde)) (q (w 0x3b637786de8097 0x12c228844f08ca 0x39b409b82108097 0xc8c59641e1872a) (w 0x9346f48395072e 0x3bd4727838e8537 0x39441c94311a026 0xb9a1adc3110482))))))) (q (q (q (q (q (q (w 0xcec1c482130062 0x17f679487b088cb 0x27d42cf8d0117e9 0x21763b981508ebf) (w 0x2544c0c2e302a1 0x19cc6b249838116 0x29c61de8c2a9393 0x19cc1e18d6d1391)) (q (w 0x38524e4cba90456 0x1a842398a9f88a2 0x2a865548c070dde 0xd0a554c6190e85) (w 0x10fc1af80e10806 0x2e2e3788b8c96ef 0x25ec4c282f31199 0x14445ab42f392fa))) (q (q (w 0xf0c1de8e368a23 0x74450a8f6e96af 0x30ae04981d49723 0x2772616c4b112f1) (w 0x33dc6174c3f9a16 0x25e431085150152 0x199c500451596c6 0x12041298c618cc6)) (q (w 0xc46ec4c8186e2 0x191c6e38dfa9abf 0x27d425884bd19ee 0x35962408621137a) (w 0x35946fb803718c1 0x2802630c481000e 0x26f44fa8cf71a72 0x2acc6068a009acb)))) (q (q (q (w 0x359461784bf1aca 0x31866308621137a 0x32047c38ea319ed 0x1944bc89bd13ea) (w 0x3694700864716c6 0x1c63086210902 0x5045dd4c8186e2 0x35b62cc85a70a96)) (q (w 0x14c47c883970b5d 0x11b460681190282 0x35b46478ab30b16 0x320c44d8c81133e) (w 0x369405c80a912ae 0x12043108007001e 0xdc46308b6312f2 0x350c61745af9956))) (q (q (w 0x369c5004ab38c42 0x30dc55985af0a76 0x12046308b631aca 0x16be4de89f50c42) (w 0x2804024c74d0091 0x32062d383c518c3 0x1caa61fc5db187d 0x169c6304d6587f2)) (q (w 0xdf41bc8b2c98c3 0x2be40b58947176e 0x28126b6c98911c6 0x204c58487f51a26) (w 0x11f429d84f708e6 0x186c2c5858708ea 0x26f44fa8a5713ba 0x267c2d385af139e))))) (q (q (q (q (w 0xa0c1f04d8d9902 0x5a46c68989081a 0x16bc4e78093166e 0x134c2a9881e9b1b) (w 0x13d4318862f0916 0x283c407882f09ee 0x320c0498d8d0f42 0x7744f4889b126a)) (q (w 0x26ec4f981f503e2 0x50c2d789cf06e2 0x348c81d8a0083eb 0x32044cf8d6d0506) (w 0x169c1b88d4b1d06 0xa0c4c1448b93ea 0x10bc27b82e915f2 0x20bc3fa880b0866))) (q (q (w 0x142461f862f106e 0x162c44d89e908ea 0x241431181e503d2 0x3a0c0fa88e30916) (w 0xe5c1df815b02be 0x16bc4e789f518c2 0xdc46a58c81133e 0x41dc40941f58b4e)) (q (w 0x11d428482ef09ee 0x162c44d8c5313d2 0x188c09581e503d2 0x267c2d385af139e) (w 0x231c219448b9902 0x1a6440882e915fa 0xda41cb86471d06 0x280460680491ec2)))) (q (q (q (w 0x255c2458c830146 0xdc44fa8d4b03ea 0x267c2d385af139e 0x31c427b41f59902) (w 0x154e3a68a008917 0xda477d41f583ea 0x419a463cc0d0092 0x283427b4af98e8a)) (q (w 0x164c26a8a04941b 0x18bc3188c0d0df2 0x13942818cf708e6 0x19a440886c51efa) (w 0xba417687ed105e 0x2bf444d8a0f0cce 0x28c7c88f8f1402 0x26ec4f989bd13ea))) (q (q (w 0x47c2d789cf126e 0x27a40fa88bf073e 0x37417044d5957a 0x191c1e486810486) (w 0x30340248fd30dfa 0x1b142728cf708e6 0x199c35783091022 0x7d421489bd13ea)) (q (w 0xdc464184d502a2 0x6b40e388e285c3 0x3df40a983e50216 0x5a441b87f50f1a) (w 0x2824517863109ce 0x26f44fa858f19ee 0x7d445f839f023e 0x16442c988008217)))))) (q (q (q (q (q (w 0xb861708a00835b 0x1cfc273c3690791 0x42c23a8c0d0092 0x199c40786c509ee) (w 0x2bf450087a105d2 0x226c49a80931856 0x27a426a815105c2 0x273c214839f157a)) (q (w 0xdc4641811f0b5e 0x171a085c1f5117e 0x163c4ee88c70c36 0x18c425085d30bb2) (w 0x273c2848dcd0c5e 0x2832170ca050b5e 0x167c3af88c70a06 0x20bc17089e90c2a))) (q (q (w 0x7543d08a0f101e 0x47c2d789cf0126 0x3d820fac1f5117e 0x380c34c8647207e) (w 0x11cc67b8a711d06 0x327c33488110a46 0x27240fa889b062e 0x26f44fa86671752)) (q (w 0x42c4cf8a0106e2 0xe02085c3711906 0x7441f982cd01de 0x1f647be8d130866) (w 0xe7c08f87f50f4a 0x40342a9810a81df 0x129c13d8a968217 0xb363a8900c83eb)))) (q (q (q (w 0x42e500874d0215 0x202c169901109ed 0x295c5088d1285c3 0xeb45e8871e862f) (w 0x16be25f8b6289ab 0x752334c0a909fd 0x122e507880b0916 0x22c0518ae5139d)) (q (w 0x1abe1998f2c8d03 0x1bf6072807f03fd 0x35da3afc54f102d 0x33ba4e4c621027e) (w 0x40c422f4a0d93ea 0x161c33888210ac2 0x11454285950e3e 0x163c0a183b90262))) (q (q (w 0x19c462d45958e9a 0x20863a687230e3e 0x175c2db84d10c5d 0x28c282848a94e3) (w 0x14ec2398479139e 0x2a745488a7113ba 0xe5c21987ed0fe6 0x26f44fa84cf1042)) (q (w 0x42c4b88329133e 0x14cc2c5885b13d2 0x28c27b4a718b0e 0x1bec14f8e2c952f) (w 0x2e1c38f8767140a 0x10c41cb83a3074a 0x2b9649b89f30866 0x163c4828a710f55))))) (q (q (q (q (w 0x27cc4dd810b1402 0x273c28f861694e3 0x38b444d80a3061e 0xe5c1d68f9115fa) (w 0x42c4b88329133e 0x4643a6885b13d2 0x341c4828a710092 0x42c4b88a010b1e)) (q (w 0x5a41398f0e94e3 0x74c16888e31312 0x283c5108dbf14ae 0x30fe085897113ea) (w 0x314e28285d70c5d 0x1fb44178ae51002 0x273c4ee80a3187e 0x22fc53886210c36))) (q (q (w 0x28043a68d070b2a 0x27d41638329133e 0x25c44dd89f3137a 0x163c42d89e90216) (w 0xd8c77d4595920a 0x29c63a2838f0b0e 0x280418383b31ff9 0x26f44cf832902a2)) (q (w 0x216c4f4810b12e2 0x30fe09b882c95cb 0x2d8a294c4db0a51 0x4fc61f4c5b80da) (w 0x1242bd8af2987f 0x42c4b88a010cce 0x318608589711bd2 0x280417e86a31021)))) (q (q (q (w 0x31841db83ad1c5a 0xe52638c10b12e2 0x9340858971187e 0x216c05382029903) (w 0x31841dc8ae50852 0x280264fc10b12e2 0xedc1d68e2d05fa 0x35b6085897118c2)) (q (w 0xa1417180b7193d 0x31841db83ad1c5a 0x327e6b6810b12e2 0x3ea46b6c11b0ec9) (w 0x74c0ea805b0b26 0x241427a86310c5e 0x2f405689cf126a 0x26ec4f9801b0182))) (q (q (w 0x22c42d89e9126e 0x2a443f6880b141e 0x3074500401b8fe6 0x33b2056c0c70c42) (w 0x273c49a86310b1e 0x25c40568f1f0266 0x202c42d89e90216 0x20b43f98a910fda)) (q (w 0x3ea402d87649aef 0x28026c6c62f09ea 0x140c3148505205e 0x26ec4f985931b1a) (w 0x31841dc88bf126e 0x216c4f4810b12e2 0x1eb26c6cc71140a 0x18c431685071f4e)))))))) (q (q (q (q (q (q (w 0x74c0ea811d1b1a 0x2c417d89cf120a 0x38b44dd89f3016a 0x216c4f483b7075a) (w 0x1fb44058a0f0116 0x1fcc54887ef1562 0x281400d882d01ce 0x31841dc88bf18e2)) (q (w 0x2d664f810b12e2 0x65449a8b130c5d 0x2b46bb80c30302 0x2a4400d882d016a) (w 0x31841dc88bf0fe6 0x216c4f4810b12e2 0x6e64f8c71140a 0xb7a056c33b1e2d))) (q (q (w 0xa0c056882d0066 0xba4471898907ca 0x10cc5d38d13085e 0xeb471683970036) (w 0x42c4b88c61076e 0x327c6388a0515ca 0x42c57a89708037 0xc8c640401b8036)) (q (w 0x344c3f687dd079a 0x9cc141898907da 0x31c45028c9f0036 0xedc1d68e2d072e) (w 0x2b94085897118c2 0x2d60c88f0e8037 0x3aca00dc5530035 0x3fc40ea43cd84ce)))) (q (q (q (w 0x31fa630c0910aa7 0x24125e8c3ad17a2 0x31c60858971027a 0x273c640c51f1401) (w 0x31c400d89570146 0x164c2c88594993f 0x6c4ab885b13d2 0x188464f86809aef)) (q (w 0x6c4ab80a3139e 0x320427f4c9f98e2 0x30fc31080a90902 0x1eaa640c10b12e2) (w 0x134c2c987ab8b22 0x134e27a86310c5e 0x1223d6c10b0f59 0xe5c30d8f070aea))) (q (q (w 0x27744718153031e 0x17542f08559140a 0x18b43d687ff1f4e 0x141c2828a010f56) (w 0x27cc64089cf09a6 0x30fc42d89e91376 0x42c4b88131117e 0x1e84407879f0f16)) (q (w 0x327c0ea8a0f105e 0x2772269cc710232 0x2efc2a685d50bfe 0x18844008a0515de) (w 0x140c49a850d1f4e 0x22fc6bb86310c5a 0x27d461f813f0262 0x42c4b889bb137a))))) (q (q (q (q (w 0x1d9c0e4885b13d2 0x29f412c83510442 0x318415189371f22 0x27cc572901505de) (w 0x2440ea8a0f105e 0x6c4ab84d31136 0x18c2286cc710232 0x114c22c850b0b2a)) (q (w 0x754507882f0a1a 0x134c44d82ef0122 0x27a408c8c710392 0x6c4ab8ae510b6) (w 0x9412c8b3088a7 0xb4c16880eb00b2 0x1e943e381d503a6 0x114c506425986a2))) (q (q (w 0x22c05189cf08b3 0x27cc219843104b2 0x255c57289371376 0x18c441b87f50036) (w 0xf6a269c85b13d2 0xe5c16a842f04e6 0xcec693838f046e 0x2a40e9882d02d2)) (q (w 0x255c572808b015e 0x42c4b884530036 0x226c22989f519de 0x2b9400d895705de) (w 0x142e2a28bba87b7 0x2a452b882d13ba 0x262422c808b015e 0xbbc44d845307b6)))) (q (q (q (w 0xf6e572801b12ae 0xd5c0ab848d0085 0x1e2409183a3085e 0x1d6400287751b12) (w 0x74c075802700b6 0x28c7c78a9709ea 0xbbc17683db139e 0x1e943c6880b09a6)) (q (w 0x20dc41787f50f8e 0x24dc4dd89f30c62 0x2b9442d89e90216 0xb52021c01b12ae) (w 0x1d3430b405b847e 0xba402185030247 0x1236174812282af 0x1c43f386430cf5))) (q (q (w 0x216c4f48767107a 0x96442383510e4a 0x255c57284330862 0x27cc4dd89370036) (w 0x22fc2cd8af886a3 0x27d412a83a51c5a 0x2622269cae5137a 0x134c1a883e91e5e)) (q (w 0x27d42198431072e 0x114c572810b12e2 0xd4600d89570146 0x200403885d502fd) (w 0x16400287650f22 0xb4452d80eb004a 0x28847c781d305a6 0x27f41a887ed141e)))))) (q (q (q (q (w 0x27cc34a86a30d42 0x216c4f489371376 0x1a3400d89570146 0x9402c876480e3) (w 0x74c16982d101d6 0x28c5078a211f1e 0x22fc0228c1c804b 0x10cc2188b87074a)) (q (w 0x28147d480250fda 0x24dc4dd89f300e2 0x141c00d895715ca 0x27a402189cf0a0a) (w 0x140c383815710b6 0x96421940598086 0x18b45c188370fea 0x273c051815700b2))) (q (q (w 0x27a449b89bb13e6 0x6c4ab8ae510b6 0x964045845880b3 0x1e941ed8b830866) (w 0x18b441b87f50f8e 0x27a449b89bb13e6 0x6c4ab8ae510b6 0x191c7c9407180b2)) (q (w 0x345c50286950d42 0x159c15e8f2f1312 0x1c1c63f80490246 0x42c4b889bd13ea) (w 0x2b94219839708a6 0x241402c80430a06 0x191c6018e2c82af 0x199c34a86a31a3a)))) (q (q (q (w 0x3f0423943518e0e 0x15746fd8d7f0c8e 0xb442c5823704e6 0x1a045dd848105a6) (w 0x255c4de89f50c42 0x1d0a1edc4530036 0x28841ed44d38c3a 0x10c28181570fda)) (q (w 0x2d4a0abc90500b2 0x176450287471fde 0x27a4310850b13ba 0x2bc416845310b6) (w 0xbbc22c889b0152 0x164038815705d2 0x255c57280430a06 0x2ad2021c9050036))) (q (q (w 0x163c22980598c42 0xd4446340718086 0x1142c3810b12e2 0x6c42d8d77117e) (w 0x10c246858f08a6 0x10c412c8812815f 0x11d43f68a970866 0x22fc022858b0916)) (w 0x24dc4dd89f31aee 0x163c2298ae510b6 0x241400d89570146 0x2af)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,282282671080404632232341659679),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,16241778802),(18,1022662088029662530512739385375),(21,128450951049373550557331463),(33,1090003611578941528),(34,123160269013145),(35,1139543212715114589),(36,16175005880),(37,133605495619790),(38,8966140039754874716329),(41,2535548817783202240660741470543901),(42,1004403328727646255),(44,14497210518),(45,747804641768571413518958575622),(56,1090003614867636338),(59,47757181997696025540935709),(67,134154915397662),(68,7600896314764337471503),(71,7158178969948368552070),(77,63140865388218089759925032312006836290),(85,824246152782291087),(86,6936818045461833425043),(87,1090003614934745202),(90,68916852234211894783967389),(101,927837191354318991),(102,8707921672962785788108),(112,7121271973751383490728),(116,1900739),(118,139104530219218),(119,589389831006857680577628890794578243829766),(120,73450656103665879947215002),(121,65893393987040002270527634),(122,127242468005662085500534803),(123,8043708236831480209423),(125,954879131560116373),(131,116010826260627),(133,16241279031),(134,85837127803408787347546131),(136,176482018385934),(138,129357461045743320324849679),(145,16174940336),(147,139104395444254),(150,101167351931015),(156,7158165463546727645322),(164,1072082975572320985181528924174),(168,1425454),(170,1049463522311200918),(171,73145841771271648445063216),(174,1288112510515535901),(177,15637659678),(179,8929075414271926919334),(190,1004402778501988382),(210,1094499516503900218),(211,8412728724089973891266),(214,123314123386405014953541657),(218,9335147001362890719400),(221,96721223748140282277273656),(222,8670992132375961755799),(226,15168036999),(229,104575478007447634317598735),(231,9298140877039728304144),(236,85222285762590),(240,58639654561377445085495434),(247,32342160285473544417697806),(250,264946674421302480245042307086),(253,4462605538603796465946735408185484),(261,8633913992795529773222),(263,873790146729820294),(264,873792345753075846),(265,873796743799586950),(266,124804368777350),(272,14905419600110310195234),(273,873791246241448070),(274,873793445264703622),(275,873797843311214726),(282,107214464712872),(284,102815948316811),(285,122608499892377),(286,1324087980348211239),(287,1324087979945549830),(297,819750800968704134),(299,564558995411049376183882211500),(300,71946493676245460195525294270208794638),(302,1139543208487010334),(311,128103306305670),(314,14020088509750865256508),(315,17780452848009533727295386665674227718),(316,76473450488747293545136322),(318,139104530170044),(319,10994520702001000833034),(320,10994736881380184383498),(331,71335294236807155785498762),(332,810742502202146832),(333,55314813283370765346365466),(334,1053944578930204810),(336,856727051368718126063106515003),(340,25942769225122153660684405521167855167062856146970),(342,981871590655615111),(343,8227896424701978992655),(349,633891798155465475254576693396),(357,11807051246232075247672),(358,1581215),(364,100067437764751),(366,833262149740863630),(368,1022629754908754593174719422478),(377,4746623651378161906564458566901774),(389,4624929189827279971894504673476753),(392,68915671624570731549229206),(395,37782289463144991978414094),(398,1080969475564880016),(399,10551893424772149927961),(403,139104530292918),(404,106115153797167),(406,5111707018198229858482824394784815),(407,828762948562706567),(417,837769598330101906),(418,15638200416),(419,1089973376486105234),(421,102816686727315),(422,76472970648196653763477643),(423,27808651491859996669722653),(425,4612122915974116999197),(426,14020966716625669070901),(428,63140865383266934065693321275441217602),(429,68915671624572380950904982),(439,86447051359343370377486383),(442,1022439175298015382),(447,32342160285471892935270426),(453,828762947891413043),(456,601704451103867260325932089494),(460,1094478076094898315),(462,66497856896844568011686036),(467,708177872398634426966338822175),(472,15168430249),(474,1153060607324774581),(480,130875075230180992547938351),(483,8412557569709195894923),(486,8929061901823307538601),(504,72846045714492014896480400),(507,510087820219908679208912601166),(528,73449327870485795447595072),(529,633901773675279393490155708573),(534,792372905794208187097280798734),(539,129204831371294),(553,16241582194),(554,1288059732078313497),(559,14794739153262386675778),(562,480377259277109102104450097290),(564,6973162020228349214734),(568,1153054011597389993),(571,179225227747334),(578,127557241856135),(581,124829782202400694608322574),(584,1139543212648267957),(587,133606300934298),(590,12322780866295170981919),(591,981883686357368922),(593,326701648179838331831294616179336311816206),(599,12175328513094859710474),(610,1053962173398221003),(611,981897982156300426),(612,1053955576194228362),(613,579423041812259353445935464586),(614,1053962173398212746),(617,17181663439),(618,1153040264145051814),(619,133606435012781),(627,9039769388963176186008),(645,120410416005267),(648,8191340764260302307484),(649,8892357580805304344770),(650,8412647653798115942534),(651,932356186829086879),(652,1094496769738530963),(654,1085491219147604166),(656,8892357587952331268290),(658,104576031414278396255133725),(660,8855446076609906958536),(662,1080987069898670224),(663,1008923428546789520),(666,1139533313754980521),(668,1522279351851835410),(671,1067475172176052429),(677,1089990970819895442),(681,1771099123350428106766),(683,9335079425928473149594),(685,37782510941179011878084630),(690,4746559263381078040980319530901518),(715,1139543208419901470),(717,1026940025743884441),(718,12215115830),(720,1153054011597332646),(722,100617126535338),(724,596758131887771846589743112375),(727,120410415939723),(732,29319845736436971480891418),(736,129207784546474),(738,9298140900131283918875),(743,8670960626972128403595),(754,194073399123990),(757,8412728729038447386818),(760,9335079443522806939842),(765,9335079445721964413122),(766,842269349196906635),(768,15570690183),(769,8265145753303577247900),(770,9335079443521531822237),(774,1135030266232520860),(775,8191286722711960797323),(789,1139544862318485724),(793,1085463728604979342),(795,9298086840439994327101),(796,7018337715373039016012984512905307),(798,5192883711030522651565709531349186),(800,23757406307),(801,23757471843),(803,16242262243),(804,4624854911611423452702424729747624),(820,8191291231262276198539),(826,131953476337832),(829,13355929156955920621615),(836,133606434652190),(839,102266997989527),(841,1445724207648178268),(847,1058458625931436205),(852,1562817794536857656),(853,1135039063399415980),(854,1080994218401956011),(855,101167352160403),(856,1135039063399170220),(857,1067481219825541326),(867,9335147001365508333762),(885,10551947467966604615705),(886,1675407238955171892),(890,139104530219221),(894,37222603098597378193688949778312970376),(895,76473598022154291630325941),(896,1032515439619671655611617468447),(898,26106282038),(899,16175169744),(922,134706416558269),(927,13288988841),(932,1139544311354564786),(939,1843393),(940,14351864145614343323654),(941,8191291231259122057351),(942,14499438098204019736582),(943,34458075608697675058839570),(944,14315123789751604543522),(945,14942159955973048975366),(946,15089733908562725388294),(947,15089887040847405711394),(948,3449143),(949,3481903),(950,3514655),(951,3547451),(952,77681232218344158275428366),(953,68915671633582329186009230),(955,12282282137),(956,76171182131347188388020378),(957,3350797),(958,3481873),(959,633901773380095464461989068988),(960,3547409),(961,14647165183078376472610),(962,1589821252104175642),(963,3350805),(965,3449113),(967,57491443542417847953778846112267059206),(969,3318043),(970,3416349),(971,981886983952621703),(972,3547421),(973,37782916774041236120223758),(977,134155385372825),(978,3547423),(979,7018293141067373108565363972071506),(980,14499591248083033849922),(983,27381350454),(984,846779546028261515),(985,3186983),(987,3350823),(988,3186987),(989,163425616307353245215308726278),(990,3350827),(991,2398346971951317467150),(993,810742502202212376),(995,3547439),(996,247603725700719154157431570448),(998,3350833),(999,100615985512590),(1000,73449401725068867697614982),(1001,2629943),(1002,157786428899408),(1004,3547447),(1005,783706608773414958),(1006,3383611),(1007,37781330205429361757511722),(1008,32342381569829139229523994),(1009,129361814882671981649944602),(1010,32342160285471891861487630),(1011,2515266397298923014271456770277404),(1012,3350845),(1013,80273610948675),(1016,64080595611984007657504902),(1018,3547457),(1019,3187043),(1020,12987588811659330461784),(1021,3187015),(1022,3318091),(1023,14942313105852063088706),(1024,15052993570294320398402),(1025,1058456975657246874),(1026,101167352062102),(1027,224305204486150),(1028,80273610948709),(1029,3383631),(1031,3481935),(1032,16175169712),(1035,34458075586179676921987090),(1037,711649014735487006),(1038,8892389116998751461521),(1039,30226429389155004641198104),(1040,72846193319972551012139192),(1041,86445796872658863465807886),(1042,3394610782212584628246),(1044,3514715),(1049,12765628834750780792858),(1050,131951194357894),(1052,6899798441129537486876),(1055,3383659),(1056,3416427),(1057,32342381650910976496230442),(1060,71032435610616092207415434),(1061,32947139636544433371283490),(1062,1139533315029967005),(1063,12765561280206010277919),(1064,1049464071731642562),(1065,3416435),(1067,35365286459720864111280180),(1068,1094496769738727571),(1069,225),(1070,68915671633582328581832750),(1071,6862837363796154212368),(1072,9445872506200004993179),(1073,1950108670390165526),(1074,14496817287),(1075,1026919683100868776),(1076,1441187618846343197),(1078,4612208489316584456252),(1079,8633923006042299809964),(1082,999913480378237063),(1087,8633918497494601515146),(1088,68916963058805820916039834),(1097,9335056922773676286121),(1098,1004401684494221390),(1106,684627416971264024),(1107,1094478076094898330),(1116,9003105611335123452051),(1123,1135040163179331795),(1124,1153054011597127761),(1129,190767348006926),(1132,39881586497184346132241144157512638478),(1134,810742502202245148),(1140,133605831188693),(1141,86446239720610822038478870),(1151,124806851911818),(1156,133604757168309),(1157,1139543212715376828),(1159,819735405792378934),(1160,8412544060560386654376),(1161,837749804301860922),(1162,13893189713),(1163,864771402066083904),(1165,8043694749126906568850),(1166,2951834876848101343246),(1168,927821796849270862),(1170,981864992377716826),(1171,127558315458711),(1172,1008886590141939808),(1173,2914918868503522131982),(1174,122060556427459),(1176,70730351783723615630491846),(1180,1292583126337929242),(1182,7158165463545855164550),(1184,927828394320977935),(1187,10588723865274370416666),(1189,8891893646813913686075),(1190,9445602263284059603117),(1191,8892127875780407705616),(1192,1945599024791339022),(1193,940939013525403965817992208413),(1194,76171219011306944537690284),(1196,15571108047),(1212,13960339658),(1216,96768432914478),(1217,792726998207307791),(1240,77380587606847830393323724),(1242,109416642166175515877695530),(1252,118761148833927),(1264,71334740848004539675189388),(1265,9298212957725321977899),(1270,96768768483463),(1276,16309330143),(1283,133605361385670),(1284,1026942225639678146),(1285,999912930287362190),(1287,3383583),(1288,2629919),(1289,594278926414552331282430550159),(1290,1288079525166702614),(1291,6420237140058287759494),(1292,103366643605651),(1293,157784281120816),(1294,8264979067335235330075),(1295,133606435258566),(1296,3383599),(1297,194065882890262),(1298,8670969627573507727499),(1299,3579064711049407315982),(1300,173179591688272),(1301,139104530137272),(1302,72538648572195291275821096),(1303,3579064711049407315990),(1304,1058466873409683663),(1305,15839617219),(1306,70729798237272470224715911),(1307,1094496770007457994),(1308,118761216139399),(1309,1026940026280878283),(1310,1026940026280861838),(1311,8412670175645416308881),(1312,2676410688265589827272813925255976131308421260),(1313,8966063485158279004307),(1314,133606502392010),(1315,8633945524040772264110),(1316,1058448728514674830),(1317,29319845686895725909254158),(1318,1080983767806124125),(1319,1734183115005848895502),(1320,1080969474154668091),(1321,737839769391406242160554893322),(1322,133606502391978),(1323,1288079525166702606),(1324,131952738099254),(1325,11142315338119512449038),(1326,8892199937224012447774),(1327,1080943080708104207),(1328,8965991420966902775942),(1329,77380144781394623805800624),(1330,109962371203209),(1331,8412715218238961229974),(1332,9445818463007429484717),(1333,1085496714558021771),(1334,1771099123350428139534),(1335,1288059732078305294),(1336,636375235828360906887405166742),(1337,1153060609203740843),(1338,37781330209935160945033242),(1339,6604497364079528575018),(1340,8892357580805304238225),(1341,1414228693312036890),(1342,1771099121151404851214),(1343,127558516924591),(1344,132506319249583),(1345,1017919073197408302),(1346,140753059119257),(1347,139104530088114),(1348,2398346971950243561486),(1349,132505648242871),(1350,4612208495364301094992),(1351,7600900817820719300686),(1352,3514721),(1353,1026934525165486219),(1354,176478126571600),(1355,12322785372643577421855),(1356,235859270705244),(1357,58639839069355527435075730),(1358,3383643),(1359,16376553667),(1360,77380587602344779582177480),(1361,3416379),(1362,2580767),(1363,1134987379708313724),(1364,17181712543),(1365,68915892971990466314748043),(1366,100617260753046),(1367,626466576841461225469628711106),(1368,3416445),(1369,972891331985793162),(1371,932341891634380959),(1372,14315123807345938333762),(1373,140754468774076),(1374,2097377),(1375,9445602263284059619501),(1376,133606032556210),(1377,103366643826827),(1378,842270997189091467),(1379,9298140884736309698590),(1380,7084265876919165763648),(1381,8191178609932020826246),(1382,8191142586083341156491),(1383,8191196638075298168971),(1384,14899765398),(1385,932341340804694166),(1386,77378373745326615828873246),(1387,139104530219186),(1388,2398346971951317434382),(1389,17181712591),(1390,100617126535310),(1391,2892111),(1392,3416411),(1393,16913342588),(1394,16241279040),(1395,1153060609137115352),(1396,2744607),(1397,2951834874649078087694),(1398,132504440135849),(1399,549708249223172657682385600646),(1400,990912328639307915),(1401,127556637876399),(1402,100617059385486),(1403,1134992872366907451),(1404,139102717911193),(1405,1597606),(1406,2398328957551734079502),(1407,1058470170803527819),(1408,8265123215508995563547),(1409,16309330130),(1410,842269899086766219),(1411,932347939015483531),(1412,9334975834338937225364),(1413,869295345141883022),(1414,869297544702107818),(1415,17181745336),(1416,1153054010322264240),(1417,1135030266030686301),(1418,1058456975791464618),(1419,129206173802669),(1420,8892398125847945052354),(1421,1080987070167130256),(1422,4421951568671201013072014170382365),(1423,1441187618644942865),(1424,2398328957552807952398),(1425,8670987639222433071242),(1426,1153055109766635701),(1427,4612208486566060326968),(1428,1135039057962475613),(1429,102816753819802),(1430,2398346977999235465242),(1431,9445868005901865779412),(1433,8633913992245169733770),(1434,8191345281055680061599),(1435,1288072926217846801),(1436,129207784136843),(1437,1058466322848465038),(1438,1026919682631073959),(1439,129207784038539),(1440,96218408665131),(1441,708167596529302829295919685654),(1442,7490215850328657715346),(1443,8966117539901095764115),(1444,1153060608667254965),(1445,103915594293390),(1446,96218677321870),(1447,67101840096722676924661899),(1448,8265123232005697019962),(1450,1360184397399375886),(1451,8412584594056276205740),(1452,9445872510600199282875),(1453,1022612225890252600466699935773),(1454,1080943079768596527),(1455,1080959577744744497),(1456,133605361270938),(1457,13893189774),(1458,7084252354570109820987),(1459,122059884912775),(1460,8412715218238961189014),(1461,8855301946026721869968),(1462,7084401006900703273116),(1463,115462613680263),(1464,134704335896755),(1465,3579082731498653745226),(1466,8412728729038447247554),(1467,633883637574132679281430823058),(1468,1094477526070509718),(1469,1094477526070542490),(1470,869297544030929050),(1471,8191345281055680061597),(1472,1950091627960090650),(1473,3579082729848245289008),(1474,1094496769940324502),(1475,123617277192009961460531234),(1476,1058466322915647686),(1477,1153055109766881449),(1478,140753864687785),(1479,122059885191318),(1480,10552375365460568563734),(1481,3579078226246335963158),(1482,999919527894032538),(1483,1094498968359362743),(1484,32342160285471893740576790),(1485,8855504605810728960144),(1486,14027399334),(1487,134156727967954),(1488,1292566082363932698),(1489,123709958013078),(1490,70730351792736862400528588),(1491,1441220604597829661),(1492,16980517057),(1493,8043618171433854951451),(1494,10552519497145680912398),(1495,68915929865478613935382674),(1496,633898146455013130037752103085),(1497,8892389092256384262289),(1498,3579064710499651502097),(1499,1288061931101593622),(1500,68916557171886655438127242),(1501,14094557334),(1502,12765709902292852490266),(1503,999913480378343563),(1504,32342344757422828875407377),(1505,1139539913509396685),(1506,1099011914909311159),(1507,3579064711052628934726),(1508,132506319249577),(1509,708169410360627974136431861807),(1510,4612208495364301086808),(1511,133605831123154),(1512,132503433552038),(1513,157240564899862),(1514,133606435135689),(1515,8891893646813913686076),(1516,4612172457769041354808),(1517,193528073035868),(1518,16175055041),(1519,1818817),(1520,73450914385104509913620614),(1521,96768768655499),(1522,190771777732688),(1523,65288414388235946016456838),(1524,122060287918215),(1525,9445831977653528838325),(1526,133606837780693),(1527,10552519480646496935958),(1528,109413756493959),(1529,626468692314013048385370931338),(1530,15101296848),(1531,9039467605451239817296),(1532,824256049930616982),(1533,1153060607593193651),(1534,2072798),(1535,140752656728233),(1536,1843422),(1537,15168102569),(1538,133605830877365),(1539,139104530301148),(1540,3579082731499056414794),(1541,124258706907271),(1542,16376537304),(1543,129758144053323),(1544,129203220398110),(1545,94904624852840169098043423),(1546,4766925872859400083915588722835590),(1547,9335110969817562456221),(1548,133604757135541),(1549,12765561280205473407007),(1550,1974494),(1551,1094498968963309715),(1552,100066162270238),(1553,3579082724901046706193),(1554,8191340772507713495179),(1555,1094495116645810315),(1556,1008927827197239452),(1557,1288072926217814033),(1558,120410483581133),(1559,8191327260059026669702),(1560,1080983767805583387),(1561,101167352135815),(1562,76171218970774547891298449),(1563,14497235151),(1564,134154915684535),(1565,118760544657558),(1566,104576695564619044209549341),(1568,1053937981860438159),(1569,133605831155925),(1570,119858982183002),(1571,1032515441575152628765896966170),(1572,67103352927907751042203800),(1573,134702725242923),(1574,2951834876848101343249),(1575,130307229188301),(1576,1139540462862344379),(1577,1585320401255915597),(1578,122059884773511),(1579,8966203112692465148098),(1580,1878069771875614780),(1581,113810930253963),(1582,7489814993673575350352),(1583,133605361385607),(1585,1135039057962213437),(1586,3394610782210705539094),(1587,549710664971405635342310129678),(1588,9298212975316300472413),(1589,157784281153592),(1590,9445872510600199233693),(1591,9298240006267967611082),(1593,7158129430352400441490),(1594,455617246170867498827846647839),(1595,139104530268344),(1596,1843407),(1597,626470204061682465020520759490),(1598,122055857741907),(1599,16376537272),(1601,133053122068510),(1602,122059884716167),(1603,176478126538832),(1604,16617053865335653605904364094353457167),(1605,1558361475721683018),(1606,1153049060238074006),(1607,8929224050653963911366),(1608,16175087817),(1609,1153055110840385717),(1610,1851593),(1611,133606837936329),(1612,68916963058801972490772634),(1613,138554707026089),(1614,15168102535),(1616,1085496717980950733),(1617,122059885043847),(1618,1022419930287661190),(1619,4612208489316651565116),(1620,16980517086),(1621,133055538389193),(1622,8670969634721742938251),(1623,1099005867662516396),(1624,1099011909875818634),(1625,626468388938756412872705859722),(1626,238054401105946),(1627,1139516821147566234),(1628,29319845722916825340444701),(1629,1585335794821431325),(1630,122060287426695),(1631,8929066404873044705419),(1632,3579082725447916797974),(1633,76473450479740094625972418),(1634,68915671624569631903293579),(1635,1058449279075721355),(1636,1135039063264878779),(1637,1139539910891774106),(1638,103916131229846),(1639,10588994098295986184221),(1640,1094477526137757862),(1641,8412710713539151020189),(1642,95662813470735),(1643,16175087823),(1644,17181663391),(1645,999917878022430855),(1646,106115490046128),(1647,1044959370579132584),(1648,9445872510601608790221),(1649,8929061901822569136274),(1650,1089973376687267975),(1651,14899814550),(1652,140753864425561),(1653,1085496717980852429),(1654,100953275647418391828496463),(1655,125358218330254),(1656,1153055660596273321),(1657,129204093018158),(1658,1085470326144581777),(1659,125358889861314),(1660,15168299209),(1661,122060287697031),(1662,157240564899854),(1663,1026942225639629000),(1664,9298249016765891453144),(1665,1139543212648235177),(1666,16309305557),(1667,132505648160937),(1668,8966117539350199099539),(1669,2097371),(1670,2072795),(1671,127557845917849),(1672,140751985369257),(1673,1441220604597854264),(1674,1974491),(1675,1441220604597854256),(1676,8265006136766252679319),(1677,1153055660596191413),(1679,9445872505652396908717),(1680,139102986395829),(1681,8929070911221921120426),(1682,1843419),(1683,842273746773524627),(1684,102816619479187),(1685,8043645193034236928064),(1686,139104395854029),(1687,76473450425678205386334362),(1688,842273747780214938),(1689,9445818449810739798161),(1690,9445872505652396794013),(1691,7084346957107501006992),(1692,16174932173),(1693,8670969628123868012742),(1694,9445818460806795698345),(1695,851282596369686674),(1696,1099011913835520147),(1697,122060287369351),(1698,124258706972807),(1699,1089990971155439762),(1700,13892804755),(1701,140751985254553),(1702,819754099772031030),(1703,7711175920355039723542),(1704,1080992559536922699),(1705,1094495120471482569),(1706,9298249011815740006580),(1707,1153060607324782773),(1708,1153060607593250997),(1709,318541518243955759350364316440427875754043),(1710,2974031),(1711,1089993170245247111),(1712,104576031436796394391986205),(1713,6715367030839668039826),(1714,14020088509750529499165),(1715,9335137989768072790221),(1716,66800641758581733673123996),(1717,1135041812513890484),(1718,1012654900665982928595003195398),(1719,133603213631623),(1720,116009685147786),(1721,96768768458887),(1722,999886538786586759),(1724,58639839069354977142194310),(1725,17248469046),(1726,1026919682966642856),(1728,1058448728716075162),(1729,37782510941179012280967216),(1730,133606435012778),(1731,122059884773465),(1732,117269494144196338226946082),(1733,122407096840658888262115334),(1735,100954161428869262558674958),(1736,29319808829428677921341469),(1737,1441187618846318617),(1738,122105197422654854925770786),(1739,851283146058317978),(1740,102816485294234),(1741,73449401725068868234485894),(1742,1058449279075868826),(1743,133606435135701),(1744,8892380107049778143374),(1745,1085463729074946190),(1746,8191286724913870004363),(1747,596756015898580572025390678210),(1748,9445818463007094210759),(1749,999920078253801619),(1750,8670987648019868237962),(1751,3579064711052628934670),(1752,1094478076094660755),(1753,601707171482019217629267410998),(1754,133605830910133),(1755,96768768688297),(1756,7121294495598012334134),(1758,9445872510600199184541),(1759,1288079523287638030),(1760,114363102011527),(1761,626466576841461225469494444186),(1762,1360178899908419598),(1763,8191327255111224582282),(1764,132506117669015),(1765,72846008753442725167464617),(1766,12322861933837510909966),(1767,8265082710607321956496),(1768,1094500068474699926),(1769,120407194755214),(1770,9298023808193931870364),(1771,9298023808193931911324),(1773,8264857500385557954656),(1774,873796744135131270),(1775,8966135548799832473746),(1776,133605831172274),(1777,133605831172277),(1778,8966135553747634798738),(1779,9445831969406386192568),(1780,101167352111254),(1781,7158124910807975280774),(1782,7637740263871517638790),(1783,9445818460804648116395),(1784,932341891634290827),(1785,1017922379652120710),(1786,8043483056850581823504),(1787,1089990970483851399),(1788,1135039063399309484),(1789,15168299174),(1790,581900735574761486513669161099),(1791,73450656256805862215680204),(1792,1017927327454445702),(1793,1067478468093370536),(1794,633901773675225360191439995036),(1795,1876175),(1796,15570952358),(1798,15167774855),(1799,122060287844502),(1800,56523849801464234482458638),(1801,1049464069583937707),(1803,16175087782),(1805,133603012305043),(1806,1080966175754780699),(1808,9445831977654804037814),(1809,19647110851798349423779854),(1810,76171182140359338062487722),(1811,128104850071694),(1812,134154445988024),(1813,7600923336362504347663),(1815,8412584591307564245134),(1816,564559297937638673671957897362),(1818,986391134678106271),(1819,8412526042313250930856),(1820,846779545692659851),(1821,7158183480145401471146),(1822,7158183480145401471149),(1823,9445868005352243855529),(1824,810742502202261534),(1825,864790096045736000),(1826,7084337941660231131200),(1827,7084391984856363483200),(1828,102816283992218),(1829,133606434980006),(1830,133606435258534),(1831,102816753819818),(1832,101716571013289),(1833,76473487157030168680571050),(1834,986391134476787871),(1835,842269349196808334),(1836,1080977166776803345),(1837,7158178974346951868550),(1838,977386684672082064),(1839,76171182131326297667141807),(1840,101167352119471),(1841,12322906976431257542726),(1842,12322906976431257542670),(1843,4746529559774594979481672800354320),(1844,70730351788228314701971594),(1845,8191178614879823151238),(1846,100617260753031),(1847,124258706989203),(1848,986391685037899935),(1849,4503205015900996322278172613755014),(1850,67103352927907749632868498),(1852,14020088509751536353357),(1853,73450324089288103625375883),(1854,124256626532487),(1855,7158165463547868733606),(1856,1153043564492038328),(1857,8929251052458102587560),(1858,1085496716369977517),(1859,8670969634721742692491),(1860,842269899086880907),(1861,8375632554165831827623),(1862,101167352119342),(1863,130303873360038),(1864,76171182131329593450250374),(1865,1053944579802652841),(1866,58639839069350577686372486),(1867,1139516821147680944),(1869,1026941125657837718),(1870,8892199938323725557814),(1871,7121262966551994310710),(1872,1157553209621135510),(1873,1058460825156141226),(1874,7600878300365559554063),(1875,1585335794821455960),(1876,9298244509317838848174),(1877,73146875099735434166681735),(1878,1288061931101593614),(1879,139101174415414),(1880,9298086833846011830353),(1881,8929061902373466005673),(1882,4929100957977402469016370397888576),(1883,981899631557959818),(1885,9445602263833815408813),(1886,129207985979598),(1887,140753663467696),(1888,11585118260681968443421),(1889,851280946699559085),(1890,101167351849095),(1891,1013415479945461788),(1892,1094475325906346131),(1893,7158129430351393734795),(1894,8375646064964713889943),(1895,62871116281940435107168392),(1896,133056612335814),(1897,8670969634721743102099),(1898,101167352135855),(1899,8929174493463661822102),(1900,4624869764775942602002249773301894),(1902,13355924648408021327914),(1903,8043492070650799120522),(1904,62266173752288553118916752),(1905,6715326496793754263686),(1906,1058442681200779430),(1907,8855364984325265956945),(1908,68915893012529460567990440),(1909,58639839069354975732777094),(1910,71032730817082911062605962),(1911,8191340757661420576902),(1912,1139541010403442861),(1913,124806650757288),(1914,8412557571359201657000),(1915,131952066830360),(1916,9445602263284059594925),(1917,1135041812513841332),(1918,9445602263833815408809),(1919,106115489980585),(1920,842273747041992851),(1921,986403781008244890),(1922,134156727894235),(1924,1012654900665982928595003260938),(1925,66497856869826268782346380),(1926,1085463728873414798),(1927,68915671624569631903293594),(1928,8670811983992216232071),(1929,68915893003520062491336849),(1930,1094478076094898346),(1932,68915671629080378624761991),(1933,824254949747802251),(1934,15570616455),(1936,74054823978158554413744268),(1937,140751515754680),(1938,9298262511619103187123),(1939,842270998598623371),(1941,9298240006267967250602),(1942,101167352135827),(1943,8412557571909225906326),(1944,9482761490200591196299),(1945,1085468127255675049),(1946,2097359),(1947,133601266843678),(1948,86869069873182),(1949,133605830647955),(1950,9445868005901865517236),(1951,9445868005898644258985),(1952,856725236946700783730016108570),(1953,101167352111263),(1954,124806986391724),(1956,133605361016971),(1957,1053941280395296874),(1958,1026919682631098536),(1959,14966014030),(1960,927840490828922958),(1961,66195625441946408410366091),(1962,8265123242997524987979),(1963,981870484633411611),(1964,828762948898177171),(1965,819754099772031091),(1966,10552519480646496935950),(1967,123157517066336),(1968,1085491767225467048),(1970,8966144560946687983763),(1971,842270998598467723),(1972,1008905284121591904),(1973,711654509138894875),(1974,8191291231262612177035),(1976,827014676003959742973000204302),(1977,27505239328232134907518990),(1978,3712052368799887024581642130251802),(1980,3579078221848289452046),(1981,9482720952853525373111),(1982,1441187618913443865),(1983,1876193),(1984,1099011912090706067),(1985,106115154460838),(1986,70730351792736862400528523),(1987,14497095849),(1988,1103505068974841952),(1989,8265069139324829949967),(1990,2914801762269296582678),(1991,1288072927291629590),(1994,122059751022787),(1995,17181745368),(1996,1080969473349263407),(1997,792357796103220073476047437872),(1998,56826413437437686773571754),(1999,927843239607869518),(2000,1099011913835569335),(2002,130304410247341),(2004,123315045737123898500644930),(2005,6863017558368784269427),(2006,34456821072447733923659782),(2007,12766061180315008196639),(2009,14899937475),(2011,1585335794821455952),(2012,21763284487978060213207046),(2013,1044959370579157166),(2014,8633760831917237985303),(2015,77380550699845585422647467),(2017,8670969632521981649090),(2019,96768768655375),(2020,70729023428980979902259366),(2021,82209907325445914880999431),(2022,1153054008711512237),(2023,1153055109766717621),(2024,3579082725450198745136),(2026,1080992565912002603),(2027,1292568831210217497),(2028,2398346975798534291481),(2029,12765583798204147130397),(2030,139104396075184),(2031,1080966725577695366),(2032,133603750527158),(2033,1013430877135978650),(2034,100616723611694),(2035,856730678146176996341057290266),(2037,264946977058585753524415750169),(2038,122406174417886809864421391),(2042,794830952076878642830650073119),(2043,10551893424771076136977),(2044,129206173704365),(2045,309517351981630540618521722909),(2046,873799495061995695),(2047,132506923172013),(2048,1085496715094909101),(2049,1032515439619671655611281924127),(2051,103916131229862),(2052,10551947481162623344671),(2053,1032515441575152628214060523546),(2054,2097311),(2055,1974431),(2057,68915671624575129729958038),(2059,76169411027718040785748122),(2060,4421921852669464786384378587996207),(2061,2329486767356351424437063343924869841002446768916767563810),(2062,3579082724901046837265),(2063,130304678666394),(2064,2398288419657529606161),(2065,133606837780661),(2066,96768164479022),(2067,1153054009718079657),(2068,133606435037354),(2073,3579082724898160984081),(2074,8892312527214696603738),(2076,15637856310),(2077,16174784685),(2078,932341341542989959),(2081,1103515514939269286),(2082,8966203109940934369446),(2083,1080977169931051089),(2084,8228117154419229171866),(2085,710651029405472784137509625887),(2086,9445831977653528838343),(2087,101167352111257),(2089,1002758937318736161087940681743),(2092,9298262516566905512115),(2093,140753864425641),(2094,1153054009718022289),(2095,842269349196734606),(2096,824254950418817166),(2097,824254950418858126),(2101,264948790484262719457119920175),(2104,76472970648195005167239307),(2106,127556637876270),(2108,8892357563211104788625),(2109,15369650290)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576232 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ec4178fb713b9 0x216c4f485870916 0x6c4ab80a308a6 0x1ebc5c38bd686a3) (w 0xd4430d89dd0bb2 0x27a4085893713e6 0xbb42c7890510b6 0x55c177889b14f2)) (q (w 0x10c03889cf0a06 0x2bc572801b12ae 0x3032085c9f5137a 0x42c50283518df2) (w 0xbbc44d8a790b1e 0x1c44e7850302ae 0x2b9400d89570086 0x6e4fa89bd015e))) (q (q (w 0x10e38382bd0245 0x6a038cc87163d 0x1d8200dca01201e 0x1d1479a40af8e0a) (w 0x55e11b8b208217 0x1fd421982590861 0x1fd43e3842c84b3 0x1c8c538872087b7)) (q (w 0x114e0078eca885b 0x44a22cc69b0d0d 0x71c2b4836102c2 0x3c1f083df00c2) (w 0x28c495448b831a 0x14363a58b58891b 0x2e2222cc4b308b1 0x1a1a2a6c499092a)))) (q (q (q (w 0x1d3c55445599ad2 0x17fe2ec85b68b2b 0x7fa30bc0c71695 0x29c82f46818c2a) (w 0x132e26585008e97 0x1dd60ce81011cd1 0x2b23c4c13f122d 0x177476340ad881a)) (q (w 0x423c6c5d9132a 0x1e461478e57169a 0xe3a3d5cae10b6d 0x142452547ad876e) (w 0x20b612686648f5f 0x14c244dc0551329 0x4d448b48bf81c6 0x375c17148e38276))) (q (q (w 0x22c051885c920b 0x24d623a8a9690bb 0x1c7c49bc3650e75 0x137426349578df6) (w 0x2626169815092e3 0x26ee008800b1db1 0x26f617e8def1b45 0x14824e7c66701d1)) (q (w 0x24aa4eec7070caa 0x171c6e184a102d2 0x107448549e9925a 0x340c32349f38d46) (w 0x27d63398ae717fe 0x27f60bc893914ad 0x2776606835113b9 0x1fcc54880470c5d))))) (q (q (q (q (w 0x271417e8949163e 0x27744088503111a 0x1a8c0218d332076 0x3a41a889911ea2) (w 0x1bec3a289f50cce 0x11e0248397181a 0x2c3508cf90fe1 0x1c1c77980150022)) (q (w 0x1bec02385130086 0x199c07489f50caa 0x11e3a28c0d06a2 0x2cca3f8c1970699) (w 0x2e444be49498116 0x2c047ec49dd97de 0x28064ca8967116a 0x33634184db0199))) (q (q (w 0x38f21dac7450769 0x90473f4a0585fa 0x6ea525c3b7141b 0x38bc17241bb8522) (w 0xdb41af86e294e3 0x1d041d78efc86db 0x2aa4324843e9553 0x31a324c7411df2)) (q (w 0x2ad6585824117c6 0x192611984010c91 0x2b9658f81bb02a1 0xbca585c4bd1e05) (w 0x10141f04b3196a2 0x97c821871c96a3 0xf7c4aa8b5384ce 0xf9463b8a0501e2)))) (q (q (q (w 0x2d662198431072e 0x10cc5ac837917a5 0x2d6633387f50f4a 0xa0c20182f91c75) (w 0x2fbe1de8c929723 0x139e38d84e70e45 0x115261fd03b1409 0x176c2de4c618f4a)) (q (w 0x31fc6b5804898e3 0xb6616c84fe9903 0x321e059862509fd 0x157435f8b1104f1) (w 0x31dc57386e304ce 0x38da13cc6ef0ce6 0x23b2649c40d0812 0x3f5416a4c9f83aa))) (q (q (w 0x31c60b98c709a07 0x13f427f849519fd 0x34763228dac89fb 0x171e2e38b450b95) (w 0xfee1fd83fd0ec1 0x273482384a71899 0x19d21fec89913f6 0x20d25a2c40b081e)) (q (w 0x19d20c4c189031a 0xd9416f8e510572 0x37a4147824d1ad3 0xb9c0318d789ad7) (w 0xa3c6b580071372 0x2e4412b4d6b849a 0xcc419d8e311cfe 0x95e4dc89f1049a)))))) (q (q (q (q (q (w 0x2de43238e0d15e9 0x37a41db86750506 0x35ac19d88350662 0x284459b4d77849a) (w 0x2264481816915ca 0x3c4405e8d691b3a 0x40f44e68d771492 0xe5c1db86750506)) (q (w 0x20d412b899d1bd2 0x9344dc833b0662 0x95e12683951ad6 0xa3c16e806307c5) (w 0x2b961f28c6a85bb 0xb744dc81e11ca1 0x19d412b8387070a 0xb9c053832085bb))) (q (q (w 0x35ae1478c6b97c6 0x393a6bbc28f1c9d 0x26e416e8d7703c2 0xb7612b8385070e) (w 0xb741418d6907b9 0xb7612b8387070a 0xe24173806308c9 0x4dc09f883488cb)) (q (w 0x95a6bbc2571ad3 0x15ec39f4d7f827a 0x368e12b8d8d9a22 0x368c77a82b91ff9) (w 0xb741c689f11372 0x35e23d8cd770f62 0x267404582e908d2 0x1d4417382df08ca)))) (q (q (q (w 0x4644dc838d0f62 0xa3c00382dd04ae 0x9346bf89031aee 0x235c60d88cc84af) (w 0x5e44c342dd9186 0x333c375446593b6 0x1ec65528ec088d3 0x1922552c3031b6d)) (q (w 0x100c7ce46498752 0x1d0477c82f90506 0x1f4e3e98d12999f 0x26ca24cc4990a61) (w 0x14c622284490cf2 0x35de26082930d15 0x282a6bcc4bd1bf9 0xe7c7114a0b897a))) (q (q (w 0xb8c12f8a489aff 0xa5471c4a498522 0x298e5048a629b47 0x30da6dbc7511a21) (w 0x32c0318cb71df6 0x3be41588f13018a 0x30e46db8867129a 0x2c3c0188331067a)) (q (w 0x2df261cc3850ea2 0xac478980c500c6 0xcc4433894d1df2 0xe143a88b0f0062) (w 0x32de2bd866296fb 0xe2461c8b7d0cde 0x2dc827820296fb 0x2dc5be8385014e))))) (q (q (q (q (w 0x30e617e886696fb 0x36de1988f3305be 0x2c3c19885fd10cd 0x36341c483850e9e) (w 0x2bea5becb7d0e9e 0xcec1098d8d8712 0x1cf40dc81fe9b77 0x1bf46be82bd07c2)) (q (w 0x3c4c74b41b9881e 0x7f20dcc3310372 0x412474b8b9b10c2 0x218620787411752) (w 0x219a5cdc66d0e45 0x23644ed4dd98cde 0x17c430281a291b3 0x347e3a08d1f1996))) (q (q (w 0x3a8a6ddc13f1b75 0x191c70b4def89b6 0x1226fec389067a 0x1a5434384bb1986) (w 0x36ec0098dfd052a 0x32041c2874d161e 0x1a561c2833d0662 0x330e82c8f211e49)) (q (w 0x152a30fc61f1669 0x2df457a4b358ac2 0x5445becdbb051e 0x33dc303848a9bfb) (w 0x4c0c6834d1a22 0x1c34331448b961e 0x11b42fa8e051c17 0x3854705873a9c2b)))) (q (q (q (w 0x382e0098cf70af6 0xcc43538d1110cd 0x4c4288385161e 0x382c391871f0df2) (w 0xe246dd8b0f0916 0x1562428c73d070a 0x1f944ed4559852a 0x240a70ac90313f6)) (q (w 0x6e270cce150146 0x4c4198886704de 0x27141948385063a 0x344443382c51c32) (w 0x67c02f860b09c6 0x1c1f0816900c6 0x15642e987230df2 0x2c3c705871f0e62))) (q (q (w 0xb1c24588510712 0xcc41c286951bfa 0xd320dccdbb027a 0x382c0dc83d91a22) (w 0x2c3c6dd83890916 0x15d461241b9870a 0x9a46be8f0e863b 0xe1419e8f3d161e)) (q (w 0xf666dd818d0662 0xf646ec82890589 0x13a42bc831d0c1a 0x1c7c67b84dd09d6) (w 0x2c3c6dd801320b2 0x6e419883851e7a 0x15a408943d9867a 0x330c0e3871f02c2))))))) (q (q (q (q (q (q (w 0x3cfa245c3310676 0xcf40dc8331070a 0x264431b8a888ab3 0x38644e6460b91ee) (w 0xf840b4819f1626 0x1e424547318512 0x15644338731031a 0x1a546dd833107b2)) (q (w 0x37f41c28b0f027a 0x1c9c50140798372 0x240a1ecc79d1562 0x250437383d9039a) (w 0x15e421f86fd0e3e 0x219c0228ff904de 0x2c3c08c866f0e86 0x1a343598b13058e))) (q (q (w 0x18c035819f0d0e 0xa5466383e102d2 0xcf40dc8f3d00f2 0xe146dd80070662) (w 0x1e634a8dfd027a 0x6e64ce8c630861 0x2fd42c285031269 0x3e3c3d0880f0c2a)) (q (w 0x1c7c77d89cd0232 0x37f40e6c9030b3e 0x167c38f90590d2a 0xcf4198813d00f2) (w 0x313c356426f870a 0x9bc39e8695052a 0x18f21eccdbb00f2 0x2cd42cf86151d02)))) (q (q (q (w 0x1be41ec83e1033e 0xcec19e873b0e7a 0xe145878dbb0026 0x2e6a1ecc26f00f2) (w 0x9bc1ec85fb0b5a 0x2c3c6dd801300f2 0xc743064079870a 0x15e4337834d198a)) (q (w 0x1c7467b859f09ba 0x2c3c00987350e3e 0x219c20181fe84df 0x2c3c3a180451a22) (w 0x4f46fe82c700f2 0x1d0a18ec331070a 0x3c3a18ec31d0af2 0xcc418e84111e7e))) (q (q (w 0x1e41ea83d7161e 0x3c3a18ec33d070a 0xcc40e643d98cde 0x37f41ea826f063a) (w 0xe146dd8695027a 0x73603c83d7067a 0x3442137c59f0e3d 0xc740e6834d0b3e)) (q (w 0xe14587807907ae 0x3e3c47840799b76 0x7363fa87a50862 0x127218ecac711f5) (w 0x303c245cf8f15d2 0x161460184750c8e 0x3c3c3588903139a 0x4641eb8d19081a))))) (q (q (q (q (w 0x1c2432a813d0ea2 0x3bec792846d0e9e 0x1e43a287410662 0x34621ebc695067a) (w 0xf5c1f04559831a 0x1e43a8874f0ab2 0x219a1ebcdbb027a 0xa5414486471806)) (q (w 0x36ec198865507ae 0x19441ec43d7867a 0x36c138867487b3 0x103406583d901b2) (w 0x32dc39040cb87c2 0x346403180ca81b3 0x1a541c483850662 0x4f45be87510e9e))) (q (q (w 0x542065c0791b76 0x279a06dcb7d07ae 0x204c27a8271a08e 0x3e644a0860b039a) (w 0xf5e24d8528839b 0xf5c072815903fd 0xafc03784a1039a 0xf941ec8dd71baa)) (q (w 0x1d1434a811907c2 0x1d3c0658b7d02a2 0x36ec09e80790ea2 0x1d443a78dbb0ab2) (w 0xe1406c813d00f2 0x198203cc0db0712 0x19446ec40cb8c8e 0x1e414482950196)))) (q (q (q (w 0x36ec1c48331067a 0xcc41448dd880f3 0x37ea065c6511b76 0xb041f040d98c8e) (w 0x19bc280886700c6 0x13043438aff0cae 0xcf432880cb01b2 0x1e46dd83890662)) (q (w 0xe2470440cb8e82 0x191a065c0cb00f2 0x3666fd8b630982 0x1e603c80cb1e69) (w 0x32e14a8b390ef1 0x36e1db86731e79 0x193c0acc6510cc1 0x7341e38680839b))) (q (q (w 0x32041dc83830766 0x36e198833d01b6 0x35aa0e6c24d0bf9 0x19445878d550706) (w 0xa3c0e6835b045a 0x73603c8331067a 0xedc7a2815910cd 0xd6e03c83310726)) (q (w 0xd6c1c18b0f1e5d 0x185444d435b80f2 0x30c40518e14870b 0x185430d8b13139a) (w 0x196406581511206 0xcc419e83831e7a 0x7341ad82390c42 0x8e434040db81b6)))))) (q (q (q (q (q (w 0x36c1c983b90766 0x3cba06dc07906b6 0x1e41988867076e 0x36e31180da839b) (w 0x75e1d981d72091 0x54412883291251 0xecc03c80db0726 0xd6e667833b0e82)) (q (w 0xecc4a68f1310c1 0x11411882290e82 0x75e1ad81d7199e 0x75c1d98b0f0399) (w 0x90448841cd8e82 0x273c66441d78c92 0x291c14a8a19044e 0x75c4888b0d0802))) (q (q (w 0x91c1d98741161e 0x1d0455f838f1866 0xd6e1d981cd1f06 0x286449483290fb5) (w 0x75c1ad84071586 0x2c3c55f838f1866 0x7343a083b31f06 0x342c79a804a839b)) (q (w 0x28cc14e41d78e82 0xebc5f182df1cfe 0x244214ec2ff0482 0x39fa1adce37086a) (w 0x9041d78eb3153e 0x1ccc209835b05fe 0x411a1adc653082e 0x280a1d7c5030d86)))) (q (q (q (w 0x3b0c66e43d98e56 0x129c48e440185f2 0x37a2209c9c513ca 0x17645e044358752) (w 0x13562bc84d48a53 0x10d63a08435049a 0x109419781f71569 0x2aa417f829d06b6)) (q (w 0x1d041d98b0f1222 0x10040e686210c46 0x15e468841cd886a 0x1d045878911053b) (w 0x2c3c48888050766 0x279a197c3b30e82 0xcbc1d987411f9a 0xcbe0e681510652))) (q (q (w 0xd6e0e6832902a1 0xd6c7c483a918fd 0x28c46c432f865e 0x273450188e11206) (w 0xea6246815086b7 0x10065568f271dbd 0x2fb463f85ab0791 0x8bc3a68d330de2)) (q (w 0x315c02144358452 0x417c441448d8462 0x22c051809302a2 0x9845958f4c8ab3) (w 0xeb43798c7e8b57 0x17ee4e789b88b5b 0x3ba41418b57087d 0x40c108460b85c6))))) (q (q (q (q (w 0x38dc120820a8c1b 0x112c22685008417 0x140426d84fe8c7b 0x19563d88bb68c93) (w 0x16f416e83ef13bd 0x1e745518ae1079e 0x9d2340cf571eba 0x2ac41e7884f0d9e)) (q (w 0x5e43ce8aa315c2 0x330234ac5d914ae 0x140c7bc46ad8232 0x1ace03c83928d63) (w 0x1b3e2898f6d1b4d 0x2d8a398c06518b5 0x1cc41f1806b00c6 0x4dc2c64731867a))) (q (q (w 0xe52399c4810a8e 0xcf46588f810b56 0x4144538b7b0566 0x290c2c647359f42) (w 0x1f6e60e89cc8f63 0xacc2d58ef31581 0xd94130833d16f6 0x854385873490a3)) (q (w 0x1cd619e838f0c9e 0x23e4461900b120d 0x1fb43f78a0f03a6 0x74c805879c90c3) (w 0x23c446789931342 0x1cd2430c861085e 0xcf41c78f7b0e62 0x8542278b968e6b)))) (q (q (q (w 0x236678a8a190422 0x2e5c7bd8d7119a1 0x1f6c398873511fe 0x214445347319ade) (w 0x1cd619e838f072a 0x394a398c7310e85 0x1acc1c647db845e 0x11cc67b8cda8d67)) (q (w 0x9141db86b290a3 0x24463298e02848b 0xdd66f0854306e9 0x32c248ec66915dd) (w 0x65c41c4935801e 0x28ce30d8a369073 0x2b9a28cc6230a31 0x2ea40234a378e8a))) (q (q (w 0x290e3a88fce808f 0x3bba523c74719c1 0x1d342384aa98c46 0x27d63a689f488e3) (w 0x255a229c01308a5 0x1d445f749578e8a 0x2b063a28d56956b 0x2362246c9cf0919)) (q (w 0x3ecc6e343998732 0x2b9e3a68d3291b3 0x3fea574caf11f09 0x3c3ba45dd8bba) (w 0x2a863a28aa08eeb 0x30fa586c00f1965 0x3afc5314b57939e 0x1dfe55d877e94c7)))))))) (q (q (q (q (q (q (q (w 0x2d0a55dc3c31b95 0x18846174b438392 0x2e6e7d98fc296fb 0x208211ac2351375) (w 0x273c21a4821889e 0x2476003891c886b 0x3d4a4ddc0131cf5 0x6ac58e4bef832e)) (q (w 0x1e460cb8790963b 0x9ba5a9c66b16a5 0xe445dd426f8e9e 0x303e1188d1e8723) (w 0x406a617cd5b13a5 0x8a455d442b8856 0x2e6e3108b9a9577 0x35e2026c04d1805))) (q (q (w 0x3c4dd4c338026 0x30fe30d8dfe9377 0xe423c8c0b70f21 0x1d4430543918902) (w 0x9e611682788c17 0x2552627c5a718bd 0x2adc0a849558cce 0x102c7794c5785d2)) (q (w 0x67c7b3440b881e 0x102e205873a9903 0x16340ca84870429 0x150c30d8c271ba2) (w 0x32ce51f8dc09963 0x12040038a3d11b1 0x32de7008dfb1c1a 0x31040328d430449)))) (q (q (q (w 0x331e2c183929987 0x42664c27b149d 0xe32424c8491d7a 0xecc58780e1167a) (w 0x7343a140e18ea2 0x279a0e6c7570ea2 0x1d5c0e681510652 0x3d540bc8c4c839b)) (q (w 0x1d0a194c4ef13a6 0xcbe3a881cd065e 0x3b421c6d03b12a9 0x199c54585ad0af6) (w 0xc4c07083b3071e 0x31fa2bdc1cd061a 0x273c2d4475786c6 0xecc58786670af6))) (q (q (w 0x1d5c0e6832f0ea2 0xecc186831301c2 0x273c1c640e1839a 0x2ea40708cdd0627) (w 0x80a070c3b3039a 0xca444841cd8c46 0x18c03388808653 0x4c67b8820865f)) (q (w 0x270c80c8992871b 0x1a3c37143b393b2 0x23c471589fc8af7 0x8922d4c99312ea) (w 0x4132347c13f026e 0x11940e947578de2 0xbcc4774a8b941e 0x2644695856485e7))))) (q (q (q (q (w 0x2ea64c989950acb 0xfbc19288570e55 0x2594282859100a6 0x27544e188b311ae) (w 0xc962478923134e 0xfbc46f87e511a9 0x18bc31683252006 0x2b84558882f1fce)) (q (w 0x3843ce8a0f185e 0x2c4c3648ba91eba 0xbce17983259eae 0x240c60386a30b2d) (w 0x38403b88f090af 0x75c42b89070bb6 0x23e430a88fb1186 0x1c6a03bc6230c36))) (q (q (w 0x2c9c37389030cce 0x333e47683f9073e 0x240c2818a5d0245 0x333c4788a430c5e) (w 0x215c48385db00ee 0x23ec461874103ae 0x228430d88f90c2a 0x1b9c73c4ccf8c46)) (q (w 0x58c0b7871b0ebe 0x10dc4808f410f4e 0x20bc4188a9d1562 0x1b242c78593199e) (w 0x215c48385db11fa 0x230c310874103ae 0x186c47c861511f6 0x333e03b86231142)))) (q (q (q (w 0x240c4788a5d0d7d 0x29763938d650d1a 0x1411b81210701 0xe5c19188190cc6) (w 0x1c7437185390aee 0x297437385510e36 0x5c429988ef1212 0x58c3d38c7102de)) (q (w 0x2a7455884a71066 0x20bc41889010fb2 0x333c7538437106e 0x215c483807711da) (w 0x23e447d88c30bb6 0x23cc47388f71142 0x186c31087410d92 0x160eb86150c46))) (q (q (w 0x14945c98fbd12d9 0xb94121860a80ef 0x223c0a88993060a 0x26404f80ef13ba) (w 0x47c7fb808b0146 0x269c459896514de 0x20dc3d2807713ae 0x3be316882f153a)) (q (w 0x264c1fc8bd713b5 0x5140d841218c36 0x22ec4cd83f906a6 0x484292816d1726) (w 0x186c36480ef01c2 0x20bc54e88370f32 0x3d2a077c0050c5a 0x418429982c106da)))))) (q (q (q (q (q (w 0x16ec603827d02a2 0x22c0518093112e 0x36fc292816d0c72 0x20bc54e88370f4a) (w 0x33dc52389da8243 0xf9421783970e3e 0x275c4ef899304fa 0x18843a080e10242)) (q (w 0x188c00281d70c36 0x48641b87f5153e 0x27747be850d1325 0x259413e811f07ca) (w 0x48403b89df1166 0x1fd40eb861b01de 0x20bc54e88370f4a 0x1eea03bc0050c5a))) (q (q (w 0x29bc15280a3013e 0x18fc4658edd0cf2 0x5dc29986df1f42 0xb7460d8c0902ea) (w 0x227c46b84a71066 0x186c03b88d111be 0x20fc54e88370f4a 0x188c002862d105e)) (q (w 0x46c2568fac80ef 0x5b45c985bd0042 0x22c446a88230dd6 0x272c4d189c3123e) (w 0x186c31086c900ee 0x20bc54e88370f4a 0x8631180050c5a 0xaf47958bfb10cd)))) (q (q (q (w 0x2cfc52a82e31632 0x199410982430526 0x14f437081c5143e 0x2e7c32285470afa) (w 0x186c75e81d70e82 0x1a1a03bca9f0c42 0x29ac17e86c31d6e 0x16ea077c699050e)) (q (w 0x3fd468b412191a6 0x412c52b414587da 0x384c35e416f87da 0x170434b80cd0d86) (w 0x22cc08f8964819b 0x6c603f81c682e3 0xa9648385c51fcd 0x27fc4ef80031315))) (q (q (w 0x12256c9d1120e 0x186c30a862105e6 0x1622179c6230852 0x14362438665006e) (w 0x2a7c29cc70d0b11 0x1546227844b01d2 0x1c7a29cc5390dbd 0x182e29c85710db6)) (q (w 0x197c6f98b910792 0x27e41d888670e82 0xd0419e81410aa2 0xc2c0fe46398c46) (w 0x1d0438781ff129a 0x337c5c884e68617 0x15dc2be86df0616 0x154453083c70c72))))) (q (q (q (q (w 0x1d040a083b110ce 0x27e430a86230c36 0x802185c341067a 0x29842a8c3c70e96) (w 0x11431180e91a1e 0xec443385a70c2a 0x3be42a840e993f2 0x20d443380450e82)) (q (w 0x188c36f80e90e1e 0xec44338b570682 0x1854185804513f2 0x29845c8855081d3) (w 0xec443380e9089e 0xc2c02289f90c46 0xc7c45a40e98c2a 0x25344ca430b91f6))) (q (q (w 0xb4c1cb839f05d2 0x1e843b4876b0702 0x28c08f830b0f3e 0x23ec4e28967116a) (w 0x1f2c6e682f68617 0x264c4cb87830842 0xe7c1cd83a116ee 0x1da44078381072e)) (q (w 0x1e7c3d082e90412 0x28c7c78f8d149e 0xbde08f829f0646 0x1d041c083970c15) (w 0x10340e3439b8646 0x250446a816900fe 0x1db453786eb03a2 0xbdc4e1839b0fae)))) (q (q (q (w 0x186c3108741023e 0xd0419e81d70c46 0xbde33282370cbe 0x232c1cdc07f01c9) (w 0x140c2848d611106 0x9cc68e8f7112da 0x203c16982d505d2 0x1e743d08ae10ed6)) (q (w 0xe721d0c96512c6 0x74c4658169081a 0x25942ac83a11b7e 0x186c31082f712c6) (w 0x199411b833d03ae 0xad467e83e085ef 0x33f40e3439d881a 0x227a1cec40d073a))) (q (q (w 0x21da1cec39d1b7e 0x373444f85030736 0x22ec2538d6109ea 0xb5417482731a3a) (w 0x2b843b5880f05a6 0x28c1ce879d0f42 0x75c17b88b31162 0x34140898e0d000e)) (q (w 0xc2c01b802d0682 0x8dc4fc824910ce 0x1140a884870cca 0xc8c19e80e9038a) (w 0x188430d86230c2a 0x121c32f81630e82 0x13b2074c62301d2 0x2b0c0428503099a))))))) (q (q (q (q (q (q (w 0xf94631868d0b72 0x176413a8727133a 0x16fc54e886b15c6 0x276c7248169094e) (w 0x11cc55f89cd13f6 0x325456b86670e1e 0x113c4fc81d70e82 0x15f432f86e10dce)) (q (w 0x188430d86e50a66 0x103c778873c8493 0xa2c68e42f78e82 0x9244f3430b9672) (w 0x2cf472486670616 0x15f432f866504ca 0x186c31080e90dca 0x3a64fc8d050c2a))) (q (q (w 0xbec15e852d09d9 0x37cc142805f18e6 0x6a63cb891b0352 0x221c44e8d83111d) (w 0x31344e64249910a 0x360c478430b82c6 0x119447c88ef120e 0xbec82382490616)) (q (w 0x19c55582e305d2 0x5e44bd430b8942 0x7ba1cdc8f71386 0x119447c8f37063a) (w 0x276a0f7d0470736 0x29c0f7816307fa 0x37cc185806f0116 0x99459e800700fa)))) (q (q (q (w 0x2b8a03ec6650cbe 0x28c4ed81210bb2 0x2b5c3338163139a 0x25f40b88cc883df) (w 0x11940f7430b93b2 0x8920f7c6671206 0x14cc0e28baf00fa 0x1c3c1c781a915ae)) (q (w 0x3254239857f0dc2 0x99459e86671a0a 0x15f433289f90cbe 0x3a4372844f0a8e) (w 0x186c311861503ae 0x7bc0a8407d8c42 0x15f432f853300fa 0x186c31180e90dca))) (q (q (w 0x3dcc196407d8c42 0x71c5af894113b6 0xb408985a90dfa 0x1140a8843f1c1a) (w 0xa1c15882b30422 0x136c27084bb04e6 0x1f426b90290942 0x2b5c29987411206)) (q (w 0x1b84387838f0352 0x341464a84730afe 0x197c1328b3d0cce 0x151c2be866513f2) (w 0x75c07486e5089e 0x188430d86230c2a 0x197c30a866713ce 0x25ea016c6e50afa))))) (q (q (q (q (w 0x1f64e189c5028a 0x276c4fd8003130d 0x1d042b8871e8007 0xd0c3328b710706) (w 0x3a4016857d0a8e 0x19943878cc68353 0x196c39141ef8cc2 0x197a196c7410aee)) (q (w 0xe0c196839d8a72 0xb436f81ef0712 0x2e847ae41ef8352 0x6a407643a19eae) (w 0x22c58982f287fb 0x186c5a584150843 0x35c16245398c2a 0xf4a06bc0c705b6))) (q (q (w 0x261c7ab8c2f1452 0x71c2818b13000a 0xb8c13982b509da 0x18540eb862301ae) (w 0x35e30d8621099a 0xb0c17181c70841 0xbe429c80d71222 0x75c30a861b0792)) (q (w 0x2bdc59640d784a6 0x240c4c38f57133a 0x71c0f88616858b 0x35c68782c5010a) (w 0x188c0eb861b0c42 0x347206bc39704a6 0x1a9453442c5850e 0x196c19682c501ae)))) (q (q (q (w 0x186c310874104a6 0x37427640d78aee 0x3a3c59980c70106 0x1884266862303ae) (w 0x18841ad40838c36 0x204a196c6230c36 0x273405184f70782 0xae476785031206)) (q (w 0x21415d81c70406 0x544067804f065a 0x18843a08083008a 0x20e31181d70c2a) (w 0x250453686811755 0x13c37e8b131f32 0x544067843f038e 0x9cc15882b3008a))) (q (q (w 0xb1425083d709c2 0x20c34484d71a3a 0x35c33086670e1e 0x219c239839d08ea) (w 0x3fc1fe83b1192a 0x240078f3b01f2 0x1b7c0f78fe11bbe 0x3a401683230352)) (q (w 0x186c310874113f2 0x34140eb86150c46 0x261c0b7899c805b 0x1b92027ca0313b6) (w 0x2fe2041c5470682 0x28c4e640cf84be 0x13e02789e681af 0x27f2074c6150399)))))) (q (q (q (q (q (w 0x277c4c589ff094e 0x244a0d4c9d1120e 0x249440d891702de 0x22c0538929154e) (w 0x7be3a089bc839b 0x25fa162c7411d75 0x23ec4e289e50652 0xcb603384cc8653)) (q (w 0xe763ce8ab107b1 0xbe416f82b3087d 0xec63a08045078a 0xf06004800f018d) (w 0xf5e47d841313a5 0x1a8453c84930a55 0xf6622586bf0d8a 0xff618e8c4d039d))) (q (q (w 0x129c1fe87850c5d 0x40ca209c9db07fb 0x104c4808e6718d2 0x279c82389cd0682) (w 0x28143228ef305f6 0x185430d86211c7a 0x102c3118ef308a2 0x1d040eb802d0db2)) (q (w 0xb2209c3e102d2 0x176470a44218c8a 0x240c0518a0313b6 0x188430d8623139a) (w 0x2ec226bc61513ce 0x199c2cc83c9061a 0x108426b8c0d18fe 0x5a4209804502a2)))) (q (q (q (w 0x3bcc228861507c2 0xb436c840b067a 0x2732209c74103ae 0x1db41b744d786de) (w 0x186c4da89da8aa3 0x27343118551108a 0x1140a888110c42 0xa2c14182b71afa)) (q (w 0x18fc30a841304e6 0xb419e8ef30c9e 0x1d0467480208827 0xf240028a010aa3) (w 0x156630d86151626 0x14b4276859b0e35 0xcc32c82150e96 0x1145a582df065a))) (q (q (w 0x193c22886210ab2 0xf541f2833d0682 0x186c16082bf1bae 0x1d040eb86d90816) (w 0x3bcc2098403081a 0x375c408802d0c2a 0x75c36c840b0582 0x104c201840d0e82)) (q (w 0xb4322802d1de6 0x25047cc8a6c857f 0x188c30a86028817 0x169c0e980048827) (w 0x19743738589073a 0x151c16f808b0dc6 0x3b7c1f282b91696 0xa0c79383dd042a))))) (q (q (q (q (w 0xbdc58981690826 0x186c156861503ae 0x3bcc15f8e490c46 0x2ec427342ad805a) (w 0xf7429780451afa 0x199c021843516ae 0x276a209c7412076 0x31a442089cd1dba)) (q (w 0x140c0e88cc10f3a 0x11cc2c484ed0232 0x1c7c33686d70de2 0x11440eb874109ce) (w 0x1884481864f0c7e 0x135a2acc6230c36 0x140c31888370f4a 0x15642c78cf709da))) (q (q (w 0xad402281510792 0x121c1398283056e 0x103465284cd07ba 0x188420982ad0472) (w 0x193c22886150c46 0xbdc30d8e4902d2 0x10840eb8ef3057e 0x15c43714239805a)) (q (w 0x7dc52042ad8e22 0x1c6c0d1853d0cda 0x185431188b90dc6 0x2e44724864f03ae) (w 0x188456184cd08a2 0xf7415a82b70c36 0x1d0455f82ad0806 0x198c50c8d628347)))) (q (q (q (w 0x2732209c6230b12 0x18bc417880b152e 0x13b458980050a06 0x11f42438473194a) (w 0x1bc4387841308ea 0x204415681a30dae 0x133415b82b51afa 0x5440228ac307ba)) (q (w 0x8e45c88abf0806 0x114430a86210e82 0xbdc30d8e490c9e 0x10840eb8ef3057e) (w 0x10c4f341a3805a 0x54405183d70a06 0x279a11cc9c511f6 0x5a4311823916ae))) (q (q (w 0x1854310861b1c92 0xafc0168ef30346 0xdfc4f241a38842 0xd6a11cc9d3138a) (w 0x20bc31785030086 0x8e405181d3141e 0x2f5c4e6435b9626 0x8e41ad89d10c6e)) (q (w 0x1140a880051136 0x35bc6528b130802 0x188c31081a301c2 0x186c72481690c2a) (w 0x75c77982bf05ee 0x27320d1c02d0842 0x27743ce8ae10542 0x151c2c489870232))))))))) (q (q (q (q (q (q (q (q (w 0x196432e820f03de 0x7f45388aab13da 0xbcc162808b055a 0x11443108539000a) (w 0xbe40d186230c9e 0x186c589802d1de6 0x196439142398c2a 0x1d042d383b1078a)) (q (w 0x3bcc11c82a18c2a 0x9cc4c14239805a 0x202c41f8dcd1dba 0x129c284862f105e) (w 0x23e479b831d10f6 0x3fac44242ad91ee 0xafe4418877112e 0x40cc5e081791309))) (q (q (w 0x171462642bf857e 0x17640e784a71d62 0x396217bc2bf18d2 0x47c66085030086) (w 0xe6c458888d0bb2 0xd6e17b896313a2 0x1fec0398fcb08ed 0x164c0d68ab90ef6)) (q (w 0x18c425584a50bbe 0x20bc6e684f70c5e 0x1e84507877d101e 0x22cc7fb85090126) (w 0x270c4ef8965111e 0xd6c4d389d513b2 0x7cc156835b853e 0x188411c81ab03ee)))) (q (q (q (w 0x68c31f86150c36 0x3bcc17c80e10c46 0x140c0214239805a 0xbe60fb89e70652) (w 0xbe458982a1185d 0x1884322823912fe 0x188c0168ef30c2a 0x8e60d1861b01c2)) (q (w 0x9ec3ce88411db9 0x27144bf89e51796 0xc3440842a193a6 0x19ec76e868d139a) (w 0x47c5a142f984f6 0xdfe47b89631162 0x314c0bd848f0ebd 0x3d04753906b0c5e))) (q (q (w 0x402447e8907063a 0x1e944148a9106fe 0x38417c8847108a 0x7dc17b417b8542) (w 0x23bc4bd80891662 0x7dc192408981c2 0x272c63480a3057e 0x1b24044817b1202)) (q (w 0x22615080e10852 0x2c7419281f706b5 0x23e44ef897d0146 0xa8404489d91386) (w 0x22607084290c7e 0x5ee02281510c8a 0x188c30d86210472 0x68c0168ef30c2a))))) (q (q (q (q (w 0xf040fc82f28473 0x2c4c31186210116 0x25fa0fcc6150c36 0x163c0b28021185e) (w 0x29c4162865d0b12 0x188432281f91696 0x1b64779864f0c46 0xd0c07f802d0dba)) (q (w 0x2c4c11c80e10346 0x18840bd86150c36 0x3bcc30a86230c36 0x222010c1a3005a) (w 0xb8c26381510d0e 0x10ec15a82c3010a 0x71c15d83c103e6 0x3e4010841503ee))) (q (q (w 0x8e41a1800f0206 0x188c30d86210e82 0xb477981d70c2a 0x1622010c0e10346) (w 0x105c13e408582b6 0xb477981d70042 0x9f41608c068043 0x75c0168ef30113)) (q (w 0x274403e899082b7 0x24c027407d91ee 0x1f603e90470492 0x264c4cd817907f9) (w 0xff44ff417b92ea 0x279a0f9c9df0b8a 0xbf417d890300fa 0xab447d407d85d2)))) (q (q (q (w 0x8e640889da83f3 0x9264bd87011321 0xab65e0885f07f9 0x5ec15687011309) (w 0x176431788310492 0x7cc4e8417b8472 0x279a0bdc3af02f6 0x5ec19481f39192)) (q (w 0x9cc3f0417b83f2 0x7cc1eb808b05c6 0x265425383ed02f2 0x27144f5897f13ca) (w 0x7c416e41f393a6 0x266a156cc3d094e 0x92415689850e02 0x18bc4178831153a))) (q (q (w 0x2a7415282390bb2 0x14a11cc62f105e 0x27ec4708b9906fa 0x25bc4db89ef1266) (w 0xde468942ad930e 0x23543f7879d176e 0x258c4bd89910492 0x1b0c4ed8a03055a)) (q (w 0x5ec0f982390a06 0x240a11ccb1300fa 0x7c411c8249886a 0x5ee03e863f02f6) (w 0x151c09485a70b11 0x3a3c127865d039a 0x188430d862302f6 0x73630a80450e82)))))) (q (q (q (q (q (w 0x2b84558872d0549 0x2eb45988af70f3a 0x1c8a11ccb131752 0x8e40e3815f02c2) (w 0x7340fc83c118e6 0x3a3c17186590116 0x5ec34689110586 0x18fc22881d70e82)) (q (w 0x84022815b00fa 0x18540168ef30346 0x57e310861b0c46 0x2a1438d86d70109) (w 0x197401687410b4e 0x57c15982df0cb2 0x186c310815b00fa 0x188c0d1802d1de6))) (q (q (w 0x21630a80450042 0x2120adc04f1205 0x3a2042c02d0c8a 0x13a074c0850042) (w 0x2f620afc0dd0d8a 0x23bc47888a1073e 0x57c4768907063a 0x244474782e30cb2)) (q (w 0x185431187410d1a 0x186c04280210346 0x3a40168ef305f6 0x1b0c06e8da082bf) (w 0x57c0ad82fb0d7e 0x68c30a86230e82 0xb40748ef30042 0xfb47ec415f8c36)))) (q (q (q (w 0x25ec4c888b102f7 0x211a0e6c9630736 0x230476e811f10c6 0x277c4b9898b13fe) (w 0x17645cc41f993a2 0x22f44ed89fb023e 0x7e40e6898712de 0xadc0f7890303e6)) (q (w 0xb94171865904e6 0x188c3a0815f0116 0x214010863f0c2a 0x3bcc17d86450346) (w 0xb4310861b01d2 0x7ce4f181f882bf 0x7340518435009d 0x92431f864503e6))) (q (q (w 0x1884074815f02a2 0x68c0168ef30c36 0x188c30a8021010a 0xb477981d70112) (w 0x3cdc13d8edc810b 0x3a647b88f911de 0x240a0afc1d70111 0x23bc47882399296)) (q (w 0x92647d8907063a 0x35c152cadd02a1 0x5140b782e90116 0x1f920a2c94b13b6) (w 0x5e4126807d1f8e 0x264c4c8899b02a2 0x29da0a2c145070a 0x39fc13981e1072e))))) (q (q (q (q (w 0x93403e8be305be 0x1854311861b0c42 0x2b9c2cc8bec855b 0x5441d980030567) (w 0x270c4c983ed055a 0x188436481450bb2 0xdc430a86230c36 0x261c15988848007)) (q (w 0x25f44bd89850a52 0x114430d86210006 0x204450140038c8a 0x12b40a88fa500fa) (w 0x186c31086c90006 0x19141b886230c2a 0x13e06b804e8007 0x188c30a80030491))) (q (q (w 0x1f476640038c36 0xfb40a8829b049a 0x25fc4ca82a102f2 0x92400189d313d6) (w 0x186c310815f0c8a 0x214311863f0c2a 0xb477981a30042 0x862cc8b8a8007)) (q (w 0x23ea03ecd1312f9 0x13c48140859f16 0x22c7678940828b 0x1fb441f80e91516) (w 0x13941f2841f085e 0x5144d887370e76 0x15bc0df841e81d3 0x3a471f83d90e76)))) (q (q (q (w 0x9ac44d86630aee 0x82c0a8839704da 0x2de41c986d90dba 0x18843a080cf072a) (w 0x193c31f81d70c36 0xb421082470452 0xa7431186150006 0x13a074c0030e82)) (q (w 0x19bc3318577146e 0x188430d86150006 0x128a027c6231206 0x98c4818fd50146) (w 0x2734027826104be 0x188c21080e90006 0x15dc391404f8c42 0x1d0433781458e7e))) (q (q (w 0x5440d1ce9302bf 0x13e2108003009e 0x185402781a30089 0x264a027c4210006) (w 0x21820d1c8f10aca 0x405c0d1816918c6 0x28dc1cb861b0c42 0x1dcc04586230cde)) (q (w 0x13c327824302be 0x1cfc2bb8b8d0db2 0xb43a080030842 0x202c27b89cc8347) (w 0x2672124c7ed0417 0x140c124826b885e 0x1f4404083e509da 0xe5c23a81d70346))))))) (q (q (q (q (q (q (w 0x84228847d08e6 0x1aac30d832d0116 0x1cfc2bb8229146e 0x99c5f180c70e82) (w 0x193c0af87730c42 0x19bc78e8623009e 0xb421080030486 0x3b746ae84f88103)) (q (w 0x274c4e289e51eaa 0x1dcc139808b0102 0x1cfc0af84751ca2 0x185430d86210486) (w 0x1084001864f0c7e 0x21ba040c04f005a 0xb241f283810646 0x1da43f68edd1efa))) (q (q (w 0x1e743cf8a0f1082 0xdbc08f8d7f073e 0x276c4fd88bd12de 0x18fc30d899d1206) (w 0xb421080030452 0x2040228151009e 0x2734311861501d2 0x17644e8404f8c42)) (q (w 0x35e06b890281d3 0x18840408151009e 0x15dc024404f8c46 0x38fc133825f0cc6) (w 0x2c42040c66b0e82 0x9e44fa8aa116a6 0x13c0eb87410042 0x204016800308a2)))) (q (q (q (w 0x860018421009e 0xb42288abb0005 0x8ec010404f8042 0x3a2c7e440818006) (w 0x33c20d1c2ff0452 0xc3a0866f0dde 0xabc185423b8042 0xf94212886d03ee)) (q (w 0x198c11b825f087e 0x1c742c785770dce 0x7cc3378f870786 0x54415080e10452) (w 0x186c31186150e82 0x13c31f89030c42 0xb400181a30102 0x20611d80210c46))) (q (q (w 0x329c1ce83a713bd 0x21bc1f284051626 0x57c37386d902a2 0x3e1c1e1871d0b1e) (w 0x279c11487410cde 0x84027823b0102 0x186c30a802d0006 0x13c31189030c42)) (q (w 0x860458a6e8007 0xe01686450005 0x1d045fd874912ad 0x279a016c00303ae) (w 0x1bcc37185712046 0x1c72027c6150006 0x1bcc027835d068a 0x13e00186150e82))))) (q (q (q (q (w 0x2e4c44e81f711c9 0x23042e2811f176a 0x163c2b885a71212 0x241c4ef897313a2) (w 0x186c310802d1486 0x20602780030c46 0xc6a0afc6f30005 0x1456a81f70cce)) (q (w 0x10fc55a822f0456 0x1d04521857106da 0x68e0018623077a 0x15440fb82bf1399) (w 0x24242ec8c7f173e 0x57c1de8a430ae2 0xc310804f0102 0x31fc4ed40818346))) (q (q (w 0x186c0af83bd0102 0xeec3d140818006 0x206001815f0102 0x57e00185471a81) (w 0x1bcc00183bf0f45 0x72c0b841a38006 0x283c54e89dd175a 0xd9421780f30fda)) (q (w 0x14cc2b8871f072e 0x1431187410dc6 0xc379815f0346 0x185430d802d1626) (w 0x15442b88b9e8397 0x1d040e5835d0e3e 0xc37981a3009e 0x185430d802d1626)))) (q (q (q (w 0x23341fc898a8397 0xcdc07941f395ee 0x186c0e583e503e6 0x1bcc0af802d0c46) (w 0x163c5f540f38006 0x47c2348b930a66 0x264c45688cf1342 0xb407986f312ba)) (q (w 0x186c3a081a3000a 0x16040804f0006 0x56a016c6f71b79 0xd741b180f398fe) (w 0xb419b80810146 0x1d040eb8003000a 0x56e30d86230c2a 0x38c35584ed1bcd))) (q (q (w 0x71c229891b0612 0x186c31082f700ea 0xb40278233045e 0xcdc3a081d7000a) (w 0xce41af835d06c2 0x5440018363153e 0xe0203ac62302b6 0x277c4be839f0fa6)) (q (w 0x25944c988b302e2 0x89c1278b3282bf 0x3cc045815f00ea 0x1401686150c36) (w 0xcdc191874103ae 0x1dc54f833906ba 0x188c040815b02a2 0xd8c3d1800306c6)))))) (q (q (q (q (q (w 0x25220afc00306ba 0x185430d80f300ea 0x1d040eb8005005a 0x57c11b835d066e) (w 0x2040ad815100ee 0x1e8c00183630c46 0x1d6001835d06c6 0x8dc03a904513b5)) (q (w 0xc1ae861b02be 0x27443d181cc80eb 0x204311861b0c42 0x1d040eb8005005a) (w 0xc1ae833706c6 0x58c38e407580ea 0x188c1b1835d00ea 0x23ba03ac7410006))) (q (q (w 0x1de18e89070472 0x14cc42184371201 0x9cc6da89090c7e 0xc7403b840907ba) (w 0x1de47b88f911e2 0x27ea074c0e91385 0x266c4b682e916b2 0x20ac0a882911ae6)) (q (w 0x16ec421808b0146 0x3ce31f82730242 0x22c20add02313b5 0x3cc415896318c2) (w 0x36d4119815b0b76 0x56a079c9090a66 0xf740798ae30bb2 0xefc54f83df02d2)))) (q (q (q (w 0x15c4379871b0e3e 0xf7c6da8909194a 0xb403a80770812 0x204002874103ae) (w 0x188c30a8003009e 0x692079c6210c36 0x57e42785b7094e 0x22f20b1d023130d)) (q (w 0x408c81c83bf023e 0x58c50a871f0e36 0x1d040af882b0f4a 0x7347cf871e82bf) (w 0x14cc2b8815f13a2 0x1dc11786e10dc6 0x1d040eb802d00ea 0xc0278081000a))) (q (q (w 0x188430d86230c2a 0x57e00186f301e6 0x277c4be894b13b5 0x13c30d815f1326) (w 0xc002802d0102 0x57e079874103ae 0x1bcc371857102b5 0x56e30d800300ea)) (q (w 0x19640a88b4103f1 0x1c6c04580a3077e 0x14cc2b881a90e3e 0x1b84371863f0c8a) (w 0x3a40ad85d90de6 0x188403b80f302be 0x20402786150c36 0xc002802d0c46))))) (q (q (q (q (w 0x1603a874103ae 0x143a085711649 0xc0028c190006 0x161818c388007) (w 0x13e34189110d15 0x174c2ec862b1341 0x19145ff804e80eb 0x206181902680ef)) (q (w 0x3882079c69708e1 0x1b920adc6f3180a 0x172c6ee80fd042a 0x150c5f484c30b0e) (w 0x31aa0afc0031466 0x141c7d441638526 0x1d820b8c62d0c62 0x96c39683550556))) (q (q (w 0xaa20d1c431085e 0x1a8448541a5891e 0x28320d4c60508e6 0x9cc76e41cb8606) (w 0x75e0018732839b 0x157c0d38f6d12f1 0x23320d3c481186e 0x3d5c4be816d1ed6)) (q (w 0x8e64b8868683f3 0x264211dc6ef1719 0x2602121c8d507d6 0x542124c08b0146) (w 0xe7c4c94279849a 0x7341f0429d9166 0x13fc0338b7c839b 0x4b2150ca3912f2)))) (q (q (q (w 0xda449b412d8772 0x18bc0d2862c8553 0x1fb44178431085e 0xfac3ce8a0f0f2a) (w 0xabe5b0804a855b 0xace40884e50245 0x8ec7cb83650369 0x6d63a2827d1456)) (q (w 0x33211dc0031951 0x9ec3ef40cd9942 0xafe381895c8577 0x3b72161c28b0b55) (w 0x2b8442085b70da2 0x1e344c887c1094e 0x2c344d08e6f05aa 0x544161899b0c8e))) (q (q (w 0xd2c694823705b6 0x266413980650422 0xafc6af808b131e 0x188c0ed85b10d92) (w 0xb161c183e2857f 0x4074633859f1329 0x188c4c984a70f1a 0xc4c4ce42c99336)) (q (w 0xb141648bef0572 0x2664114834d1342 0xcc48b813d0116 0x221c72281511592) (w 0xb163e78f010156 0x26641f183831e5d 0xb1616282dd827a 0x245c4d083b70fe1)))))))) (q (q (q (q (q (q (w 0x188c4cc8d5f0592 0x39140a8808b027a 0xb2605588871592 0x2d41dc85950409) (w 0xe4c05582c9076e 0x1f3c4cc82c51a4e 0x245a162c13d0e6a 0x39743438d4300ce)) (q (w 0xa2c1f080b50582 0xe4a164c9991dea 0x188c164813d076e 0x349c0558393072a) (w 0x3bd2164c7cf027a 0xf840338b17076e 0x264c6af82bf122e 0x349c1ca83930592))) (q (q (w 0x267c31187cf1332 0x368a164c13d0e6a 0x19403382dd162a 0xf8a16ec2c90f9e) (w 0x245c1a5833b0586 0x2664164803305ba 0x17dc0e340338f9e 0x39742ae811310a2)) (q (w 0x330c6428ec502ca 0xf5415a80ab122e 0x21fc620833b0662 0x19415f89931caa) (w 0x1cd44cf8033058a 0x263c4cc813d0f9e 0x150c64240338c46 0x2240da41138c36)))) (q (q (q (w 0x204412f8f608113 0x14dc7dc41b59c2e 0x20cc2db802300ae 0x202c54e8e6509e6) (w 0x13046d24023894e 0x197a02bcb7d0902 0x2f5423942b58e26 0x24412c42bf9b3e)) (q (w 0x1c5435942c385de 0xb262598b22858b 0x944269813f1d41 0xe446fb42dd890a) (w 0x1c31088ff197a 0xb7616e8d4504a2 0xbce6898a111429 0x1d6a17bc0091d55))) (q (q (w 0x1c51a42f98062 0x158425a8da685ff 0x1d3458785851042 0xb7a185c6210026) (w 0x92e125828305fa 0x1d0470d871710b1 0xc6e05b81508627 0x2daa192c74d11c1)) (q (w 0x36643c8422b8456 0xca614780071072 0x3614397806b07c1 0x151c3d8432d94aa) (w 0x389434243318e82 0x6540cd8de4866f 0x33ba19ccdd11962 0x16046ef43458166))))) (q (q (q (q (w 0xa3c6cb435b9be6 0x1d0a1afce950f22 0x1c0c00d83618006 0x1d0c3848b9e86c7) (w 0x140c5fa827086db 0xe063a2900c86ff 0xe1600d80031801 0x385a1b1c74d06c5)) (q (w 0x6a1c8cb3d1de6 0x1aec16c423b8476 0xb6624089591bf6 0x29d21cec3ed128d) (w 0xe7450a837d06f2 0x1924239437d87da 0x19cc69e8722874f 0xfb47be43af8e9a))) (q (q (w 0x1b842a38d3e8763 0x3a421d9c6ef01da 0x4d45dd43bb8982 0x9ec76e89cc8787) (w 0x272c04a8896878b 0xd8207bc0f7078a 0xf1600d83618ea2 0x5cc44f43d58e06)) (q (w 0xdcc14e839f079e 0x20dc3fa876f085e 0x2c4c4ce862d15ee 0x163c1c0829d86c6) (w 0xf661ea85a70b3e 0x2e410a85470785 0xf0e3278a3d017e 0x4ec09a81990429)))) (q (q (q (w 0xc2a18339172a 0x34fc78541998c9e 0x1c2480643438686 0x60c1a185750dc6) (w 0x4d409d821500f6 0x33dc0cc83d90096 0x16641e184510c9e 0xdc41e587030036)) (q (w 0x296c1bb8f9a80f7 0x1f1c41f80f71a06 0x18c441b882f0fea 0xd8c1e582711f32) (w 0x20fc33d89fa81ef 0x18c4603882f0d1a 0x5440ef827101ee 0xd8c0018183159a))) (q (q (w 0x18fc1ea859f0b1e 0x66402583d90c8a 0xf0c228864f19ee 0x1c0c00d83710b32) (w 0x1c4c300437780f6 0x3da200d00d07fb 0x10040a880f783be 0x167c2c782150702)) (q (w 0xddc1ec863f07aa 0x66432285990786 0x6c228864f19ee 0x3da200c3710e06) (w 0x18fc1ea859f0b1e 0x33dc0cc83d90c8a 0x16641e184510c9e 0x3de381801b06e2)))))) (q (q (w 0x18c441b87f504d5 0xf941cb81df04e2 0xd8c07b827d18ee 0x12c1ea859f0b1e) (w 0x193c67b819907b2 0x195c2cc83c308a2 0x1ec20085470b1a 0x1c0c00d83710006)) (w 0x1ef 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1990879),(2,8892357563211104788655),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,1982578),(16,1288108112200589337),(17,68623728024447678939348061541171216418),(18,1022662088029662530512739385375),(21,128450951049373550557331463),(22,9445872510050443370653),(25,7084391998050771615808),(33,16174940333),(34,123160269013145),(35,139104395919438),(36,16175005880),(37,133605495619790),(38,1094477526070558889),(39,1058470170803470504),(41,2535548817783202240660741470543901),(42,1004403328727646255),(43,71032583229619523040960646),(44,14497210518),(45,747804641768571413518958575622),(56,29319698112935438443733009),(58,604187585622731814663048880192),(59,9445827469655854891188),(60,102816619585687),(61,68614546866213555999825975),(62,96722109187324727548977208),(64,1153054009718071465),(65,133605830910099),(66,8265069173412978876431),(67,134154915397662),(68,139104530170072),(71,7158178969948368552070),(77,63140865388218089759925032312006836290),(85,824246152782291087),(86,6899906537418346700947),(87,34458075451054643522895906),(90,68916852234211894783967389),(101,9298240006267967332491),(102,633898146565743141773297426612),(103,100617193595030),(107,1080977170870165519),(108,1089984920418369675),(109,77380550618754950318416011),(112,1581239),(116,9298140911124588765262),(118,139104530219218),(119,77380144844445568210428077),(120,73450656103665879947215002),(121,1085496716772876457),(122,127242468005662085500534803),(123,68614546866183866635706415),(125,954879131560116373),(131,116010826260627),(133,2072783),(134,85837127803408787347546131),(136,176482018385934),(137,133605360787591),(138,129357461045743320324849679),(144,3394610782210705539086),(145,16174940336),(147,139104395444254),(150,12282175623),(156,7158165463546727645322),(162,9445777923460736344233),(164,1072082975572320985181528924174),(168,1425454),(170,1049463522311200918),(171,6161505285384316510222),(172,15369781414),(173,1153055111042056373),(174,1288112510515535901),(175,8966176086696251818178),(177,594282250333222840224126910603),(179,8929075414271926919334),(183,601676641603635984366515249166),(184,1010265462141132823407404638274),(189,37781330205429360616488985),(190,1004402778501988382),(196,1080966725443477638),(204,8966140057348537237663),(209,7870515857365382719099762832277538),(210,3166841946426044148030950735741819418986127386),(211,564568668182836511250916589707),(212,626470506071704371203474423965),(214,123314123386405014953541657),(216,66497856833785376934101137),(218,1085497267736461486),(220,11807051246234491912240),(221,96722736412686121257410616),(222,8670992132375961755799),(226,15168036999),(229,8892204443023065866409),(230,896325414855913103338613989455),(231,9298140877039728304144),(235,133604555808915),(236,85222285762590),(240,58639654561377445085495434),(247,8892375601248845799566),(249,1135009371148263485),(250,264946674421302480245042307086),(252,8043618172539943247899),(253,4462605538603796465946735408185484),(261,15238091582049725497358),(263,873790146729820294),(264,873792345753075846),(265,873796743799586950),(266,124804368777350),(272,14905419600110310195234),(273,873791246241448070),(274,873793445264703622),(275,873797843311214726),(277,1080969475833340048),(282,8412526041763293757582),(284,71335294322393143039049866),(285,16980516978),(286,1324087980348211239),(287,1324087979945549830),(289,7600923335263932358715),(290,102816619503751),(292,792726998207422479),(293,8892172917275381571719),(297,819750800968704134),(299,131953946189999),(300,8782530966338704686193726175043598),(302,1139543208487010334),(311,16376406200),(312,1080987069696835665),(314,14020088509750865256508),(315,17780452848009533727295386665674227718),(316,12282290222),(318,139104530170044),(319,10994520702001000833034),(320,10994736881380184383498),(331,71335294236807155785498762),(332,810742502202146832),(333,55314813283370765346365466),(334,41875225666775959294480940112483409975),(336,8191327260609655390402),(338,100617126264878),(340,1153060607593226421),(342,47688082829932397457944366957449158682),(343,1094496219311980698),(345,16174915760),(346,141302412550342),(349,37782879758955350617096239),(351,8966176091094164013250),(353,1072086299601892661338254336017),(354,1157553209889710246),(356,71032730763038616022532234),(357,11807051246232075247672),(358,1581215),(364,8892348579103473320113),(366,13893034119),(368,1022629754908754593174719422478),(377,37782289463144991978414102),(379,8929061901823173116039),(380,999913480378310791),(383,8634008573885799587975),(389,74055598754930897209196683),(392,68915671624570731549229206),(393,141303553122451),(395,37782289463144991978414094),(397,87420772114478),(398,9298167939323516395550),(399,10551893424772149927961),(402,17248256028),(403,139104530292918),(404,8412557566959812698140),(406,77682819057245136126034059),(407,68916963058805820781355147),(408,1157558707179143315),(411,9298240006267967348906),(412,8966144560946620915862),(417,544749839051600474697813344396),(418,1026934525165486225),(419,1089973376486105234),(421,102816686727315),(422,76472970648196653763477643),(423,27808651491859996669722653),(424,139104395919573),(425,4612122915974116999197),(426,14020966716625669070901),(428,63140865383266934065693321275441217602),(429,601707170264511586369126154374),(431,4624869766891562727773359695814790),(432,1990849),(433,1974327),(438,1094503916967239890),(439,86447051359343370377486383),(442,8966117539348588322966),(443,68614546866206958930059319),(446,37782289463144991911305242),(447,1080984870673580113),(448,2072735),(450,1843314),(453,828762947891413043),(454,8892357580255212798091),(456,1085492866602860712),(460,8965964399369407094918),(461,8043708259925788049435),(462,10588994084000791715866),(464,65892212823396703455666190),(467,564567761119473859613364338830),(468,6419822762708114333722),(471,132505648365737),(472,11806479192865622122521),(473,9335147000263983186102),(474,139102717927605),(477,623994324019910607679446466694),(480,927828394523099279),(481,8966140056249495576735),(482,1581170),(483,8412557569709195894923),(486,8929061901823307538601),(490,1581111),(491,4746638510286148668743993016926222),(493,130872972157190267312922638),(504,72846045714492014896480400),(507,510087820219908679208912601166),(509,117270416639030957860732957),(510,141301808226439),(512,68614546866210807220756535),(517,4868288394206855639594279035461658),(529,633901773675279393490155708573),(533,284361177655804617240852458975203837999482091549876258),(534,73148572375853143183253654),(539,129204831371294),(554,1288059732078313497),(556,1139539912234213546),(559,14794739153262386675778),(562,1080983769818849307),(571,179225227747334),(581,2914918868504595914774),(582,133606837854381),(584,1139543212648267957),(587,133606300934298),(588,8855446081008154804368),(590,12322780866295170981919),(591,981883686357368922),(599,12175328513094859710474),(610,1053962173398221003),(612,1053955576194228362),(613,70730351783723065270190218),(617,17181663439),(618,9445737369073656053911),(619,86447051467442955977162799),(627,77379812717469553256628376),(638,68916963067817418620002446),(645,120410416005267),(646,124259311173767),(648,8191340764260302307484),(649,8892357580805304344770),(650,8412647653798115942534),(651,932356186829086879),(652,133605159592083),(654,1085491219147604166),(656,8892357587952331268290),(658,104576031414278396255133725),(660,37782879903088132489469969),(662,1080987069898670224),(663,1008923428546789520),(664,199027308986435),(666,1139533313754980521),(671,1067475172176052429),(677,1089990970819895442),(678,1058466323519627465),(681,1771099123350428106766),(683,9335079425928473149594),(685,37782510941179011878084630),(701,9003105598140916899991),(715,1139543208419901470),(717,1026940025743884441),(718,12215115830),(720,1153054011597332646),(722,100617126535338),(726,133606837510325),(727,120410415939723),(736,129207784546474),(739,549711876443407409131537268882),(743,8670960626972128403595),(750,37782879876059936313393181),(754,194073399123990),(757,8412728729038447386818),(760,9335079443522806939842),(765,195),(766,842269349196906635),(767,12765709902292852555850),(768,15570690183),(769,8265145753303577247900),(770,9335079443521531822237),(774,7158142938951252525190),(775,8191286722711960797323),(783,990912328639144095),(789,1139544862318485724),(793,1085463728604979342),(798,122059683815566),(800,23757406307),(801,23757471843),(803,16242262243),(804,999912930488664206),(810,4611951758295274070038),(820,8191291231262276198539),(826,131953476337832),(829,13355929156955920621615),(839,873798944634888330),(841,1445724207648178268),(842,309519770017737200168606097422),(847,1058458625931436205),(852,1562817794536857656),(853,1135039063399415980),(854,5571353610007043366938),(855,101167352160403),(856,7711175922004307189774),(857,102816686727334),(867,9335147001365508333762),(871,596756015898580572025122209931),(885,10551947467966604615705),(886,1675407238955171892),(890,139104530219221),(895,76473598022154291630325941),(898,26106282038),(899,16175169744),(920,1094496767792570446),(922,1094477526070411414),(927,13288988841),(939,9445827459210293166279),(940,14351864145614343323654),(942,14499438098204019736582),(944,14315123789751604543522),(945,14942159955973048975366),(946,15089733908562725388294),(947,15089887040847405711394),(949,3481903),(950,3514655),(951,3547451),(952,77681232218344158275428366),(954,70730351788226114403623059),(955,12282282137),(956,76171182131347188388020378),(957,3350797),(958,3481873),(959,77380587570801988662214844),(960,3547409),(963,3350805),(964,7084373966059203543104),(965,3449113),(967,57491443542417847953778846112267059206),(969,3318043),(970,3416349),(972,3547421),(973,37782916774041236120223758),(978,3547423),(980,14499591248083033849922),(981,1878051628255952970),(982,100617260703894),(983,3579082724901046591502),(985,3186983),(987,3350823),(988,3186987),(990,3350827),(991,2398346971951317467150),(993,810742502202212376),(995,3547439),(996,247603725700719154157431570448),(998,3350833),(999,100615985512590),(1000,73449401725068867697614982),(1002,157786428899408),(1005,9335142475223409205418),(1006,3383611),(1009,129361814882671981649944602),(1011,2515266397298923014271456770277404),(1012,3350845),(1013,80273610948675),(1018,3547457),(1019,3187043),(1020,12987588811659330461784),(1021,3187015),(1022,3318091),(1023,14942313105852063088706),(1024,15052993570294320398402),(1025,1058456975657246874),(1026,101167352062102),(1027,224305204486150),(1028,80273610948709),(1029,3383631),(1031,3481935),(1032,16175169712),(1035,34458075586179676921987090),(1037,711649014735487006),(1038,8892389116998751461521),(1039,30226429389155004641198104),(1040,8892357583004461793464),(1041,86445796872658863465807886),(1042,3394610782212584628246),(1044,3514715),(1046,124258102993071),(1049,12765628834750780792858),(1050,131951194357894),(1055,3383659),(1056,3416427),(1057,32342381650910976496230442),(1060,8670951612624034693288),(1061,32947139636544433371283490),(1062,1139533315029967005),(1063,12765561280206010277919),(1065,3416435),(1068,1094496769738727571),(1069,225),(1070,564557182022306435738145906703),(1074,14496817287),(1075,1026919683100868776),(1076,1441187618846343197),(1082,999913480378237063),(1088,68916963058805820916039834),(1097,9335056922773676286121),(1098,1004401684494221390),(1101,8265145753304180457519),(1106,684627416971264024),(1107,1094478076094898330),(1119,8855446076609772716209),(1123,1135040163179331795),(1132,999917877820973194),(1134,810742502202245148),(1137,864778549764112448),(1140,133605831188693),(1141,86446239720610822038478870),(1151,124806851911818),(1154,623979815212848661163731550350),(1156,133604757168309),(1157,1139543212715376828),(1159,819735405792378934),(1160,130304208887976),(1161,837749804301860922),(1162,13893189713),(1163,864771402066083904),(1166,67103057766500568564744331),(1168,927821796849270862),(1171,127558315458711),(1172,1008886590141939808),(1173,2914918868503522131982),(1174,122060556427459),(1176,70730351783723615630491846),(1178,134156727279763),(1180,1292583126337929242),(1182,7158165463545855164550),(1184,927828394320977935),(1189,8891893646813913686075),(1191,8892127875780407705616),(1192,1945599024791339022),(1193,940939013525403965817992208413),(1194,9298244487324787671212),(1195,139102986633397),(1196,15571108047),(1212,13960339658),(1220,1360182748199043086),(1245,1094495117786865803),(1252,118761148833927),(1255,1974467),(1264,71334740848004539675189388),(1268,344403642825109286951706419834679028080654),(1270,96768768483463),(1273,1139543211641249949),(1274,139104395919529),(1278,3357676757270472679438),(1282,8892204445222357557421),(1283,133605361385670),(1284,1026942225639678146),(1285,8670969634171181932686),(1287,3383583),(1289,594278926414552331282430550159),(1290,1288079525166702614),(1291,6420237140058287759494),(1293,157784281120816),(1294,8264979067335235330075),(1295,133606435258566),(1296,3383599),(1297,194065882890262),(1298,8670969627573507727499),(1299,3579064711049407315982),(1302,72538648572195291275821096),(1303,3579064711049407315990),(1304,1058466873409683663),(1305,133605428519114),(1307,139104530268376),(1308,118761216139399),(1309,1026940026280878283),(1310,1026940026280861838),(1311,8412670175645416308881),(1313,133605159870645),(1314,133606502392010),(1316,1058448728514699406),(1317,873798944836411561),(1318,1080983767806124125),(1320,1080969474154668091),(1321,737839769391406242160554893322),(1322,133606502391978),(1323,1288079525166702606),(1324,131952738099254),(1327,1080943080708104207),(1328,8965991420966902775942),(1329,9445818454760085799088),(1330,109962371203209),(1331,8412715218238961229974),(1335,1288059732078305294),(1337,1153060609203740843),(1339,6604497364079528575018),(1340,8892357580805304238225),(1341,1414228693312036890),(1342,1771099121151404851214),(1343,127558516924591),(1344,132506319249583),(1345,1017919073197408302),(1347,139104530088114),(1348,2398346971950243561486),(1350,4612208495364301094992),(1351,7600900817820719300686),(1352,3514721),(1353,1026934525165486219),(1354,176478126571600),(1356,235859270705244),(1357,58639839069355527435075730),(1358,3383643),(1361,3416379),(1362,132502896591017),(1364,986388934379659398),(1366,100617260753046),(1367,626466576841461225469628711106),(1368,3416445),(1369,972891331985793162),(1371,932341891634380959),(1372,14315123807345938333762),(1374,2097377),(1376,139102717935797),(1377,103366643826827),(1378,842270997189091467),(1379,9298140884736309698590),(1381,8191178609932020826246),(1383,8191196638075298168971),(1384,14899765398),(1385,932341340804694166),(1388,2398346971951317434382),(1389,17181712591),(1391,2892111),(1392,3416411),(1393,16913342588),(1394,157792602693688),(1395,1085484071449370769),(1396,8634076146574324023435),(1397,2951834874649078087694),(1398,132504440135849),(1399,549708249223172657682385600646),(1400,990912328639307915),(1401,127556637876399),(1402,100617059385486),(1403,1134992872366907451),(1404,139102717911193),(1405,1597606),(1406,2398328957551734079502),(1407,1058470170803527819),(1408,8265123215508995563547),(1409,16309330130),(1410,842269899086766219),(1411,932347939015483531),(1412,9334975834338937225364),(1413,1058466323049865370),(1417,1135030266030686301),(1421,1080987070167130256),(1423,1441187618644942865),(1424,2398328957552807952398),(1427,4612208486566060326968),(1428,1135039057962475613),(1429,102816753819802),(1431,9445868005901865779412),(1433,8633913992245169733770),(1434,1103514964244193426),(1435,1288072926217846801),(1436,129207784136843),(1437,1058466322848465038),(1438,1026919682631073959),(1439,129207784038539),(1442,1139542659805175976),(1443,8966117539901095764115),(1444,1153060608667254965),(1446,96218677321870),(1447,67101840096722676924661899),(1448,869297543829495962),(1450,1360184397399375886),(1453,1022612225890252600466699935773),(1454,1080943079768596527),(1455,1080959577744744497),(1456,133605361270938),(1457,13893189774),(1458,7084252354570109820987),(1459,122059884912775),(1460,8412715218238961189014),(1462,7084401006900703273116),(1463,115462613680263),(1465,3579082731498653745226),(1466,8412728729038447247554),(1468,1094477526070509718),(1469,1094477526070542490),(1470,972891331985752198),(1471,8191345281055680061597),(1472,1950091627960090650),(1473,3579082729848245289008),(1474,1094496769940324502),(1475,123617277192009961460531234),(1476,1058466322915647686),(1479,122059885191318),(1480,873804443132747949),(1481,3579078226246335963158),(1482,999919527894032538),(1483,1094498968359362743),(1485,129207113482447),(1486,14027399334),(1489,123709958013078),(1490,70730351792736862400528588),(1491,1441220604597829661),(1496,633898146455013130037752103085),(1497,8892389092256384262289),(1498,3579064710499651502097),(1499,1288061931101593622),(1500,68916557171886655438127242),(1501,14094557334),(1502,12765709902292852490266),(1503,999913480378343563),(1504,32342344757422828875407377),(1505,1139539913509396685),(1506,1099011914909311159),(1507,3579064711052628934726),(1508,132506319249577),(1509,708169410360627974136431861807),(1510,4612208495364301086808),(1511,133605831123154),(1512,132503433552038),(1513,157240564899862),(1515,8891893646813913686076),(1517,193528073035868),(1518,16175055041),(1519,1818817),(1520,73450914385104509913620614),(1521,96768768655499),(1522,190771777732688),(1523,65288414388235946016456838),(1524,122060287918215),(1528,109413756493959),(1529,626468692314013048385370931338),(1531,9039467605451239817296),(1534,2072798),(1537,15168102569),(1538,133605830877365),(1539,139104530301148),(1540,3579082731499056414794),(1541,124258706907271),(1542,16376537304),(1543,42041602285136533593571828797147332746),(1544,129203220398110),(1545,94904624852840169098043423),(1546,4766925872859400083915588722835590),(1547,9335110969817562456221),(1550,1974494),(1551,1094498968963309715),(1552,100066162270238),(1553,3579082724901046706193),(1554,8191340772507713495179),(1555,1094495116645810315),(1556,1008927827197239452),(1557,1288072926217814033),(1558,120410483581133),(1560,1080983767805583387),(1561,8670996659618042208395),(1562,76171218970774547891298449),(1563,14497235151),(1565,118760544657558),(1567,8966144560948903051468),(1569,133605831155925),(1570,119858982183002),(1571,1032515441575152628765896966170),(1572,67103352927907751042203800),(1573,134702725242923),(1575,133605360869511),(1576,1139540462862344379),(1577,1585320401255915597),(1578,122059884773511),(1579,932338592024764462),(1580,1878069771875614780),(1581,113810930253963),(1582,7489814993673575350352),(1583,133605361385607),(1585,1135039057962213437),(1586,3394610782210705539094),(1587,549710664971405635342310129678),(1590,9445872510600199233693),(1591,9298240006267967611082),(1594,455617246170867498827846647839),(1596,1843407),(1597,626470204061682465020520759490),(1598,122055857741907),(1599,16376537272),(1600,986391134678147211),(1601,133053122068510),(1603,936862535235395729),(1604,16617053865335653605904364094353457167),(1605,1558361475721683018),(1606,1153049060238074006),(1607,8929224050653963911366),(1608,16175087817),(1609,68915745429563624255717533),(1610,1851593),(1611,133606837936329),(1612,68916963058801972490772634),(1613,138554707026089),(1614,15168102535),(1615,10552357352159087607822),(1616,1085496717980950733),(1617,122059885043847),(1618,1022419930287661190),(1619,4612208489316651565116),(1620,16980517086),(1621,133055538389193),(1622,8670969634721742938251),(1623,1099005867662516396),(1625,8412670174545031864455),(1626,238054401105946),(1627,68917110646270859077402798),(1628,29319845722916825340444701),(1629,1585335794821431325),(1630,122060287426695),(1631,8929066404873044705419),(1632,3579082725447916797974),(1634,68915671624569631903293579),(1637,1139539910891774106),(1638,103916131229846),(1641,8412710713539151020189),(1642,95662813470735),(1643,16175087823),(1644,17181663391),(1647,1044959370579132584),(1649,8929061901822569136274),(1650,1089973376687267975),(1651,14899814550),(1653,1085496717980852429),(1654,100953275647418391828496463),(1655,125358218330254),(1657,129204093018158),(1658,1085470326144581777),(1659,125358889861314),(1660,15168299209),(1661,122060287697031),(1662,157240564899854),(1663,1026942225639629000),(1664,9298249016765891453144),(1665,91282754872004453815599118),(1666,16309305557),(1667,132505648160937),(1668,8966117539350199099539),(1669,2097371),(1670,2072795),(1672,140751985369257),(1673,1441220604597854264),(1674,1974491),(1675,1441220604597854256),(1677,1153055660596191413),(1680,139102986395829),(1681,8929070911221921120426),(1682,1843419),(1683,842273746773524627),(1684,102816619479187),(1686,139104395854029),(1687,76473450425678205386334362),(1688,842273747780214938),(1690,9445872505652396794013),(1691,7084346957107501006992),(1692,16174932173),(1693,8670969628123868012742),(1697,122060287369351),(1698,124258706972807),(1699,1089990971155439762),(1700,13892804755),(1701,140751985254553),(1702,819754099772031030),(1703,7711175920355039723542),(1704,1080992559536922699),(1705,1094495120471482569),(1708,1153060607593250997),(1712,104576031436796394391986205),(1714,14020088509750529499165),(1715,9335137989768072790221),(1716,131953677492362),(1718,1012654900665982928595003195398),(1719,133603213631623),(1720,116009685147786),(1722,999886538786586759),(1723,1058470171138973835),(1725,17248469046),(1726,1026919682966642856),(1727,2398324453952106733582),(1728,1058448728716075162),(1729,37782510941179012280967216),(1730,133606435012778),(1731,122059884773465),(1732,117269494144196338226946082),(1733,122407096840658888262115334),(1734,107214666096791),(1735,100954161428869262558674958),(1736,29319808829428677921341469),(1737,1441187618846318617),(1738,122105197422654854925770786),(1740,102816485294234),(1741,73449401725068868234485894),(1742,1058449279075868826),(1743,133606435135701),(1746,8191286724913870004363),(1747,596756015898580572025390678210),(1748,9445818463007094210759),(1749,999920078253801619),(1750,8670987648019868237962),(1751,3579064711052628934670),(1752,1094478076094660755),(1753,601707171482019217629267410998),(1754,133605830910133),(1755,596756014607177867081553363110),(1756,7121294495598012334134),(1759,1288079523287638030),(1761,626466576841461225469494444186),(1762,1360178899908419598),(1764,132506117669015),(1766,12322861933837510909966),(1767,8265082710607321956496),(1768,1094500068474699926),(1769,120407194755214),(1770,9298023808193931870364),(1771,9298023808193931911324),(1773,8264857500385557954656),(1774,873796744135131270),(1775,8966135548799832473746),(1776,133605831172274),(1777,133605831172277),(1778,8966135553747634798738),(1780,101167352111254),(1781,7158124910807975280774),(1782,7637740263871517638790),(1783,129206643695786),(1784,932341891634290827),(1785,1017922379652120710),(1786,8043483056850581823504),(1787,1089990970483851399),(1788,1135039063399309484),(1789,15168299174),(1792,1017927327454445702),(1794,633901773675225360191439995036),(1795,1876175),(1796,15570952358),(1799,122060287844502),(1800,56523849801464234482458638),(1803,16175087782),(1806,1080966175754780699),(1808,9445831977654804037814),(1811,128104850071694),(1812,134154445988024),(1818,986391134678106271),(1819,8412526042313250930856),(1822,7158183480145401471149),(1824,810742502202261534),(1825,864790096045736000),(1827,7084391984856363483200),(1829,133606434980006),(1830,133606435258534),(1831,102816753819818),(1832,101716571013289),(1835,842269349196808334),(1837,7158178974346951868550),(1839,76171182131326297667141807),(1840,101167352119471),(1841,12322906976431257542726),(1842,12322906976431257542670),(1844,70730351788228314701971594),(1845,8191178614879823151238),(1846,100617260753031),(1847,124258706989203),(1848,986391685037899935),(1849,4503205015900996322278172613755014),(1850,67103352927907749632868498),(1854,124256626532487),(1857,8929251052458102587560),(1858,1085496716369977517),(1859,8670969634721742692491),(1860,842269899086880907),(1862,101167352119342),(1863,130303873360038),(1864,76171182131329593450250374),(1865,1053944579802652841),(1869,1026941125657837718),(1870,8892199938323725557814),(1871,7121262966551994310710),(1874,7600878300365559554063),(1875,1585335794821455960),(1876,9298244509317838848174),(1878,1288061931101593614),(1879,139101174415414),(1881,8929061902373466005673),(1882,4929100957977402469016370397888576),(1887,140753663467696),(1888,11585118260681968443421),(1890,101167351849095),(1892,1094475325906346131),(1897,8670969634721743102099),(1898,101167352135855),(1899,8929174493463661822102),(1902,13355924648408021327914),(1904,62266173752288553118916752),(1905,6715326496793754263686),(1906,1058442681200779430),(1907,8855364984325265956945),(1909,58639839069354975732777094),(1910,71032730817082911062605962),(1913,124806650757288),(1914,8412557571359201657000),(1915,131952066830360),(1917,1135041812513841332),(1919,106115489980585),(1922,134156727894235),(1924,1012654900665982928595003260938),(1926,1085463728873414798),(1927,68915671624569631903293594),(1930,1094478076094898346),(1932,68915671629080378624761991),(1933,824254949747802251),(1934,15570616455),(1937,140751515754680),(1941,9298240006267967250602),(1942,101167352135827),(1943,8412557571909225906326),(1944,9482761490200591196299),(1945,1085468127255675049),(1946,2097359),(1948,86869069873182),(1949,133605830647955),(1950,9445868005901865517236),(1953,101167352111263),(1956,133605361016971),(1958,1026919682631098536),(1959,14966014030),(1964,828762948898177171),(1965,819754099772031091),(1967,123157517066336),(1970,8966144560946687983763),(1972,1008905284121591904),(1976,827014676003959742973000204302),(1978,3712052368799887024581642130251802),(1980,3579078221848289452046),(1983,1876193),(1987,14497095849),(1988,1103505068974841952),(1991,1288072927291629590),(1994,122059751022787),(1996,1080969473349263407),(2005,6863017558368784269427),(2007,12766061180315008196639),(2009,14899937475),(2013,1044959370579157166),(2015,77380550699845585422647467),(2024,3579082725450198745136),(2026,1080992565912002603),(2027,1292568831210217497),(2028,2398346975798534291481),(2029,12765583798204147130397),(2030,139104396075184),(2031,1080966725577695366),(2032,133603750527158),(2033,1013430877135978650),(2034,100616723611694),(2038,122406174417886809864421391),(2044,129206173704365),(2047,132506923172013),(2048,1085496715094909101),(2051,103916131229862),(2052,10551947481162623344671),(2054,2097311),(2057,68915671624575129729958038),(2059,76169411027718040785748122),(2062,3579082724901046837265),(2063,130304678666394),(2064,2398288419657529606161),(2065,133606837780661),(2066,96768164479022),(2073,3579082724898160984081),(2074,8892312527214696603738),(2076,15637856310),(2077,16174784685),(2089,1002758937318736161087940681743),(2093,140753864425641),(2094,1153054009718022289),(2095,842269349196734606),(2096,824254950418817166),(2097,824254950418858126),(2104,76472970648195005167239307),(2106,127556637876270),(2108,8892357563211104788625),(2109,15369650290)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576232 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c4318820b105d 0x544599808b0162 0x163423a865d01ee 0x1ec1bb84010a8e) (w 0x6c00186450786 0x163c1b183cb0e06 0x280a03dc5990b3e 0xe7c45e40f79a26)) (q (w 0x264a07bc36301ee 0x266c4c883391cc6 0x60414e420b9332 0x167c2c781db1ba6) (w 0x3b400183d50b4e 0x6c2a3813500f6 0x3dc105426b8e06 0x20dc41787f51016))) (q (q (w 0x9ac05882710c62 0xdb40768bbb08ea 0xc2a381350b1a 0x163c1b187030036) (w 0xf541b885a70b3e 0x3dc4ce40b180f6 0x9c431888370fea 0x28f2105c36301ef)) (q (w 0x9f2135ce070186 0x77c10543778766 0x9ac0258377053a 0x1c0c00d80b11bca) (w 0x169c2cf858f0796 0x1ec1ea83710b32 0x163c0ef829c8163 0x82e1ea85a70b3e)))) (q (q (q (w 0x65458181351d35 0x32da135c5431bca 0xddc105429d9c0e 0x1664058829d0096) (w 0xf2c03d826b0006 0x3dc1b887030036 0x9ac14e804b06ee 0xc1ea807b0162)) (q (w 0xd8c1e587030036 0x16642d3859f0b1e 0xd8c4f3407b86e2 0x3a4203dc07b0b3e) (w 0xc9c32287431e62 0x120470383a68163 0x18bc77388bc81ef 0x2a743fa882f0762))) (q (q (w 0x176425385b71056 0x26741b189db139a 0x279c501875106c6 0x14643a78ddf0a66) (w 0x341405b80f706c6 0xc03d8fb3192a 0x6c1b883cb04d6 0x219405889fb0e06)) (q (w 0x146400183631f66 0xdc4381801b00f6 0x1ec4328519106a 0x82e381801b06c6) (w 0xc61b853d01ed 0x82e105900c84d7 0x14b21bbc57b0e41 0x11cc11a84ed0602))))) (q (q (q (q (w 0x1aac1bb86f10de6 0xa1403680610096 0x195c5f182e71e92 0x161461b847d0cba) (w 0x193c0018bfd0b0e 0x19742c08b4e874f 0x2d6c4ed43b1816e 0xfac1d9c8690fda)) (q (w 0x71c5898325133a 0x1b40308df1055e 0xe5c2a182d700d2 0xf241b383650cc6) (w 0x3a4c1d8858b0256 0xe9c36b87210ea2 0x85405b900d0e9e 0x3ecc43285190162))) (q (q (w 0x2ff410583cb06c6 0x1c0c00d83710006 0x2bdc1d9436580f6 0x150c5898397133a) (w 0xb8c19081df064a 0x4ac1e4822f06ca 0x3a4c3a883b10b16 0x1d3c1d386d70e42)) (q (w 0x3ecc05883cb016e 0x1464432821506c6 0xc5fe820b201a 0xdc4381801b00f6) (w 0x1aac4f08320864b 0x12c142806d00c2 0x9ac2398be305ce 0xc9439f866d0cb2)))) (q (q (q (w 0xe9c2a1853d0762 0x2dc806874f0ea2 0x2ff4105864f042a 0x3ecc1b183cb0162) (w 0x1ec28c88650006 0x2c61b887030036 0x33dc23987570b09 0x3b74497420b8006)) (q (w 0x397a106c209041a 0xa1614883371e56 0x298a192cc331dd9 0xb5c6f7433785d2) (w 0xb5e34b82b30e0e 0x2ab21b2c7411ab1 0x1b426543a786ba 0x35b40d643b18a02))) (q (q (w 0x1d343338fbe8767 0xf661268d2687ab 0xce0708e470065 0xbf476a8e4f1c85) (w 0x3844cc8db7154a 0xa444ce824d05be 0x160c3a1429181c2 0xc8435a86b715e6)) (q (w 0x2ab407086871ff2 0x3b54728824d05be 0x245c57a8067014e 0xfae556813701c2) (w 0xa4c4c7824d03c1 0xfae73680e107d6 0xb7c73e826d1d69 0x100612680e11cc2)))))) (q (q (q (q (q (w 0x35f472182bd14a9 0x191419a840104d2 0x93407089991c9a 0x2f440b1440187d6) (w 0xd746718ec51bba 0x26644c788670666 0xa4420083eb049a 0x1c642c4416381c2)) (q (w 0xbf44ce44038cae 0xf340708af502c6 0x338a0b1c2910802 0xa4c6be83330f12) (w 0x3844cc83cd02c6 0x10041f58291049a 0xa1c1db886682c7 0x58c73082df06ba))) (q (q (w 0x250c126899907d6 0xdc4541416381c2 0x58e07081630c8e 0x30405d81d7122d) (w 0xa460b180e11286 0x3b5473083350009 0x12345ce83f0800b 0xedc1c8804305fa)) (q (w 0x9344cc80050b5a 0x38414881631286 0x2672148c0e1133a 0xabc0fd433381c2) (w 0x1b462d80e10f9e 0xd9c803806900c2 0x390c4cc80050756 0x2bd415883330606)))) (q (q (q (w 0x58c126829105ca 0xcd40f080e11286 0xac419983031c86 0x263c1488af505ca) (w 0x3840b18943049a 0xcd41d68ed4800b 0xbec1808e4302c6 0xa4600280e11286)) (q (w 0x27b448b833f03c1 0x1414882df17c6 0x263c4a1824d02c6 0x1c2c371400581c2) (w 0x1204150416389a6 0xcce1918ed48523 0x2b2a19ac7030035 0x33b21b3cd4317ce))) (q (q (w 0x30fa1d5c3db1026 0x18540d3804b0bd2 0xeae09e83aa834f 0x6a19ac53d0669) (w 0x175c55c43eb9c96 0x11e464343f18baa 0x30fa200ca3f08e6 0x104e2fb85f319ee)) (q (w 0x57a20acde10035 0x24c4b1415f857e 0x17b47f144179106 0x1086372801a883f) (w 0x301a212ca870035 0x33dc56044358096 0x10c81183908877 0x11a644d800488a7))))) (q (q (q (q (w 0x11c618082fb0469 0x11e60bc83ed079d 0x30aa242c3ed0d29 0x2732247c5090faa) (w 0x295400d44a394be 0x56e322815a894b 0x28c44181eb1905 0x6c3818963012a)) (q (w 0x6a0f5c0e106c2 0x1b241a343618a86 0x12ae379801a868f 0x6a256c6e10035) (w 0x1b8c00d44c78dbe 0x134e322801a899b 0x191a276ca610035 0x1b7400d44f38d92))) (q (q (w 0x14e636b801a8a5b 0x6a2a1c6c90a95 0x14f400d454b8dde 0x15062a0801a8a7b) (w 0x6a2a4c5490035 0xcf400d45478a8e 0x1546378801a867b 0x6a1a0c3410035)) (q (w 0x2d8400d433f867e 0x15763648b2e8ab3 0x6a2b2cb970035 0x301c00d456f97c2) (w 0x15ee5bc801a8ae3 0x6a2bec6c9191d 0x325c00d457f8dea 0x165650f801a8b07)))) (q (q (q (w 0x6a2d4c8e90035 0x1b2468045ab9a0a 0x1716522801a8b73 0x33922efca070035) (w 0x1b1c00d45e98d92 0x17ce42c801a8bdb 0x6a305cd090035 0x354c00d46179886)) (q (w 0x18e63648caa8c6f 0x6a322cd9f0035 0x378c00d46479bca 0x19ce3648ce28cc3) (w 0x6a33cce210035 0x1b2465f46819b6a 0x1a266d9801a8d0b 0x6a34ccdb10035))) (q (q (w 0x3c1400d46ab98be 0x1ade5e2801a8d6b 0x326a35dcf150035 0x242400d46bf8d92) (w 0x1b166ef801a8d87 0x6a363cf490035 0x374400d4497892e 0x1b5e49a801a8da3)) (q (w 0x6a36ccc050035 0x311c00d427d84fa 0xc9e193801a8db7 0x6a36ecd850035) (w 0x1b2474146df968e 0x59e36481668dc3 0x3aca371cc270035 0x307c00d46e58d92))))))) (q (q (q (q (q (q (w 0x1bc63648ed68ddf 0x6a379c6c91bed 0x3d9400d46f59376 0x1bf679d801a8def) (w 0x6a025c04b0035 0x1f4400d47019ade 0x1c56519801a8e17 0x6a38ecd9b0035)) (q (w 0x30fc00d40f181e2 0x1cce7f0801a8e5f 0x6a28cc5190035 0x1b24463404d809a) (w 0x1d2e5bd801a8e93 0x10b21e6c6c90799 0x1b24691442d8d92 0x3b6076801a8eaf))) (q (q (w 0x6a3adca370035 0x1b2477d475f9486 0x1dce726801a8ed3 0x6a3c1c8a70035) (w 0x16b400d47318e62 0x1e163648f3c8b5b 0x6a246c48d0035 0xe6400d47358e6a)) (q (w 0x1e263648d468733 0x6a1bac3750035 0x1b2406c478d989e 0x1e463648b3481b3) (w 0x6a3cbc6c90fb5 0xabc00d47a3979e 0x1de03b801a855f 0x6a016c02d0035)))) (q (q (q (w 0x75c00d40038006 0x20e041801a83af 0x6a0b7c16f0035 0xce400d432d865a) (w 0xcc6198801a8673 0x6a15fc2bf0035 0x82c00d43c38786 0xd6e1ad801a8417)) (q (w 0x6a17bc6c905ed 0x9ac00d437786ee 0x226044801a84d7 0x6a364cb850035) (w 0x66400d43138626 0xdb61b6801a8333 0x6a3d3cec90035 0x58c00d41138226))) (q (q (w 0x69e0d3801a82c7 0x6a209c4130035 0x10d400d415f82be 0x114e229801a886b) (w 0x56200dc15b0035 0x261a0acc8671de6 0x33dc5be415b94a2 0x1ec600780170012)) (q (w 0xf23ddc0c319dd 0xf619080df090e 0xa0c01e8e270c01 0x1d3409d82e705ca) (w 0xf612780bd201a 0x93c172843d2019 0xf8201ec0bd007a 0x109a06fc699011e))))) (q (q (q (q (w 0x614166862317fa 0x65c01e8225044e 0x23c10983dd0326 0x93e0cb803d0326) (w 0x188c3a182b51f65 0x65c01e8193042a 0x39aa127c24f0896 0xd8473442b58c46)) (q (w 0x6fc1b58116884f 0x161c08481610ad2 0x4d41a086990a8e 0x1d3441a41098c46) (w 0x188c38181090e86 0x243a08bc24f007a 0xb6c1f14161856a 0x76c2ce833b1a4e))) (q (q (w 0x188c08b8161026a 0xd7a08bc24f007a 0x4c01e836120f6 0x3c6c3428623159e) (w 0x3cc201ec24f022e 0x1d0c72b8ef3065a 0x366434280b71492 0xb6426241bf851e)) (q (w 0x2d34327846f0642 0xf416683291d12 0x77c0d58f1b037e 0xf840e0806f081a) (w 0xa3c05b824f0c46 0x2dc1668905022e 0x45c14783e107c6 0x4201ec381049e)))) (q (q (q (w 0x2ada037c30105f6 0x30c5b18ded00da 0x1cec35086fe816f 0x30e11987471216) (w 0x108a08bc86b0e51 0x1c1c4b741ab8d4e 0x33dc2748a09037f 0x23b20e0c96b12c2)) (q (w 0x2a744b68525201a 0x258c2c7862d105e 0x353414187968467 0x34843a185770e7e) (w 0x179c5eb424f8e8a 0x93c4b942cd87f2 0x704465896f059a 0x1d5a127c59f12ce))) (q (q (w 0x31446908eff1222 0xc1421f4301880e 0x7f63a883bd03fa 0x36e40fe8b911a99) (w 0x93c4ae83010d7e 0xf42d381c112c2 0xacc4b741fd8b3e 0x101c4ae8b8305d2)) (q (w 0x25e4119424f87ca 0x1cf434d84e509be 0x34344b285db049e 0x33dc0e0858f0e8a) (w 0x167c4b3896b12c2 0x312c65741c19196 0x3a741868fbb05a2 0x34e44ae82e903d6)))))) (q (q (q (q (q (w 0x25bc81c82cd0566 0x258467b81fd02a2 0x32ec41b87c712d6 0x167c4b381c112e6) (w 0x6d20e0c58f1196 0x167c4b341b58d42 0x10a480681fe83d7 0x7ac2d387450c4e)) (q (w 0x25ac67b41fd92e6 0xb344b7423392c2 0x7ae0f581fd1196 0x7f60f58eaf12b9) (w 0x254c760817d0e85 0x1dbc54e8ab10d9a 0x20dc4178831194e 0x25cc1f78cbb0bce))) (q (q (w 0x232c2c7875103fa 0x7ac4ae81c112b6 0x13320bec59f12ce 0xe5c57e41c18646) (w 0x7f6269828483d7 0x93e293830f0d81 0x93a142c61b0b09 0x18144f9424f8ce2)) (q (w 0x93e3518231049e 0x1b42182c1351bb5 0x191c20a86fd01fe 0x220c83c80e4861b) (w 0xc3e4b5850912de 0x32ea076c36101d9 0x23b407689731446 0x172c30f88cb02d2)))) (q (q (q (w 0xc2c6811916fe 0x167c4b3858f06c2 0x3b64b5830d0bbe 0x25845ca8cf70e5d) (w 0xca64b583610006 0x105c0728e9f03fd 0x22c2c68b6f005e 0x23b40e881d30232)) (q (w 0x18b4417819b141e 0x13ac355878d0b1e 0x67c308868909c6 0xc19481690322) (w 0x25ac186866106c2 0xcb62d485d30c4e 0x17d441b8cb516d1 0x167c4b3832d0c5a))) (q (q (w 0x1a2447686ab0b1e 0xd84001819f0336 0xcb62e9896b061a 0xcb2194c5a90651) (w 0x2f1a194c32902d2 0x258c4b384e1061e 0x185c2cf8a3b08e6 0x11fc241802f0b1e)) (q (w 0x11d434481130d56 0x172c07684a1033e 0x198418683290e2a 0xc4b58961082a) (w 0x353c43a402f86c2 0x172c0b484d3174a 0xd840018c5481db 0x3b429f81be861f))))) (q (q (q (q (w 0x216c4b38a2f0a06 0xc3c08c813b11da 0xbc08986ab0b1e 0xc1b085cb02d2) (w 0x3a94599893e81db 0x258c1ba892b0116 0x159c23984b1096e 0x1b242668475092a)) (q (w 0x3f408188ed0b1a 0x3b448786df032a 0x172c250816900d6 0xc4b589610e2a) (w 0x1b9c0e040ed86c2 0x256c1f78ca7079e 0x35ec66c41bf92e6 0x17d40df88ca8383))) (q (q (w 0x74408c8b690bee 0xc0b481c111da 0x20dc3b787a506c2 0x25ac2f589670c5a) (w 0x3b42e9858f12c2 0xc3e0e088ec837f 0xc0df8b9519ed 0x6fe4b0896b06c2)) (q (w 0x25844b584dd19ed 0x18cc49f432981da 0x44c5b388831d4a 0x5a410a903303a6) (w 0xca4157860b184a 0x25bc0df81c111da 0xbc1b0800312c6 0x259c31688370f4a)))) (q (q (q (w 0x163c4b0896b0bd6 0x327a0dfc0ed0ba6 0x1b4410a8119026a 0x1e9401785c3097e) (w 0x17ac4b3862d106e 0x174c2c7896112d6 0x44c04581bf01da 0x8540ca88ec8653)) (q (w 0x15640b48bbf03a6 0x13f404581130652 0x1e94504802f0006 0x17ac4b3862d106e) (w 0x174c2c7896112d6 0x30da0dfc1bf01da 0xba194c1bf06c2 0x164404d432d89a6))) (q (q (w 0x20bc435862f0c5a 0x1e945db830e8683 0x4642e9872b10e6 0x232c1f780030d92) (w 0x11f42f8897319a6 0x3b44b581bf0bbe 0x14c187435f92c2 0xd7c37384cd0646)) (q (w 0x257c486896912b6 0x259c66988cb06c2 0x11f42f8897316ea 0x3b44b581bf0bbe) (w 0xb9c49f40ed92c2 0x1b1c25080670916 0x1dd4476890f184a 0xcb432e80ed0382)))))))) (q (q (q (q (q (q (q (w 0x11d4355802f06c2 0x6fc36481190bbe 0xbe19489630006 0x13cc4b787251d51) (w 0x3a1c69a829681db 0x6fe30384b70d36 0x6fc27981b512dd 0x25cc119817d0e8a)) (q (w 0x2b7c7b841b58c36 0x258c28480950c62 0x6fe49f84f3053a 0x18c428180f312dd) (w 0xbbc21887f31522 0x35341f2841912ba 0x1a6c69a8b490e7a 0x289a079c7450c0e))) (q (q (w 0x23b4752850902f2 0x6fc310862312c6 0x25cc49f846d01e6 0x359c4b740f392b6) (w 0x3a940bc8a270a06 0x163c310862311da 0x706696896e837f 0xa5e4b985030466)) (q (w 0xa742408d3b09e5 0x3082187c46d147e 0xc3c4b1900903be 0xa5c31888370f4a) (w 0x25940798883037e 0x25842c7895b036a 0x24fc2cf896712d6 0x8cc0be89730c0e)))) (q (q (q (w 0x11b40d4896e81e7 0x10444b5846712c2 0x8cc4b9817d01e6 0x2543e382e081e7) (w 0x18c44418837105e 0xba438385030a46 0x34e4159869712c6 0x163c4b7903901da)) (q (w 0x24fc119859f12ce 0x181c180409581e6 0x5a46ce896c81db 0x258c4b28bb50a52) (w 0x25cc5ef86210c36 0x7dc202888301da 0xc2415940ed92ce 0x80c0d4c96f01e7))) (q (q (w 0x167c0be858f01da 0x169c47680950466 0x25bc079888281db 0x243a079c9630a12) (w 0x105a0dac18b031e 0x25ac0458a3d0352 0x25411988ed08da 0x3a9c0e089728353)) (q (w 0x289c5078503105e 0x163c0bc81a914ae 0x23b4119859f12ce 0x3ca0d4c0ed12b6) (w 0x2572079c503185a 0x25cc17483071a2e 0x5f42fb8d670566 0x1fd44b780950466))))) (q (q (q (q (w 0x2540798631106e 0x167c4b3858f0466 0x3b44ad81a912ca 0x342c1fe81b481db) (w 0x25ac07684db1102 0x8cc0be809508ce 0x16740d489650c36 0x3b67138234812b)) (q (w 0x12460683690721 0x346a079c30305fa 0x5f63a08f691f12 0x6a60f98b651341) (w 0x6d630985ef16fd 0xc620dfca7f02a1 0x381c29540e381c6 0x11ac35e8ebf0612))) (q (q (w 0x3dfc329865108de 0x38c75f41c18e9a 0x8b432986510d7a 0x38e0e0874d0462) (w 0x27c20e0c13f05ed 0x169c21640e381c6 0x8c602281310772 0x1d5475f830719bd)) (q (w 0x1944116864f13e2 0x2c6a071c0e301c2 0x8b6071846d071a 0x21e2ba8561010d) (w 0x8ce07186210d9d 0x240a14bc49b0eb5 0x272440d80870466 0x113c2c081010aea)))) (q (q (q (w 0x2d8c0548b7c810f 0xb862ba89c9089e 0x88c347832105bd 0x113c05d8d710422) (w 0x15d44e480e10202 0x1b747ea855285fb 0x285c04581190e62 0x5447cc85751392)) (q (w 0xb8407084ef05fa 0x18842278da7010e 0x2e74440430181c6 0x8dc07186210522) (w 0xc04031857d14fa 0xbf40a880c51f32 0x38422781191b4e 0xb842ba89c90c42))) (q (q (w 0xbf6071808b010e 0x38454483e503f5 0x267408c80870262 0x18c02e80e10a3a) (w 0x22c17085630abe 0x4c4070820305fa 0x1474101405d85c2 0x36940a8805d1f32)) (q (w 0xb84098862101c2 0xe5c1748afc80bb 0x245c062893d05be 0x1740fdcd710422) (w 0x40422781190116 0xb842ba89c901c2 0x24e202ecb63010e 0x221447582e182f2)))))) (q (q (q (q (q (w 0x9bc11642fd911e 0x15f43c880d9070e 0x2444fe89750e62 0x14cc27788871326) (w 0x3845be84bf0942 0x404043862109fe 0x1742ba89c9089e 0x3645ce826a845b)) (q (w 0x40841f182fc84df 0x8b413782370712 0x2df425f806d00d6 0x13fc2508533089e) (w 0x21c2ba89c900ba 0x2852116c6210232 0x1b457a42e185c2 0x15d44e4844f1bd6))) (q (q (w 0x17411681510202 0x22c03381fa845b 0x4042278119045a 0x15d44e4808701c2) (w 0x113c5be41fb80ba 0xbf62ba89c9045b 0x1884227826f09fd 0x7ec05483870aea)) (q (w 0x113c13742fd85fa 0xb844c343018aea 0xc041c483e313b6 0x13fc28f85330232) (w 0x2a42508621010e 0x1ac03684bf03f6 0x272417e893d00ba 0x176080844f0aea)))) (q (q (q (w 0x172043cb5f0861 0x7cc4ba405d8b02 0x140c62e41a98352 0xc401c82f90a02) (w 0x134c6f940398bb2 0x113c097862100ae 0x7ce2c0857500ba 0x5042c0803707d5)) (q (w 0x7ce080805d03e6 0x28e458d8bdd0405 0x15f4080805d0282 0x18842ba858103e6) (w 0x38c1cb882083f7 0x265403a862e85f3 0xbbc17c8afc80eb 0x140c507882f00ea))) (q (q (w 0xb1c0488aef03aa 0x15e310805680eb 0x130431785e50a01 0x140c00c8891039e) (w 0x15c0a88aef00ea 0x11b43c8844f17ba 0x25fa00cc6210afa 0x311203ac62f104a)) (q (w 0x2c6c14840198032 0x15f422780190123 0x24200cc4370c42 0x7ec09780190c56) (w 0x1e4402e844f0232 0x7cc2be855f0202 0x6631085750b02 0x88c11282270dc1))))) (q (q (q (q (w 0x40402e844f025e 0x25ca048c0e303e6 0x31147af80390e06 0x2440a081f30a66) (w 0xe6310810100ba 0x1d146fd867f0e6d 0x50401885010072 0x4043c8805d0122)) (q (w 0x16040f9857d0abe 0x28946b886210aea 0x662c086210032 0x20dc3d281d51205) (w 0x17342e989e70c5e 0x2cec04584bd00c6 0x1a2a01ccb890a06 0x369c01c8211042a))) (q (q (w 0x14ec59d84bd0062 0x40422781190032 0x6607185810c42 0x13cc01ccd711bf5) (w 0xa72048c01906c2 0x188402e80911b4a 0xd84279853b0b02 0x12fc01c40918032)) (q (w 0x641b084f30122 0x2acc5ce80f68073 0x16042ba82a11ae2 0x1c82048c621089e) (w 0x7ce129865904c2 0xa8429e85131205 0x188422785810aea 0x7ee02e8c2101c6)))) (q (q (q (w 0x1c0c4b282e112b5 0x369458384a10447 0x13cc3108e0105b2 0x3802112c62111b2) (w 0x1ac11180370d0a 0x2c6c05485010942 0x236401b8931044a 0x7ec02e85330232)) (q (w 0x15f4236801909e6 0xe431085750b02 0x88e00c84f31bf6 0x2d4412f822b0469) (w 0xec45838e5704de 0x1884150818d0176 0x2b14137422581c6 0x3804296853903e6))) (q (q (w 0x8cc31082a1044a 0x5040c681f10a7a 0x641118101000e 0x1742ba85810072) (w 0x28fc334418d889e 0xf8a0f8c0e3089e 0x2ec0328e010a5a 0x10e41f041f3800e)) (q (w 0x3cd40f9850100da 0x183a0f9c6210402 0x6340f881f300c6 0x1604111853d0c42) (w 0xa5c304418d80ba 0x188415084e308e6 0x7c6071844f0a7a 0x16dc0a884a11b49))))))) (q (q (q (q (q (q (w 0x20bc3d28a9d11d6 0x28fc4ed8075106e 0x188429982a10a06 0x38c227853d0466) (w 0x14f411989da80eb 0x160401c8223089e 0x27ec1bd8c1283e7 0x2d8c0458d0312de)) (q (w 0x2a8c3b58da502a2 0xb843ce87a10942 0x262a100c621142a 0x8044bf85d90112) (w 0x14f4119853303e6 0x6340f88075089e 0x6401c81fb0446 0x46402e85750b02))) (q (q (w 0x31e4111853d0122 0x15d422782908033 0x18ec56d40398c42 0x4f400c40398072) (w 0x1d619a823280bb 0x259c2c0830513ce 0x17401c8019089e 0x63631282908123)) (q (w 0x15d40c683350a25 0x6360718019089e 0x16dc2ec804712e5 0x2c7c62b40479052) (w 0x220c02387f30866 0x1b427f89650a3e 0x160448780b9097e 0x14cc277813b0aea)))) (q (q (q (w 0x17400c86250202 0x11e048818d0942 0xc2c487839f1149 0x4ec2ba85810e3e) (w 0x40402383970e9a 0x238a023c05d0032 0x64227858100ea 0x11e02e804712ba)) (q (w 0x15d400c813b0459 0x126c45f80b680eb 0x38a2048c9591c02 0x38a20c6c25304c2) (w 0x2dc5a6822b0792 0x14f41358401031a 0x9bc04884f30a72 0x2e4312844f0522))) (q (q (w 0x130425a806d01c6 0x40409d857500ea 0x11c02e80390032 0xe43128bde8073) (w 0xe600c812b0032 0x189428080311be5 0x852023c05d0032 0x11c28080310172)) (q (w 0x160428b86250202 0x11200cc0190072 0x33dc73a40398c2a 0x38c066404781c6) (w 0x38c239407599d6 0x2de0718a3a8123 0x299a066c0e30b35 0x38c2f8410181c6))))) (q (q (q (q (w 0x7c60718bb8831b 0x520f9c0e30a41 0x38c008401581c6 0x2e071800a8023) (w 0x33da0fdc0e30b71 0x38c63d420181c6 0x89607185ec8447 0x334a113c0e31411)) (q (w 0x38c302422d81c6 0x8d60718cee8467 0x2aba129c0e310cd 0x38c6e1426181c6) (w 0x9be0718e9a84d7 0x38da148c0e319fd 0x38c77a429781c6 0xb660718f0e8543))) (q (q (w 0x2da217cc0e31e31 0x38c79742fd81c6 0xc0e07186d08603 0x155a182c0e32025) (w 0x38c7a6430781c6 0xc3e07190708617 0x28f218cc0e31525 0x38c64c432181c6)) (q (w 0xcb6071834c8653 0x3c219ac0e30ded 0x38c1e340f181c6 0xd7e071872e869b) (w 0x21721b5c0e316e9 0x38c53c437581c6 0xe36071851486f7 0x27a2188c0e30621)))) (q (q (q (w 0x38c05a43c781c6 0xff60718c92816b 0x3312200c0e31af9 0x38c659440581c6) (w 0x10b60718b3c882f 0xce2197c0e3065d 0x38c15f433981c6 0x82e071820a857f)) (q (w 0xd121c8c0e30721 0x38c192434581c6 0x69e07181a6864b 0x104a0afc0e302bd) (w 0x38c238441381c6 0x10e60718452886f 0x1ec221dc0e30875 0x38c3dd443d81c6))) (q (q (w 0x1be071806e887f 0x17aa186c0e30619 0x38c076444b81c6 0x38e07180f281db) (w 0x10ba079c7030005 0x1fb42158801170e 0x1aca215c2ed10d6 0x113e11783ad05f2)) (q (w 0x114e61b801900b1 0x11be69c846b8402 0x1ad4048856b02bd 0x57e26985831942) (w 0x17fa238c5d91811 0x402239c447088a 0xd8c4db41018d5a 0x114c30b829c88ff)))))) (q (q (q (q (q (w 0x7f2241c62109a6 0x140c08041fd864e 0x2aa45df88f30ba6 0x12fc578855902d2) (w 0x34944d5847f12be 0x40600383610006 0x28c24acf0d1289 0x18c81988891256)) (q (w 0x26dc222844302d2 0x126e69289ab11e6 0x123c444848b0929 0xc0c2ac811900ce) (w 0x111422188f30936 0x1b1c4db8d251356 0x1b8a080c1011346 0x173c2e34495827a))) (q (q (w 0x4042e98ae91d0e 0x11fc4af800f092a 0x57a080c3610006 0x257a0afc9b70882) (w 0xc1b0847f1946 0x14fc26d8da8892b 0x1bbc26483310b1a 0x12543f581d7026e)) (q (w 0x11fc4af871502be 0x4041b08003136e 0x234419b8cb882bf 0x62c2c7833112ee) (w 0x17cc09b8335033a 0x257c070898d0882 0x26dc69289ab08fe 0x682198c5d30006)))) (q (q (q (w 0xc0c2bd82fd0bee 0x257c3f58b67027e 0x4041b0800308fe 0x4060af833102be) (w 0xe5c1a98ca9137d 0x61c2c78bf111a2 0xc0c364858d1552 0xc1b08101027a)) (q (w 0x11fc4af80e1131a 0x4064db8d251356 0x26ac23985d917c9 0xe4421c848d0a06) (w 0x16b43ad8d07137e 0x269c23f895f0cce 0x11145b9415f8202 0x443f542fd888e))) (q (q (w 0xb44f980150016 0x176c4df88d10e8e 0x26ac17e85d30bb2 0x4044d3844103e6) (w 0x3bcc2bf41f38a06 0x23443a3802d13e6 0x174c2ec85db137e 0x269c17e8101134e)) (q (w 0x18d43a1402d8202 0x7cc01689ab0ea6 0x9ec4bb402d8a06 0x9cc799874b128a) (w 0x21042df867d02d2 0x110c731880d15c2 0x257c2238449088a 0x40608089a708fe))))) (q (q (q (q (w 0x2f2434b81f30e0d 0x110426982bf0c8a 0x57e0af847f12be 0x19ec373883f022d) (w 0x25dc63f894507da 0xe4402683b70102 0x16b438380430d1a 0x3844c684490e9a)) (q (w 0x26cc4df847f12be 0xb6016804d82be 0x40433184811345 0x257c016866b048e) (w 0x140c0af89b308fe 0x1e0a016c23b009a 0x1d0a026c3e502d2 0xb44db40818626))) (q (q (w 0x251417783aa805b 0x269c2a287eb1e36 0x350c1c089bf0bb2 0x1ebc5e3858f0b0e) (w 0x22c0ef88890a12 0x263422284430f9e 0x257c09e862301c2 0x1e242c5410188fe)) (q (w 0x19cc3f58b670076 0x61c0c281830302 0x257c09e8623005a 0x406080811788fe) (w 0x1fac21e8d39136d 0x4044d180b9017e 0x11fc4af81170f9e 0x45e2c784708203)))) (q (q (q (w 0x26fa080c1011355 0x26344db8ca9059a 0x188c23f895f01c2 0x4064d5810111a2) (w 0x27f408c808b0469 0x23cc223844505c2 0xcbc3f5415f8202 0x2d8c28589790a9a)) (q (w 0x11fc4af82dd08a6 0x57c4d3861d097a 0x174c48a8cc08307 0x1745858a3102d2) (w 0x40447981830232 0x12f44d5847f12be 0x57e4bb815f134e 0x60e25b81f10b95))) (q (q (w 0x339c194822d0986 0x5ac4d3861b11a2 0x46449589fd02d2 0x57c4d1848b0146) (w 0x1104222844312ee 0x57e08088f3088e 0x25e20c2cd15136d 0x17340c3c453044e)) (q (w 0x26fc20e842c83e7 0x3bac1238b2b11a2 0x3cb46a485db0bb2 0x30240078d270676) (w 0x2eec379858f0f12 0x111c220844508a6 0x11fc4af89ab005a 0x3f744df423b934e))))))))) (q (q (q (q (q (q (q (q (w 0x2b841748473136e 0x28c409880d07b6 0x23cc2228443093a 0x26ac070898d0202) (w 0x6144d3847f12be 0xb3411d89a2859b 0x268a0c2c15f030a 0x140c3d28b9b1f1e)) (q (w 0x302417e882b0b1e 0x111c22285d908e6 0x4644d5810111e6 0x2a424c423b830a) (w 0x1164280891d1952 0x114c24086210982 0x122a166c2950202 0x40447984450886))) (q (q (w 0x4dc16687ea85c3 0x26fc23f895f027e 0x268c0af82c70476 0x57e0c2811905c2) (w 0x269c25e81871461 0xb844d1805d02be 0x257c22081850232 0x335c4db405d88fe)) (q (w 0x57e02e802d09e6 0x1a3411b8b551021 0x21044db85311c2e 0x28c409880d0f8e) (w 0x13cc0af89a3093a 0xb4222844300ba 0x26da02ec10111e6 0x19dc279824d1c2e)))) (q (q (q (w 0x251423f895f005a 0x23fc0aa415f80ba 0x2ec27c89a2830b 0x110c1498af50116) (w 0x8ee23f895f088a 0x37ec22981851c11 0x18cc4444185849a 0xb36049808b136e)) (q (w 0x8ec0c289a309f2 0x23cc22284431026 0x11fc4af824d0202 0x57c4d9805d128a) (w 0x93416688f2830b 0x257c080805d128a 0xba4772423b88fe 0xd741db843304a6))) (q (q (w 0x4645568de9072e 0x404479823b03aa 0x257c12680e1131a 0x26cc02e894508fe) (w 0x6143d287f502be 0x6ec3788bba8477 0xb42208de9072e 0x251412680e1131a)) (q (w 0x26cc23f895f00ba 0x268c0c287f502be 0x36447f415f8476 0x4640ea808b1bf6) (w 0x1e9411d89a302be 0x1744a2824d030a 0x257c08088f3005a 0x1d3c55e802d88fe))))) (q (q (q (q (w 0x15043d1402d805a 0x3cc234895c80bb 0x2640bb81d281b3 0xb408d8f088203) (w 0x9246cc843682bf 0x102407841858116 0x1e12076ce2701da 0x1aea078c66f076e)) (q (w 0x286c0e941b7836e 0x8ee12b89868377 0x36243b083f515b1 0xe941d1811d0eb2) (w 0xbe41084249805a 0x9ba129c2950516 0xc7a166c545026e 0x14ec04842e19fae))) (q (q (w 0xbf60cd8d7485f3 0x6862e68dab0341 0xa541298d690725 0x151c10842538696) (w 0xc7e33787728627 0x39ca197c1370a15 0x604007800903be 0x2f0c15f43318266)) (q (w 0x134c0018ad10d92 0x24415f8e0e866b 0xc4a19bc00315a2 0xc5688587197a) (w 0x1c3438986788627 0x121c2ca83eb04a2 0xe062698003197a 0x1a6c2e284b30869)))) (q (q (q (w 0x134c2bf8335066e 0xcdc29e8586866b 0xcde0018ad1057e 0x421d5c4650815) (w 0xfd62698c030db2 0x76c07283ab1821 0x1d4418f825f04c6 0x2cfc59c80770022)) (q (w 0x4844be407789a6 0x6a40fc80d70742 0x76c1a18c111626 0x1dc3af84ab095a) (w 0x37cc36285730a66 0x54434b84e507ea 0xa5411a82af0d06 0x18425d8293051a))) (q (q (w 0xc0078b39167e 0xcdc2e082730702 0x18619a838509a6 0x844189854706d9) (w 0xe040018ad100c2 0x18626983370b82 0x1b1c181860d0829 0x1704030800315a2)) (q (w 0x1862698381066e 0xb40ea905303a1 0x6a62d388bc80ef 0xc2a131c2650d65) (w 0x5440c2905f20c2 0x3eaa0c2c08b0146 0x121c1f542659eb2 0x3f62146c381006e)))))) (q (q (q (q (q (w 0x101c208899d1862 0x12c13e42af87ca 0x22f4380896f055e 0x132c09d8903025e) (w 0xc00384870062 0x2f4c07642af851a 0x198c26b815120be 0x30ac375889911c2)) (q (w 0x22f4380896f090e 0x2fa2076c9cd1206 0x279c38985d91916 0x1d0c243874f0cc6) (w 0x280c076879d15c2 0x132c4e684a7055e 0xc4097813b006e 0x1c00189db0232))) (q (q (w 0xc614689fb090e 0x152c6368a4d1811 0x45c501858f13b6 0xc42c68533197a) (w 0x276c25384870006 0x13bc025828d13f6 0x3b62cf89e6806f 0xc0188cbd006e)) (q (w 0x45c3a28a02806f 0xdc07689db094e 0x14cc65e828d13f6 0x121c00180310b1a) (w 0x26747cc8d7e806f 0x240c2d38bdf117a 0x22c06080bf02a2 0xdc4e68235082e)))) (q (q (q (w 0xc465e858d0a7a 0x26e4380848712de 0x15c450140318006 0x20bc14884df1d4e) (w 0x29bc5af8a0f071a 0x22c4ce89031afe 0x38043248bdf0786 0x163c4f380030902)) (q (w 0x16644dc82010b46 0xde4b785a7117a 0x20bc13e8ea71405 0xdbc1708a0f07ca) (w 0x169c481896f117a 0x77c47040c18b1e 0xc5fe8a0306a6 0x13bc02580c10b1e))) (q (q (w 0x25bc1cf89db02a2 0x226413880708183 0x279c45e839f0182 0x13bc0a8896f0b1e) (w 0x114a038c5a7133a 0x15bc1f040c18b4e 0x10bc1f2870307be 0x276c75388370fea)) (q (w 0xd4c4708189172a 0x26e4100858f073e 0x279c3a8899d117a 0x280c2c385a71746) (w 0x1702076c7430e8a 0x25bc12986b30cba 0x1d0c100871701da 0x3b64dc85870b1a))))) (q (q (q (q (w 0x12ec41a80ad03fd 0x323452c842d0d3e 0x1d042bb81550cc6 0x95c01c80e10c2a) (w 0xe62e0862312de 0x349c34f84bb1069 0x1624688865d0622 0x3b43a085c10072)) (q (w 0xeb400a403992de 0xa541298835076e 0x36b2056c9b90516 0x45e0078d270cba) (w 0x1c6c04886f901b5 0x197432b847d072a 0xcb20ffc2010e82 0x7fc0658b391a22))) (q (q (w 0x8042c48117106a 0x26e44b780ad0072 0x3b430d86210e82 0xe607680030e06) (w 0x7c409081691005 0x150c501846d0bb2 0x19b42018c0f0a66 0x198c1ca815906ea)) (q (w 0x91422786b30cca 0x25bc2438251027e 0x276c48189e70e06 0x186c3118615139a) (w 0x1c4dc80030c42 0x1ac3bc40cb8012 0x1ae14a86dd09a6 0x280c4818c630f35)))) (q (q (q (w 0x1e743658c5881db 0x6240e9812118c6 0x396a08bca0302d2 0x176408b83e301b6) (w 0x45e3a089b91406 0xc1c03c83b70601 0x56666583e107c6 0x1e468883b5061d)) (q (w 0x18b401c858f1ad2 0x283c090882f0a66 0x5a40c481d3149a 0x25bc056811702b2) (w 0x3cc06b89db13ce 0x188430d86150196 0x54448187410006 0xd5426c884a8073))) (q (q (w 0x318c49980ed0366 0x96c3ce8ab10f2a 0x6e44708a03174e 0x240c0e98a0f0fda) (w 0x67c41a40798852 0xaac03c40cb833a 0x283c3f681b901da 0x1e6481842903a6)) (q (w 0x1332076caad02a1 0xfbc65386e70d9a 0x9842e98a0300a6 0x163c10084b70342) (w 0x5c30d8587171e 0x3f44f78933001e 0x6744c381050206 0x240c0c588e113ce))))))) (q (q (q (q (q (q (w 0x9da029c02d032a 0x10c46c983d104b6 0xb43fa876f10d2 0x128455683a881e7) (w 0x20dc3168b2904c2 0x3844ce815b01e6 0x5c08f811d12de 0x5a44f7893301ce)) (q (w 0x261c082810301fa 0x240c0c588e1033a 0x32241e340f3832a 0x18b42e98b290bc2) (w 0x283c2838505105e 0x273407981d1145e 0x2e3c23a858f1a92 0x39c4fd858d0b0e))) (q (q (w 0x3f40b489ef1266 0x62c470861b020a 0x14c01681951206 0x2e8c4f340538c4e) (w 0x14e082861b00a6 0x161a079c70312dd 0x3f430d80530352 0x35a41374053820a)) (q (w 0x3c07ec96f0a8a 0x10f4264411780a6 0xc342ac8b9509a6 0xdc438185490c36) (w 0x45e029800f022e 0x14c007870301f9 0x109c5ca843c81fb 0x152421084d30c36)))) (q (q (q (w 0x5c00480fd09da 0x1462029c053001e 0x14c08b40fd80f6 0x240c32a88e080a7) (w 0x240c1cf8ef6822f 0x56670e80788243 0x27ea0c5c1e913cd 0x14620cac9cd1cca)) (q (w 0x6864b787030b4e 0x5945c1834b02b5 0x14c526899d0b1e 0x2b4c5af89e700b2) (w 0x79409281e7133a 0x1660d081e903ba 0x56c0b983231701 0x95c11d8aad106e))) (q (q (w 0x16413880c90c5e 0x76c4f388e1149a 0x6840f481dd03ca 0x276c007800903ce) (w 0x3dd202cc12500a6 0x26744c38a4d1b0e 0x4940c580e102b6 0x247ef810502d2)) (q (w 0x68402c818100a6 0x3f638180fc80b3 0x9343d3412592de 0x166311805882cb) (w 0x344a0c5c13500c1 0x55a0d0c5d9152a 0x2d7c04581a9872e 0xd1411a81070de2))))) (q (q (q (q (w 0x267421f81511776 0x6ce1e580f301c2 0x4d40d985471775 0x1c440d58a028367) (w 0x1dc40d086750402 0xe5c1d683b70b0e 0x339c1268f430de2 0x1f3c198808b02ca)) (q (w 0x14c4ed80170c46 0x4cc0c089cd0796 0x3f44b780e1133a 0x77c0f1827113ce) (w 0x188c63e40fd8366 0x276c4f387f91fb6 0x3243e7418191c2 0x242c381050536))) (q (q (w 0x60430c81b3001e 0x56c3f188291522 0x3844ce81730796 0x3f409989db11c2) (w 0x2a440c0859f00a6 0xf2c0ad87e31052 0x2384070899d02e6 0x14c07e813313b6)) (q (w 0x20a4548818103da 0x4cc4ce815b0fc6 0x23840b983cb01c2 0x32602989db01fa) (w 0x25bc38185471745 0x326064812481fb 0x261c0c987030211 0xf9477541098192)))) (q (q (q (w 0x64c00780170012 0x294a092c0c9130e 0x6b463387bd0952 0xb543fc8c530b1e) (w 0x1fb43f98a211522 0x29344e68125085e 0x3e6417581df0166 0xcc1cb82371642)) (q (w 0x25bc070834b1a52 0x76c0a8808b0212 0x2409a8623007a 0x22f402989db13de) (w 0x3244c3819300b2 0xd9a019c02d13ce 0x3f40ed81ed0b3e 0x64c0078135007a))) (q (q (w 0xcc30c80c9130e 0x261c232817a8067 0x2ce76a815080b3 0x3260e8810102bd) (w 0x161a040c0030101 0x13442de40fd8252 0x33043ce881715c2 0x164c2ec81d118ca)) (q (w 0x109445e8a030b22 0x161c08c80ff0252 0x276c4f780e70b1e 0x216c4f380331206) (w 0x39e02985470006 0xf9420c8fd91339 0x3a9c2e98a0304fa 0x283c470882f0c5a)))))) (q (q (q (q (q (w 0x3fe08f81d11726 0x3fc45e85a701f9 0x25bc001854701ce 0x240c02989db0102) (w 0x20642d89e70066 0x1d92073c02d0ec5 0xb422f40fd805a 0x42601687fe81ff)) (q (w 0x1ea2092c02d1571 0xb43ac4133805a 0x56e016875c826b 0x362a0b9c02d06b1) (w 0xb47f6417b805a 0x26e016809a8303 0x6b20d5c02d04b1 0xb401241ad805a))) (q (q (w 0x6ce016881e804b 0x5c20d2c02d0349 0xb41564171805a 0x8e01680228373) (w 0xfc20edc02d0585 0xb41d941dd805a 0x79e016834083c7 0x416a016c02d0855)) (q (w 0x20dc3fa842f072e 0x101c526899d0c5a 0x1d141f28411168a 0x157c10541e98a96) (w 0x189c4dc8e051852 0x152c3a2873909d2 0x12a0f6c1e904fa 0x8cc2d885a308a6)))) (q (q (q (w 0x280c0f4827d03da 0x4820f4c5b11372 0x3654382837900ee 0x68c1aa8087085e) (w 0x54449989ef0862 0x1dc5ef899c80ef 0x732043c00307ca 0xdc2294121907e)) (q (w 0x1c746528121139a 0xf144ce807718c6 0xc426989fb010e 0x1c942d886271372) (w 0x9d203bc63f0bb2 0x14cc37385bb009a 0x1362ec85650d6e 0x128425385c513f5))) (q (q (w 0x23840fb899c810f 0x20f43fb83fb170e 0x19f4185864304aa 0x24cc4f782730512) (w 0x48641f89fb07c2 0x226409082950949 0x17643468087203a 0x2bfc4fd412182a2)) (q (w 0x4820d1c4a1094e 0x9d41f28bbd02d2 0x14cc26386e70e4e 0x20d44e681a31812) (w 0x20c0268031053a 0x16c403b85ab0d02 0x20dc3d287f50bb2 0x20c4558882f153a))))) (q (q (q (q (w 0x13600181e91d4e 0x169c19080211179 0xf422989030b32 0x7a475388370f4a) (w 0x86026825712de 0x10bc348825b0f91 0xd541f2872d0862 0x240c4ce80df1782)) (q (w 0xc01e8bdf0062 0x7f44fd883302d2 0xb1c12b8021139a 0x1fd454e8ab1009a) (w 0x3a9c41b882f1062 0x24cc4f781e90bb2 0xf7a010c5b11372 0x1b9c2ec8b2707ca))) (q (q (w 0xe7c21284cd1406 0xf144ce896f1892 0xc5f48189117a 0x122c0568d50809b) (w 0x95c398874b02a2 0x11d408c8189009a 0xc2c2858717d2 0x1eac3ce404d9206)) (q (w 0x240c4fd8f8f094e 0x46409f813d015a 0x2b2a03bc25702a2 0xe542c580690076) (w 0x151c29980770e6a 0xee0018731067a 0x10c431787990349 0x1fbc418882b174e)))) (q (q (q (w 0x6dc36d85bb11c2 0x1aec3a583e502d2 0x22450185d90076 0xcf439884ef0096) (w 0x163c4ce893313de 0x14cc2d88003078a 0xa8c016827e8077 0x210c21784331cc6)) (q (w 0x2a7432187f5101e 0x1ef441d882b104e 0x129c0d681090b6e 0x18404889fb099e) (w 0x27bc2c5847508fa 0x16442c789b91266 0x17641cf80030b26 0x1fd40ef82ca805b))) (q (q (w 0x16dc80e882b1132 0x1ac0a889fb094e 0x1440168141007a 0x14f42a38533106a) (w 0x280c2ec896f073e 0x163c277804b0112 0x267445e85b10076 0x16c401883cb078a)) (q (w 0xb422989cc805b 0x2b947c7402d8b1e 0xee08c813f0732 0xec21781110e69) (w 0x1a606583028077 0x2e5409f812f008d 0xd8400189b90606 0x18b2023c1c900a6)))))))) (q (q (q (q (q (q (w 0x1e2c4178153035e 0x3f6422a879f141e 0xe5203bc39f023e 0x3152041c33d027e) (w 0x238403b88bd025e 0x267402381690322 0x1aac2c789e7078a 0xd845b3808312de)) (q (w 0xbf448140478006 0x11e0018113008e 0x15ac11483c90e41 0x8043ad835f1baa) (w 0x38d47388d990386 0x2e541e289b90256 0xd842e58069092e 0x20d4363874b0006))) (q (q (w 0x1de02380cb00a6 0x5446cc806f0de9 0x226414284750916 0x240c0a08c23019a) (w 0x174c3a589cd00ee 0x46436384a1097e 0x20d42e885cb172a 0x279c02380cb00d2)) (q (w 0x14c1b080031372 0x320448280de808f 0x122c363806702a2 0x18dc23a8835139a) (w 0x112c1b582850d56 0x17442e5841f0942 0x6d402980031372 0x1de1e28361008e)))) (q (q (q (w 0x1dc065859f0d55 0x69a03bc119008e 0x187c41a8b950896 0x1dc481813b1fbe) (w 0x14c1b080031372 0x31540344047808e 0x11e0018361008e 0x1cac47083e50e15)) (q (w 0x35c2aa81511aca 0xdfc28381e50366 0x2a74407886b1cc6 0x17642db8c67104e) (w 0x2240168a030286 0x279c4ce89ef0042 0x133c0258475078a 0x27ec25389b90122))) (q (q (w 0x14f422989cd00c2 0xc2c585870a66 0x11f402389db070a 0x11c01880030b16) (w 0x1de023803080d3 0x279c034858f0041 0x1a602389db070a 0x11c4ed859f006d)) (q (w 0x1dc00184ef0e62 0x1b5c0a0403788a6 0xf43a185a70e12 0x1cc403b8453006e) (w 0xde034800309de 0x312402686c3202d 0x1a41e2802d1dc6 0x84018804b0112))))) (q (q (q (q (w 0xdc3a1874f13ce 0xf402389db0006 0x12ac32c872080ef 0xb9c03786811c9e) (w 0x20d404780a7160a 0x14a444c80770252 0x1d0c4fd874f13ce 0x224501803103fa)) (q (w 0x1a44ed80031372 0x240c023804b139a 0x279a037c037007a 0x1bc2c7859f0042) (w 0x1c2037c04713b6 0x273402383c50b3e 0x16da038c06f006e 0x5cc2a7868d010e))) (q (q (w 0x314c31785070366 0x283c5708ab1105e 0x4ac4818f8f0f3a 0x176408c89ef0286) (w 0x134618808080ef 0x1dc01689030282 0x273402580891406 0xc442d89e70042)) (q (w 0xdc037815100e2 0xb602389db00d2 0x16dc0868c53102d 0x1fcc54e87951522) (w 0xb2c63187ed0fde 0x407444c81df11c2 0x20d403589fb094e 0x16442c9802d0066)))) (q (q (q (w 0x8403b88bd073e 0xc442d89e70bb2 0x54403880891406 0x26744f7896f00de) (w 0x273403489db078a 0x8602380370096 0x96c17583a3015d 0x35c1f28a890076)) (q (w 0xe640a888bd1206 0x95c09f8131027a 0xdc4e6802106e2 0xf144ce80690232) (w 0x3a72010c93313de 0x38444d402d81c2 0xde30e8a0a8063 0x1b2201dc1c903f1))) (q (q (w 0x38423440478c36 0x1363a080da8097 0x6b2034c6210539 0x1ae318862f0bae) (w 0x1be22987891775 0x16ba038c2510ce5 0x18740f9407780c6 0x1de03b84bf0026)) (q (w 0x1dc30e8ed31829 0x18746d58077042a 0x21e1268bd08107 0x3a1a047c18f0651) (w 0x26428740ad8c36 0x4cc09a8815011a 0x2362ea85d703ba 0x842057cef3009d)))))) (q (q (w 0x17e428840cb8bf6 0x5c06540cd925a 0xc7206dc1e11cda 0x240a06fc5d30e7a) (w 0x37c31785030086 0xeb472082b9057a 0xe5c21987f31522 0xba407088f111f6)) (q (w 0x14244a78902821b 0x188c481411191ee 0x1e142bc8c8c8227 0x1d042cb80490cce) (w 0x10cc1cb86230006 0xba431180e111e2 0x20dc3fa81131842 0x8fc6230006))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1826930),(2,12281446446),(5,98967590600839),(8,98967590600843),(10,98967590600851),(12,14161666199),(13,140753260421234),(16,16107659378),(17,8376919924859335808025886418599970),(18,124836680667673518697365535),(21,128450951049373550557331463),(22,1085473625149415478),(23,120408737988662),(24,1008928924358934575),(25,16107430035),(27,1058466322848489614),(28,72544220150997926890684481),(29,981886983817388059),(30,12550791327),(33,16174940333),(34,123160269013145),(35,120411019985010),(36,16175005880),(37,123160269086784),(38,9298163418683137220747),(39,1058470170803470504),(41,16107921555),(42,1004403328727646255),(43,8670942605975475314822),(44,594277112176903310352794771481),(45,747804641768571413518958575622),(46,124259109331058),(48,15771811954),(52,1017930077911302318),(53,123323420558933362502926361),(55,981898528287768691),(56,6863013036624933085299),(58,9445818462457271263412),(59,14698537099),(60,5111761479097403665727651083141134),(61,119307682406455),(62,96722109187324727548977208),(64,131951261270042),(65,8670960626971927199878),(66,8265069173412978876431),(67,132503433552047),(68,139102986633330),(70,136129065544313700200468421752725126111238),(71,8191340768109532520587),(72,116561924391106),(74,119309226369078),(77,7707625169460216035147098670899272),(85,824246152782291087),(86,1058466873409249419),(87,1058456975187476648),(88,96217938223159),(89,101167352135726),(90,8080516178031825715357),(91,119311240405195),(96,1695897),(97,76473450412170705508991157),(100,1012721393689206735332954030105),(101,94018043199622),(102,9335052420823920361630),(103,100617193595030),(107,1080977170870165519),(108,123160269160512),(109,6752310067930112245898),(111,633896635002595196975002132510),(112,1581239),(113,132505648111791),(115,1823976541990764550),(116,9298140911124588765262),(118,100617260548142),(119,77380144844445568210428077),(120,9445867973462782713971),(121,16107618419),(122,127242468005662085500534803),(123,8191309245660920299662),(125,954879131560116373),(126,1841990940500246534),(127,1805998431794724936),(128,1288079526508879883),(131,116010826260627),(132,1824012830304206920),(133,2072783),(134,5192851521565710767454263555899422),(136,62266210636765099142553630),(137,16107954206),(138,129357461045743320324849679),(139,72541379050635308007047190),(143,1589893275887960094),(145,16174940336),(146,1747451636638908488),(147,139104395444254),(150,12282175623),(154,1751918947952836614),(156,7158165463546727645322),(162,9445777923460736344233),(164,1072082975572320985181528924174),(168,1425454),(170,1049463522311200918),(171,6161505285384316510222),(172,5111761487559958415194029906468878),(173,1769933346462318598),(174,1288112510515535901),(175,15089589791725851959306),(176,716152614362857526),(177,8080619774018401484914),(178,824254949747744882),(179,6973707030560253460595),(183,309519467786282299260091490318),(184,123323420671525002857349199),(189,14942272545964605792262),(190,70125962683396847773745248),(192,14942074387581001416719),(193,4766915968734585939031685747392650),(194,463044889690501092694963773455),(195,121509928059074),(197,129203287777394),(198,1139532216458084546),(202,100954161428932485282660366),(204,8375808210494687535218),(208,37782510941179012280967224),(212,6826047444147654483982),(213,1072086299564922611997169934350),(214,15052993577442018426905),(216,66497856833785376934101137),(220,5821299173575732107058574642094106),(221,2398328957551734112270),(222,8670992132375961755799),(223,127558516924462),(224,837770147750010995),(226,15168036999),(229,8892204443023065866409),(231,9298140877039728304144),(235,113811735601266),(236,85222285762590),(237,130869909614858166656557073),(238,14315123814493904920648),(241,16617317561419300461217300369379508230),(243,8356662276777069488716160027918361),(245,6825588067638672801806),(247,8892375601248845799566),(250,264946674421302480245042307086),(253,1135039612081340531),(256,14564294850),(262,1630431714076123171),(263,873790146729820294),(265,873796743799586950),(266,124804368777350),(272,14905419600110310195234),(273,76473413581743948660539586),(274,1139531116812189810),(275,121510599205058),(277,1080969475833340048),(278,995415927595483293),(280,8560298157134755078259),(281,1139532215182966941),(282,13892763790),(284,71335294322393143039049866),(285,131953677688890),(286,1324087980348211239),(287,1324087979945549830),(289,7600923335263932358715),(292,9135110085129285127290090397403358046497045331978),(293,8892172917275381571719),(295,9335137975471468421265),(302,1139543208487010334),(305,1049441529864052905),(306,6863017558367844589683),(309,76472749431397802879500442),(312,1080987069696835665),(314,14020088509750865256508),(316,12282290222),(320,10994736881380184383498),(326,15771689074),(331,810744701695393960),(332,810742502202146832),(333,55314813283370765346365466),(336,842273747646120104),(338,100617126264878),(340,1153060607593226421),(345,16174915760),(346,824246152782233734),(349,37782879758955350617096239),(351,1058465223135477874),(354,1157553209889710246),(356,71032730763038616022532234),(357,11807051246232075247672),(358,120408805425299),(363,1085496716571304103),(364,6899906535768945041562),(366,13893034119),(377,37782289463144991978414102),(379,6863013050369096867955),(380,986404330562715842),(383,8634008573885799587975),(385,120406859235442),(386,6899906541266771706006),(389,98967590625448),(390,1017933924792713330),(395,37782289463144991978414094),(396,113810125013131),(397,87420772114478),(398,9298167939323516395550),(402,8670987648569691291822),(403,139103992987762),(404,8191340768109532520602),(407,120410416275603),(409,101167352111155),(412,986388384623804530),(415,100617327632498),(419,837768498751094899),(421,102816686727315),(422,842272097640358027),(423,27808651491859996669722653),(424,139104395919573),(426,14020966716625669070901),(429,559605119523002516699394130034),(431,986407079878688882),(432,14698569842),(433,1974327),(434,1139533316036722869),(442,56524108173030384145260559),(443,73753035258635561605455986),(445,1085484072456175761),(446,37782289463144991911305242),(450,1843314),(453,828762947891413043),(454,932356186560405638),(456,132503232151720),(461,8043708259925788049435),(462,10588994084000791715866),(467,833266548525621398),(471,132505648365737),(472,70730351783723065270427790),(474,139102717927605),(477,623994324019910607679446466694),(480,927828394523099279),(481,8375799207145401213042),(486,6863013051470286495859),(490,1135039612953428139),(491,4746638510286148668743993016926222),(492,842273747377504403),(493,130872972157190267312922638),(507,510087820219908679208912601166),(510,6973711529761297465501),(512,98967926169768),(513,1049463521841455254),(514,6899906535768945041547),(521,995415927192526962),(522,124259512238194),(528,124258908258418),(529,633901773675279393490155708573),(534,98967590600871),(539,810745251450986638),(540,1085486271412109426),(541,1139522868931395765),(553,1769679),(556,1139539912234213546),(562,1080983769818849307),(565,13893206210),(567,16174932162),(571,179225227747334),(572,94905288935630121780789279),(577,1058459724100780146),(578,309519770017737202917385166862),(583,3579082724898160951313),(584,1139543212648267957),(587,128107802738802),(591,981883686357368922),(593,1080977169930641423),(599,12175328513094859710474),(617,15772442738),(618,9445737369073656053911),(627,77379812717469553256628376),(633,15705333875),(645,120410416005267),(646,124259311173767),(663,1008923428546789520),(666,1139533313754980521),(676,120410684416114),(680,16443416690),(685,37782510941179011878084630),(686,9445868000403233865843),(714,129208187142258),(718,12215115830),(720,1153054011597332646),(722,100617126535338),(739,549711876443407409131537268882),(750,37782879876059936313393181),(751,120411020378226),(756,837770146676269171),(766,842269349196906635),(769,8265145753303577247900),(796,119860660609139),(798,122059683815566),(800,23757406307),(825,6863013045421294633075),(826,131953476337832),(828,9445831973256153186418),(839,873798944634888330),(841,1445724207648178268),(842,309519770017737200168606097422),(852,1562817794536857656),(853,120411019862130),(855,101167352160403),(856,7711175922004307189774),(857,102816686727334),(876,124257096343666),(882,6863017558368448749683),(886,1675407238955171892),(888,7785363769252576936051),(906,120960977551474),(921,107214867447922),(932,1135039611745755251),(933,842273747041992818),(941,139103791939698),(947,15089887040847405711394),(948,1135041810433212531),(949,3481903),(950,3514655),(953,129208186880114),(955,12282282137),(956,76171182131347188388020378),(957,3350797),(958,3481873),(959,77380587570801988662214844),(960,3547409),(962,9445868000401086120051),(963,3350805),(964,981904029939548275),(965,3449113),(967,57491443542417847953778846112267059206),(969,3318043),(978,3547423),(982,100617260703894),(985,3186983),(987,3350823),(988,3186987),(990,3350827),(991,2398346971951317467150),(993,810742502202212376),(995,3547439),(998,3350833),(999,100615985512590),(1006,3383611),(1009,129361814882671981649944602),(1011,2515266397298923014271456770277404),(1012,3350845),(1018,3547457),(1019,3187043),(1020,12987588811659330461784),(1021,3187015),(1022,3318091),(1026,101167352062102),(1027,224305204486150),(1028,80273610948709),(1029,3383631),(1031,3481935),(1032,16175169712),(1037,711649014735487006),(1038,8892389116998751461521),(1041,86445796872658863465807886),(1044,3514715),(1046,124258102993071),(1049,12765628834750780792858),(1050,131951194357894),(1055,3383659),(1060,8670951612624034693288),(1062,1139533315029967005),(1063,12765561280206010277919),(1065,3416435),(1069,225),(1074,14496817287),(1097,9335056922773676286121),(1098,1004401684494221390),(1134,810742502202245148),(1157,1139543212715376828),(1160,130304208887976),(1161,837749804301860922),(1166,67103057766500568564744331),(1168,927821796849270862),(1171,127558315458711),(1172,1008886590141939808),(1174,122060556427459),(1182,7158165463545855164550),(1184,927828394320977935),(1189,8891893646813913686075),(1192,1945599024791339022),(1194,9298244487324787671212),(1195,139102986633397),(1196,15571108047),(1220,1360182748199043086),(1255,1974467),(1273,1139543211641249949),(1274,139104395919529),(1282,8892204445222357557421),(1287,3383583),(1289,594278926414552331282430550159),(1290,1288079525166702614),(1291,6420237140058287759494),(1294,8264979067335235330075),(1296,3383599),(1299,3579064711049407315982),(1302,72538648572195291275821096),(1317,873798944836411561),(1318,1080983767806124125),(1320,1080969474154668091),(1323,1288079525166702606),(1330,109962371203209),(1337,1153060609203740843),(1339,6604497364079528575018),(1341,1414228693312036890),(1342,1771099121151404851214),(1343,127558516924591),(1344,132506319249583),(1348,2398346971950243561486),(1350,4612208495364301094992),(1351,7600900817820719300686),(1352,3514721),(1356,235859270705244),(1357,58639839069355527435075730),(1358,3383643),(1361,3416379),(1364,986388934379659398),(1368,3416445),(1377,103366643826827),(1379,9298140884736309698590),(1381,8191178609932020826246),(1384,14899765398),(1388,2398346971951317434382),(1392,3416411),(1393,16913342588),(1395,1085484071449370769),(1396,8634076146574324023435),(1397,2951834874649078087694),(1398,132504440135849),(1401,127556637876399),(1402,100617059385486),(1404,139102717911193),(1405,1597606),(1408,8265123215508995563547),(1412,9334975834338937225364),(1417,1135030266030686301),(1427,4612208486566060326968),(1428,1135039057962475613),(1433,8633913992245169733770),(1435,1288072926217846801),(1436,129207784136843),(1454,1080943079768596527),(1462,7084401006900703273116),(1471,8191345281055680061597),(1475,123617277192009961460531234),(1482,999919527894032538),(1491,1441220604597829661),(1496,633898146455013130037752103085),(1497,8892389092256384262289),(1498,3579064710499651502097),(1501,14094557334),(1502,12765709902292852490266),(1509,708169410360627974136431861807),(1510,4612208495364301086808),(1515,8891893646813913686076),(1517,193528073035868),(1519,1818817),(1521,96768768655499),(1529,626468692314013048385370931338),(1531,9039467605451239817296),(1534,2072798),(1537,15168102569),(1541,124258706907271),(1542,16376537304),(1545,94904624852840169098043423),(1547,9335110969817562456221),(1550,1974494),(1552,100066162270238),(1557,1288072926217814033),(1558,120410483581133),(1560,1080983767805583387),(1562,76171218970774547891298449),(1565,118760544657558),(1577,1585320401255915597),(1591,9298240006267967611082),(1594,455617246170867498827846647839),(1596,1843407),(1606,1153049060238074006),(1608,16175087817),(1610,1851593),(1614,15168102535),(1617,122059885043847),(1622,8670969634721742938251),(1638,103916131229846),(1642,95662813470735),(1647,1044959370579132584),(1651,14899814550),(1657,129204093018158),(1658,1085470326144581777),(1660,15168299209),(1661,122060287697031),(1662,157240564899854),(1665,91282754872004453815599118),(1667,132505648160937),(1672,140751985369257),(1673,1441220604597854264),(1675,1441220604597854256),(1683,842273746773524627),(1684,102816619479187),(1687,76473450425678205386334362),(1688,842273747780214938),(1690,9445872505652396794013),(1691,7084346957107501006992),(1698,124258706972807),(1701,140751985254553),(1702,819754099772031030),(1712,104576031436796394391986205),(1716,131953677492362),(1723,1058470171138973835),(1728,1058448728716075162),(1729,37782510941179012280967216),(1732,117269494144196338226946082),(1734,107214666096791),(1735,100954161428869262558674958),(1736,29319808829428677921341469),(1737,1441187618846318617),(1738,122105197422654854925770786),(1742,1058449279075868826),(1751,3579064711052628934670),(1759,1288079523287638030),(1762,1360178899908419598),(1764,132506117669015),(1766,12322861933837510909966),(1767,8265082710607321956496),(1771,9298023808193931911324),(1774,873796744135131270),(1780,101167352111254),(1783,129206643695786),(1786,8043483056850581823504),(1788,1135039063399309484),(1789,15168299174),(1794,633901773675225360191439995036),(1796,15570952358),(1800,56523849801464234482458638),(1803,16175087782),(1806,1080966175754780699),(1822,7158183480145401471149),(1824,810742502202261534),(1837,7158178974346951868550),(1840,101167352119471),(1842,12322906976431257542670),(1847,124258706989203),(1858,1085496716369977517),(1859,8670969634721742692491),(1862,101167352119342),(1863,130303873360038),(1864,76171182131329593450250374),(1875,1585335794821455960),(1878,1288061931101593614),(1879,139101174415414),(1898,101167352135855),(1904,62266173752288553118916752),(1913,124806650757288),(1934,15570616455),(1937,140751515754680),(1944,9482761490200591196299),(1948,86869069873182),(1959,14966014030),(1965,819754099772031091),(1967,123157517066336),(1972,1008905284121591904),(1976,827014676003959742973000204302),(1980,3579078221848289452046),(1987,14497095849),(1991,1288072927291629590),(1994,122059751022787),(1996,1080969473349263407),(2005,6863017558368784269427),(2007,12766061180315008196639),(2009,14899937475),(2024,3579082725450198745136),(2026,1080992565912002603),(2028,2398346975798534291481),(2034,100616723611694),(2047,132506923172013),(2048,1085496715094909101),(2063,130304678666394),(2066,96768164479022),(2074,8892312527214696603738),(2076,15637856310),(2077,16174784685),(2094,1153054009718022289),(2097,824254950418858126),(2106,127556637876270)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576232 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc54610810d0091 0x163c284890310f6 0x1d0408f862d0c5e 0x188447b861b0006) (w 0x43630a862311f6 0x8bc333825d0f09 0x188c00187411206 0x10cc025411f872e)) (q (w 0x20dc3fa8c21023e 0xc08681110c5e 0x185431188fb0c42 0xaf406f410d85d2) (w 0x97c0b340df8572 0x104420d8e4104ce 0x97c13489268223 0xd943118e41019e))) (q (q (w 0x176c46180df0222 0x174c00188fb11f2 0x186c086831d0e82 0xc61086150c46) (w 0x181c21d40df8c46 0x2012086c41b06ca 0x98c44941118af2 0x1d041db81110e46)) (q (w 0x13cc64a82228223 0x188c0938112823f 0x4861ae80da8227 0x16941268e610526) (w 0x39845f18120824f 0x48606f85a5049a 0x188c47a83b70395 0x40042798a808253)))) (q (q (q (w 0x4ac0908e408257 0x48631180030252 0x2552094c3b71869 0x4ae47a8e41075a) (w 0x3034346850317ed 0x2b9c2cc88110246 0xbbc43d81290256 0x37c47a812102a2)) (q (w 0x185447d861b158e 0x3844788113120e 0x48631189030c46 0x4a615982011819) (w 0x188c00181211841 0x1b9c34686928243 0x12c09488110866 0x37c47a80031842))) (q (q (w 0x185447d861b158e 0x4843118113120e 0x4ae3118903072e 0x83c1f2804d1585) (w 0xd2c359843104a2 0x360c41b88ef0fea 0x48447c88f50c5e 0x23ec0898ac7120e)) (q (w 0xc610804b0256 0x44e31186150c36 0x44c28181231205 0x12206fc62301be) (w 0x44e4e782b30402 0x4a2090c2a90219 0x4ae08989cf06d2 0x1d0413382690289))))) (q (q (q (q (w 0xac415c83e0825f 0x197c16b84f28267 0x38c2bb82010cc6 0x4ee33389cf0006) (w 0x36a09fc3a71bd1 0x934141828f0542 0x21c14b41458b4a 0x1c0c4b1813b1496)) (q (w 0x3bc31089a50006 0x54e310861b0e82 0x30e20d82330185 0x13cc3818a8112c5) (w 0x54e310800302a6 0x1ce42d2840f16d9 0x3843a08a730846 0x27320b3c24d1d1e))) (q (q (w 0x17f434741738c42 0x8bc00183931f56 0x54e0a981728313 0x2c244e5827317e5) (w 0x3e460983d3112a 0xc8c1ae800f0206 0x3d3c1ca83930ce6 0x3c11c40f992f6)) (q (w 0x10b41a3869d1a6a 0xc3a08383021a 0x3eba081c61b0c42 0x1a7469a86870ba6) (w 0x40c1c783ad085a 0xb3c139827b1396 0x1f7454e80f9046e 0xe9421987ed1442)))) (q (q (q (w 0x27446ca82210a6a 0x90c1f683e907ce 0x247c4e389a50e82 0x1c0c4b1805501c2) (w 0x114458897b0736 0x186c00180df1e9e 0x27140a981510c46 0x2732081c6150c42)) (q (w 0x31d41d6842d0086 0x1c0c4b182470a06 0xba409189cc82e7 0xe543ee8a7a8323) (w 0x64421881730fda 0x1f8c548806b0a06 0x46c0af81810206 0x15448f89c70232))) (q (q (w 0x25ec1cd870312c6 0xc7a780451162 0x18844e286230c36 0x54406f80970c2a) (w 0x37244e6417382a6 0x90c3ce8aa301f2 0xfb44e8853501c2 0x5cc0e8876d022a)) (q (w 0xe6c381896300aa 0x54c0a8804512f6 0x188400180df138a 0x3e630a86230c36) (w 0x1be4336884d0121 0xed438f8723085a 0x68e3a08579070e 0x16fc60985d7095d)))))) (q (q (q (q (q (w 0x60429b832b109e 0x3e40d181030ffa 0x90c1f689d10a6a 0x1db45518ae1022a) (w 0x25c0b981d10f3a 0x154070891f134a 0x25ec1cd870312c6 0x186c00180df1e9e)) (q (w 0x27140a981510c46 0x1aa07cc6150c42 0xbac0c887670a06 0x40e48f89c705da) (w 0x27441cb810d1f55 0x345c21982370486 0x364c08182d30862 0x283c3b587ed105e))) (q (q (w 0x15407c8a570f42 0x25ec381896301c2 0x3d3c4d280df0006 0x1144588151138a) (w 0x3e6310861502a6 0xa7c39282490fcd 0xa84028804d0236 0x91c4908a9b14fa)) (q (w 0x1acc1a5823704a2 0xf941cb83a3074a 0x269406f84310866 0x114458891f138e) (w 0x54402a80f90796 0x185431089c502a6 0xb642438a8e809b 0xedc48888d50b12)))) (q (q (q (w 0x4a47bc85610ace 0x372409581131022 0x22344e6850306f6 0x269417482ef0322) (w 0x18844e280551e9e 0xedc16c41158c2a 0x5a411b82730d66 0x74c41182d305a2)) (q (w 0x1343f68a0f1442 0x3d3c06f8623022a 0x54c02281510c42 0x16ea026c0f90c2a) (w 0x100c60b853301d2 0x121c332866309e6 0xf740b48a8f0706 0x3d3c30d800305b2))) (q (q (w 0x1a3c2068615138a 0x225431089a5069a 0x32a074c3ad076e 0x8dc3328d29090e) (w 0x9cc14582cf09e6 0x544001834d01d2 0xedc44a8a9d1442 0x13440f14115875a)) (q (w 0x18b431785bd03a2 0x2a7450785db02da 0x5ce3f98a910fda 0xb3c547827305b1) (w 0x1acc11b8251048e 0x28840a88621022a 0xedc48880e8822b 0x27341a481131022))))) (q (q (q (q (w 0x235408a82e90206 0x1fcc54e8a9102e6 0x247c4e38f4f0fda 0x15407c80451162) (w 0x27430a8621138a 0x54406f804d012e 0x1434547409782a6 0x13cc3b48567203e)) (q (w 0x93c1bd88110252 0xba40c889cd1766 0xedc1d68433112a 0x3e44d28003072e) (w 0x250430a89c500aa 0x54c0a88621009a 0xfda026c0970c46 0x1acc1a58251048e))) (q (q (w 0x13607c8621009a 0x188c30a81530c05 0x258a026c04d01c2 0x1884001804d0e06) (w 0x15626a8faa809b 0x417204bc1750269 0x13cc648409d8e82 0x30e00184910186)) (q (w 0x372404e8c8d0721 0x2763a086670086 0x1d0469a884d023d 0x48433a40e98006) (w 0x1fe450180e90222 0x3e630d87411372 0x27cc08880c30721 0x2744458df5039e)))) (q (q (q (w 0x18b475385d301f2 0xe4204ec61b0286 0x10c6e48c8d019e 0x30e3a081230cce) (w 0x27c08d808d0f1d 0x1e3a046c1d303a2 0x5b46df80cf813e 0x33e06781d281f3)) (q (w 0x201a081c1430185 0x7546c7811d02be 0x8ec69881850072 0x3640b4817908ca) (w 0x37c026810101c2 0x1854311861b1266 0x236283808c8203 0x234080c1011861))) (q (q (w 0x2a7408189331132 0x20dc41787a51016 0xc2818507013a 0x23602680df0c36) (w 0x34c40c280390329 0x5a40bc84650476 0x37c30d86230c42 0x10dc1724039809a)) (q (w 0x4640a8824d027e 0x289c0e8808b0146 0x27631888370f4a 0x226404e80391861) (w 0x36430d804d01be 0x20bc405861501c2 0x40ec0d840398c62 0xd440fd83910ada))))))) (q (q (q (q (q (q (w 0x32342cc8d07181a 0x273c3338dc906f6 0x45600187410186 0x444078411f82d2) (w 0xa2c1ea40f18e82 0xe4416c81331a5e 0x222c4428d3101e2 0x37c0b48179023e)) (q (w 0x7bc1c841218006 0x5448318667010e 0x74404580a30232 0x13406f8121144e) (w 0x18c441b87a50286 0x3c467a8304810f 0xec3338dc9191a 0x50c3a0809d02d2))) (q (q (w 0x186c00180df009a 0x373c74281508077 0x28c44b80f10532 0x36fc6b08c8d0912) (w 0x30c3338dc901f2 0xec43e8df510f2 0x1e9454e8039010e 0x2343188837105e)) (q (w 0x186c31080030e82 0x18540a1804d01be 0x2bd420082e48073 0xee09f9063049a) (w 0x51c06a408782a2 0x199c579408d8866 0xbbc0a8809d8476 0x123c27b8475011a)))) (q (q (q (w 0x16d43fa87811016 0x36bc0bc8837105e 0x14240498bb50c62 0x36402680df0072) (w 0x3bca01cc61501c2 0x71417b824b15da 0xb945f180c7090e 0x54411d824d027e)) (q (w 0x295c17482ef0232 0xc3d281491856 0x38406c86230c42 0x13404980d10c2a) (w 0xbc4039408d81be 0xfc3be80d501a6 0x1fec59b84770f42 0x12a409285b50ef6))) (q (q (w 0x13dc629862f00d6 0x3de440988371b9a 0x142404685090126 0x38406c804d01be) (w 0xe42c985910c2a 0x3b5419180f4807f 0xba421983970296 0x283c3f6824d05ca)) (q (w 0x4d40e885370f3e 0x28c04c815103c6 0x164c0ee85d70116 0x5dc04b406b95d6) (w 0x7743fd847700d6 0xc8c36a406b8b26 0xe5c1d18ed50dda 0x1ce16981bb02a2))))) (q (q (q (q (w 0x13cc1438127015d 0x20b473085a504da 0xa02046c00315e6 0xbac16a8d951b26) (w 0x1cc174808d02a2 0x12842d985b50c82 0x13d473284750052 0x1dac40787ed09ee)) (q (w 0x1e743d08a0f10a6 0x404f811d03aa 0x13407080d900d6 0x176430a800301be) (w 0x7743dc87f70212 0x164c2eb80ff10aa 0xe42014c0390b22 0x2314088824f12ae))) (q (q (w 0x246449d893310fa 0x174c2ec85db0052 0xa601c803f0b1e 0x37c30d81011131) (w 0x20bc40588370f4a 0xeb440e88dc80d7 0x237c3338d070092 0x3e4035812110f2)) (q (w 0x163c0a18023019e 0x13401c803f0b26 0x20dc3d2800301be 0xa4317882f153a) (w 0xeb440e83908047 0x8343338d070092 0x163c011893310fa 0x20fc0268039007e)))) (q (q (q (w 0x8e014862f105e 0x9cc14583d3130d 0xed4424869d0d0e 0x40c4fd8a031a22) (w 0x1b2c36984a10136 0x2ac42dd88330b7a 0x3243ce8aa315c2 0x6b4281858f0e82)) (q (w 0x164c01186290a0a 0x37c02680390b22 0xa630d86210006 0xa0421982d505e9) (w 0x1ae10d82170746 0x88454482ab0e59 0x283c3f68355170e 0x1ce0ea879d1562))) (q (q (w 0x1cc1d28041029d 0x2ac43c38355021e 0x1fb43cf878b0f3a 0x1aa020c1d5141e) (w 0x7c00e84f9094e 0xa9c1ff8357029e 0x3a3200ec433085e 0xaa00fc2e91b2a)) (q (w 0x54411e809d08ea 0x7c21882a305a2 0xe8c1d2814d0442 0x1fb4020801d072e) (w 0x283c3c5876b101e 0x27c0ea879f0f42 0x5d40b6815f01fa 0x1c0c014817902ee)))))) (q (q (q (q (q (w 0x37c07080d9007e 0x42431486150006 0x1ef43db85930b22 0x14140d687e90f9a) (w 0x7601c804d0046 0x140c00e80c31265 0x2a3200ec1430046 0x140c4b9868d0bb2)) (q (w 0x99c1d789f51022 0x303402484e70dce 0x39a00fc96f2072 0x10a400f40238236) (w 0x7404a81430e82 0x25ba00fc0030e06 0x337a014c0950092 0xadc27980dd05c6))) (q (q (w 0x15744088fff0a5e 0x25bc81c802d0086 0xa41de8d4d0e82 0xc38180951f0e) (w 0x36475786150c42 0xc381801d003e 0x1c3c0c4401d8c2a 0x8bc1268a7f02ce)) (q (w 0x76c41b401f992a 0x38c317888f02a2 0x20442e98227206a 0x127c81d86a31216) (w 0x37243338503191a 0x1d0408889db0186 0x248c4d4814301be 0x1c0c00e89650096)))) (q (q (q (w 0xa630d86150006 0xe0c3fa83dd00f9 0xf5427b8e171026 0x207481a847509e6) (w 0x15743a4852f0b12 0xe5c4ef804b009a 0x188400187410f0a 0x40ec11786150c36)) (q (w 0x1a1c279402b8a06 0x2ec432f86a51a6e 0x15dc100837b016e 0x30c6e4802b0b32) (w 0x186c4d480030e82 0x544051822901c2 0x50c4ed80df009a 0xa4001870312ca))) (q (q (w 0x276a015c01d0c36 0x74015802d8cce 0x29dc4be402b8c36 0x5145f1827301b6) (w 0x1854025861b0b4a 0x4ec4ed4039849a 0x9340c483970072 0x25944d482290056)) (q (w 0xa44ef80030e06 0x152014c01d0c36 0x1d041268de90d66 0x13541c9402b8006) (w 0xb464640398e82 0xb46e489da805b 0x127a016c61b0e82 0x2594014802d01e2))))) (q (q (q (q (w 0xc3818143003a 0x2c404401d8c36 0x2e07880150022 0x2f342c780491459) (w 0x16646668e048023 0xed408686fb0af2 0x1d041d6801113ee 0x116c32589af0c9a)) (q (w 0x115c10f8219043a 0x744b489d508ba 0x185430d80030e06 0x236c35880c28023) (w 0x37c100884d145a 0x87422d89af0286 0x117422b821f0432 0x25a4008800b13aa))) (q (q (w 0x186c001801d0e06 0xa402489ee8053 0x37c01581510146 0x743818969009a) (w 0x55c2d040298006 0x1a8c408877f05d2 0x28c51680c32076 0x50c02680df0e82)) (q (w 0x86410e845b135e 0x12c22e8457043e 0x1c0c4b480110016 0xe5c30a8003003a) (w 0x3bc4f740298052 0xa40a8801f09e6 0x4400589af0e82 0xc00e870312d2)))) (q (q (q (w 0x30a005c61b0c42 0x21c45168a9117b6 0x2c4fb85d90e4e 0x115c22e896913aa) (w 0x116c10e8219043e 0x1c0c00e864d0c96 0x2e30d80030286 0x185402283b90055)) (q (w 0x199c64687848023 0x4400187411b92 0x2c0088725117a 0x1dfc81d842c803b) (w 0x3c8c35c8393191a 0x30c6e486670226 0x744608111117a 0x2c00888af0e82))) (q (q (w 0x174c1748fd0803b 0x1a8c281890b1022 0x185402580c32076 0xedc1d687c3072e) (w 0x22f4008800b003a 0x21da014c0110016 0x76c05181d3023e 0x227c41b81510f4a)) (q (w 0x22ac1fc862f140a 0x40ec4a58bd70a06 0x23042ec88bd0186 0xeb41db87c30052) (w 0x22dc45188af003a 0x186c02580111166 0x2c02680df0c2a 0xa66c789da803b)))))))) (q (q (q (q (q (q (q (w 0x3a2016c7031151 0x232c57c8d4d13e6 0x174c2ec85db12e6 0x1d046a5896512c2) (w 0x186c0018703012a 0x3bc0458f70807f 0x1d044b7903903de 0x1c8a020c70312ca)) (q (w 0x1047ad83bf2072 0xfc317882f1016 0x1d0438180951a96 0x2c00e802d008a) (w 0x1854310861b0006 0xc24091896e807f 0xc005802d008a 0x140c28488830c2a))) (q (q (w 0x74026803f12de 0xaa005c0030e06 0xf3417d8f69075a 0x1854001870312ce) (w 0x13cc00f401d8016 0xc5c7b489eb050e 0xb941cb83ad0116 0x93401585a51496)) (q (w 0x259c0708995135a 0xc06f89d30e06 0x7e30a800b0c36 0x6ec016c3970055) (w 0xba400e88910126 0x3844ca8179003e 0x274c4bf870312ce 0x186c00180df009a)))) (q (q (q (w 0x3eaa00ec6150016 0x6ec11b83970072 0x259c070899505a6 0x1e843b580850e06) (w 0x5e400e81511796 0x13406f89d312fe 0x188c30d86210006 0xf5a00fc6150016)) (q (w 0x140c078817d103a 0x2244061812b0cce 0x7c17482ef13ce 0x740a88045010a) (w 0x1c0c4b380e1132a 0x1884001897f02f2 0x2c4e980df0c46 0xf5a00ec6150c36))) (q (q (w 0x279c0618fff0a06 0xc00880f11ed2 0x1854311861b0c42 0x4ac4f340118016) (w 0x4630a800b0022 0x1144f381151121 0x3844ca82c705de 0x2c06f8b0102d2)) (q (w 0x3da200fc6150c36 0x54452583fd1c7a 0x2c0469889ad003e 0x186c00580df0c2a) (w 0x4600e801102d2 0x7e7b4828305b1 0xa2c49484f31939 0x3c47b482d9069a))))) (q (q (q (q (w 0x26540018e110676 0x18545808d3101c2 0x5a430d800b01be 0x292c00f4039803a) (w 0x2c04698803902a2 0x26b406f861b02d2 0x4430a800b003a 0x398411b8988803f)) (q (w 0x1e841cb876b0d66 0x4400f81d30376 0x3844ca801d01be 0xa92008c6150016) (w 0x37c008808b0146 0x18540018f5f009a 0x371435940118016 0x6ec3d083970ed6))) (q (q (w 0x259c018803903a6 0xc0a880850e06 0x2c06f86230c42 0x44174801d0c2a) (w 0x1fb40168432803f 0x7c00882e9141e 0x185400580e1132a 0xdd467e8132805b)) (q (w 0xac09783ad1ed2 0x7402680df049a 0x1854005801f0022 0xc0058f5f005a) (w 0x12e419440038c2a 0x30ec3c4858c8017 0x99c20040118006 0x2f7a00ec2e505ce)))) (q (q (q (w 0x6641af401f8006 0x632015c70300f6 0xa0c0a8402d8cda 0x224016875a8063) (w 0xe650e89d2805b 0x5c22680cb0d15 0x1060298834807f 0x10e104820705a9)) (q (w 0x19ca022c1190535 0xe5c19940498782 0x1e7455182f308f2 0x5e41f68045142a) (w 0x12e1078dfa808b 0x85405d83b115e9 0x75c00182ff105a 0x6f457a404d8902))) (q (q (w 0x22c51340558076 0x1ce054883480d7 0xee12680490075 0x12628285e30c5d) (w 0xe8c3b381ad02e1 0x365456c407d8092 0x2161d283a3047e 0x2a4402481e302e1)) (q (w 0x1ed40428d130fe6 0x4740af815b01ce 0x60c194408587da 0x125a044c0031d0e) (w 0xe246ee87731672 0x134c030828d082a 0x1ae281806a811b 0xc23d851b09f5)))))) (q (q (q (q (q (w 0x172c00582f88127 0x1bc2005c003031e 0x1f468940978b02 0x2cca04cc7ed105e) (w 0x572036caf500da 0x5ac2f3829b0372 0xcbc107409b87da 0x2766a280771bf6)) (q (w 0x27e12682651279 0x171c75685d30371 0x27bc02988e11c3a 0xc0e480a31266) (w 0xc3a140a9939a 0x2de2ed834e815f 0x74a011c11d0045 0xc60e40c38372))) (q (q (w 0x3261f68ad8818f 0x10e2065c00317f9 0x10c0d540cf875e 0x7ac7d540438f8e) (w 0x154174822b0116 0xec53f81191dc2 0x29fa01dc1c9049a 0xf3a01dc03b09e6)) (q (w 0x335434a40d18716 0x280c4c383ed008a 0x3cc4f389db139a 0x5ba069c0c70196) (w 0x280c022815101ae 0x279c4ed89870392 0x11606380d30196 0x13c41bc86a91779)))) (q (q (q (w 0x280c1ce8a57142a 0x276c4c389cd02f2 0xde42ad40d392de 0x261c4b78a030342) (w 0x31c4ed80cb01a6 0xdf44b340d3808a 0x25fc4e9803913d6 0xe6065804501a6)) (q (w 0x3c72022c3ad0d5d 0x31c4c340d384a2 0x30e06188e081ab 0x8b40ac40d99c3a) (w 0x2ca403c40db8ba6 0x1c6406840dd9c3a 0x33ec0e9879d1546 0x2240208d6902d2))) (q (q (w 0x72406d80dd0016 0x2b8c1f6866d0cee 0x1540a840898006 0x1964044808b0146) (w 0x2ce463785cc8113 0x22464e8e910986 0x152044c00300a6 0x70453f8835014e)) (q (w 0x283c37381e680ab 0x4641c38f8f0e42 0x168c23e8ce70cc6 0xc33b85d3045a) (w 0xee02a803a814f 0x2b40478489014d 0x8c405188bd01ba 0x20d4261803b02a2))))) (q (q (q (q (w 0x72402989ef1406 0x22400180d30cee 0xe406580c701aa 0x1134637892c8077) (w 0x31c01c803b08a2 0x1b201dc0030196 0x8b454485c90116 0x46447082e9031e)) (q (w 0x19cc1f6809b17c6 0x24cc4f78ae3106a 0xc126866d00a6 0x9340e0882d012e) (w 0x8b406c405589e6 0x27bc49981c90ba6 0x387459480c280db 0x2264f789330392))) (q (q (w 0x14c0208d6900e1 0x21608d808480e3 0x1b4044800b00e1 0x1540a880a30cda) (w 0x35406380cb0076 0x283c04c40558072 0x21417682eb1f1e 0x22f41f680510f7e)) (q (w 0x27bc7ea8a0300e2 0x8c405183711266 0x1b62798a7f02a2 0x3400980171069) (w 0x32c01d806d00aa 0x273406380d50072 0x3634210403b818e 0xd84030808d09a6)))) (q (q (q (w 0x334112802c80ab 0x26c0a8402d8006 0x2a449989ef1406 0xb41b0841311c2) (w 0x2ba4020406d8392 0xd8465180c700da 0x20d202ac00300aa 0x1540098017139e)) (q (w 0xec00183611946 0x1b9201dc03901aa 0x31c4f34055876e 0x169c0a0403b8076) (w 0x3400b8ad11f66 0x31c4b7406d8006 0x216381803b00e3 0x1b9c5938373022d))) (q (q (w 0x2ba41bb85d30826 0x177c08c82150cae 0x134c1b080470d56 0xb450183ed00a6) (w 0x5a47ec40478006 0x169c10088bd172a 0xd8450183ed008e 0x261c00181c9005a)) (q (w 0x1ccc017830d018e 0xb6042803b0072 0x3da017c2150095 0xc31e84530b32) (w 0x11e04a84528073 0x2b44017404b8e06 0x14e00180770a16 0x6600c8ddd0841))))))) (q (q (q (q (q (q (w 0xfa042c9cf08dd 0x1c5201fc00d0026 0x22661684b109c6 0x11847ca8a130c79) (w 0xe2046c00308c6 0xc2c5408f8c72 0x25e00185cc812b 0x2b2a04cc0030b0d)) (q (w 0xc651409b8006 0x29e0018cac8147 0x2dfa054c00304d5 0xc48e40ad8006) (w 0xe0018ce68187 0x542066c24102a1 0xb1c06240bd817a 0x3461638a16818b))) (q (q (w 0x54206ac2df02a1 0x2ec0a840d985b6 0x36e16383248177 0x54206ecf3102a1) (w 0x36040a840df9b3a 0x39e6bb815081c7 0x1a2061c2c70185 0xb1c1ad4069858e)) (q (w 0x2c6058815081d3 0xb2202bc05702a1 0xf640a840ef858e 0x3d6163823081e3) (w 0x54207bcc0b02a1 0xb1c241403d807a 0x3f60b2815081f3 0x54200ec01d02a1)))) (q (q (q (w 0x27c0a8405580aa 0x1360268150813f 0x3a201fc451007d 0x134c14680610316) (w 0x39c00c806081d3 0x3e4073c4d301ee 0x3de38183710e66 0xb407fc01f1339)) (q (w 0x19dc00f8f3901ee 0x62c48940f78e06 0x3dc05780dd051a 0xdc4381832709a6) (w 0x3dc07480f70162 0x1c0c1c283710e06 0x174077809081bb 0x124c067400f801e))) (q (q (w 0x1d42a882bf0122 0x199c00d86790b2a 0x134c39980dd0e9a 0x1a200dc3710e06) (w 0x11ac229846d0786 0x1a600f802c80bb 0x22f402cc08900b1 0x240c01680c108d6)) (q (w 0x7c058806d1406 0x32c4c3870306e2 0x164481406d81fe 0x30402e846b117a) (w 0x26e407f870306e2 0xdda02cc0cb1406 0x177c01586570aa2 0x276c18683610672))))) (q (q (q (q (w 0x1ec0ef88e10bba 0x1644e680691206 0x27ec7ea82bb16ba 0x261c38183711406) (w 0x6c03680ff0196 0x37ea00dc36310b6 0xeb404f402b89e6 0x3f948128cf30802)) (q (w 0x15613c8afb00aa 0xbc704813702a9 0x2bec16e80571bf6 0xb7402a80bb04f2) (w 0x12c13c802b0096 0x11ac23380388057 0x12e00d896e805f 0xcfc2a481630165))) (q (q (w 0x84c00c80ec80ab 0xb7403b8055042a 0x39c026827915f6 0x12c13c8afb0056) (w 0x12144d44019818e 0xae4c789c111ea 0x6400d804701f1 0x8d405f809a808f)) (q (w 0x13609e81d70632 0x312025c0850095 0x20c0c680370126 0xde01f8077097a) (w 0x12cc22c838d01a1 0xdc01f846b011e 0xde02582dd0032 0x12f40418451030d)))) (q (q (q (w 0x12c16e801901b6 0xae01589ac80ab 0x11ac259838d0405 0x304047808b0056) (w 0xdc02582dd003e 0x11aa015c98700aa 0x300c36c804f0966 0x12c01584d3007e)) (q (w 0x22c017402b90b6 0x4640298464806f 0x1f143b681d303aa 0xe411b808b1a06) (w 0xb742798cf91bf6 0xae025802b0032 0xbc061858f00d5 0x1dc232848108a6))) (q (q (w 0x20201cc9b90032 0xe441a804108ca 0x12c16e802b13ce 0xae0428c791206) (w 0x4f402980330021 0x11c16e802b0902 0x13c00783ba8073 0x134c36c8c0319f2)) (q (w 0x11c16e80cb0072 0x3e0158019011a 0xba00cc13d1775 0xac41a80130172) (w 0x41a01cc04b05ba 0x13400c84f31cde 0xac007804b0072 0x23b2007cc79010a)))))) (q (q (q (q (q (w 0x6c00f895d005a 0xec4ce4019801e 0x240c00c800f003e 0xae00d859d0033) (w 0xcc09e82790ce5 0x582016c0190056 0x2a404b854500ce 0xf6c4a84039831a)) (q (w 0x3e640648a028077 0x1f3c04580ab0072 0x26744dc801b1552 0xe60198987003e) (w 0x17c3f18a9901c9 0x1f3c5288a4d02d2 0xba45ae80ab03be 0xfe09e8033133a))) (q (q (w 0x273413884a30075 0x20a42c9878e8077 0x2b643f18d910142 0x29444708a4d02d2) (w 0xec05581df0f9e 0x3d445e8a65007e 0x276c00884750cb6 0x17a400188350072)) (q (w 0xb409e8673046e 0x7c4ce89ef1266 0x273400c8033130e 0xb64f3802b001e) (w 0x21c05e831b0135 0xb4015813d01fa 0x28c554402b8032 0xe609e83610606)))) (q (q (q (w 0x9c47cc84a303e9 0x129c05b88e103be 0x1844ed89fb1faa 0x6c4b7813d0072) (w 0x27344c3801f133a 0xac00c802d001e 0x3e063885b13ce 0x102400740198796)) (q (w 0xae145800e8037 0x3a016c295001d 0x6740074039833e 0xfe0cd800e8077) (w 0x3a023c197001d 0xf84007404b8326 0x6600c817e809b 0x3a018c031001d))) (q (q (w 0x29c007404f881a 0x1563bc800e80a7 0x3a02bc0ad001d 0xb6400740599a4e) (w 0x17e1a5800e80bb 0x3a030c74b001d 0x38c007406781be 0x1ae05a800e80d3)) (q (w 0x3a036c405001d 0xb1400740758d66 0x1ee078800e80ef 0x3a01ec03d001d) (w 0x8400740819cb6 0xedc0668074801f 0xc2c1d680748043 0xc6010803101b2))))) (q (q (q (q (w 0x1ac00d804f0615 0x31c079800e8037 0x19c02e8dd6809f 0x2ba033c0e100d2) (w 0x19c27981bf00ee 0x184065802101aa 0x1d41d6801d0062 0x41d2010c04f04f2)) (q (w 0x206c057803500ee 0x18c0dd81d900f6 0xe5c002802102d2 0xc406a82e90116) (w 0x9e403a83ad003a 0x1a1a002c03d009e 0x1c200ec4c3005a 0xb046fc40218e06))) (q (q (w 0xe4016801d009a 0x1dc069401d80a6 0xb32018c0af04a2 0x740188e910076) (w 0x15200ec0210196 0x264015865d020a 0x1eb438b8015012a 0x4dc02c805f008a)) (q (w 0xc40578e910102 0xedc1238074802b 0x267461880788057 0xb40368b1301ae) (w 0x7433b8005002a 0x8407080cb0056 0x1640d4805e803b 0x1d3c00e402d826e)))) (q (q (q (w 0x1d200ec903015e 0x2541dc80f50cb6 0x5c40d6858f117a 0x3ea018c9e713de) (w 0x14ec02081c7025a 0x15c005801b00fe 0x19d439585d31652 0xc43b383490dd2)) (q (w 0x74c08c81690006 0x10bc3f68a0f03aa 0x3e64015893313de 0x3844ce82ed05d6) (w 0x20dc0248873000a 0x22f2001ca0313ce 0x5c40d680310262 0x2e4f3804913de))) (q (q (w 0xc374827513b5 0x21cc0058b870ece 0x280c49989ef106e 0x267417682eb13ce) (w 0x16a001c00501c2 0x1ac00c82730002 0x5ea000c3710b62 0x44ed8029004e)) (q (w 0x1e4c3d9882f1016 0x3ac6ca8d890016 0x7540e983f3170e 0x1e945d3842f0596) (w 0x27bc00187f50f8e 0xac50189cd1266 0x14070899d05da 0x4c432d80948003))))))))) (q (q (q (q (w 0x752001c5a701ea 0x365441b87a50046 0xc45e83a300fa 0x17c128883500a2) (w 0xbb4000839700ea 0x24cc4f7800505d6 0x3844ce8a03139a 0xc45e400193ce)) (q (w 0x2e1c1cb83a500ea 0x943f684310866 0x402188370016 0x273449989ef000a) (w 0x35c070899d1406 0x7400280210196 0x6063890310b6 0x5406180651bdd))) (q (q (w 0x14240802f08d6 0x8406380010216 0x384042899c8017 0x1bc08c8a7c802b) (w 0x2746fd802d046e 0x17c0394019800a 0x256400c87191f32 0x3840028453005e)) (q (w 0xdc279801505ba 0x21401080010016 0x2005c9030002 0x42000c00b010a) (w 0x1dda005c2b5090e 0x17410240038006 0xad405280650006 0xe019802b0f9e)))) (q (q (w 0xd4331871910c9 0x2412881390f9e 0x40028003000e 0x4f400540038042) (w 0x11c01f804b0002 0x31c00080210006 0x3a000c85b003e 0x34000c001018e)) (q (w 0x1600980008007 0x1441a80170001 0xc70006 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h56 h59 h80 h95 h107 h115 h119 h124 h125
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576232 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3641,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u80 Z827 80),(R Z4162 u56 56),(R u80 Z827 80),(R u80 Z827 80)⟩,Z1527,Z2370⟩,⟨⟨Z288,Z3900,Z288,Z288⟩,Z1048,(R u115 (R u107 Z1789 107) 115),Z2733⟩,⟨⟨(R u65 Z447 65),Z3976,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1214,(R Z2010 u119 119),Z3016⟩,⟨⟨Z645,Z4057,Z645,Z645⟩,(R Z1362 u31 31),(R u107 Z2211 107),Z3399⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3729,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 (R Z900 u2 2) 18),Z1549,(R u127 (R u107 Z2425 107) 127)⟩,⟨⟨Z319,Z3919,Z319,Z319⟩,(R u18 Z1077 18),Z1852,Z2793⟩,⟨⟨Z520,Z3994,Z520,Z520⟩,Z1234,Z2051,(R u124 (R Z3121 u123 123) 124)⟩,⟨⟨Z665,Z4078,Z665,Z665⟩,Z1402,(R u107 Z2256 107),Z3464⟩⟩,⟨⟨⟨Z149,Z3803,Z149,Z149⟩,Z948,Z1659,(R Z2511 u51 51)⟩,⟨⟨Z345,Z3939,Z345,Z345⟩,(R u82 Z1120 82),Z1894,(R Z2908 u119 119)⟩,⟨⟨Z559,Z4018,Z559,Z559⟩,Z1280,Z2100,(R u127 Z3251 127)⟩,⟨⟨(R u80 Z711 80),Z4102,(R u80 Z711 80),(R u80 Z711 80)⟩,Z1437,Z2307,Z3538⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3856,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z998 82),(R u98 Z1730 98),(R (R (R u115 Z2642 115) u119 119) u123 123)⟩,⟨⟨(R u80 Z397 80),(R Z3957 u56 56),(R u80 Z397 80),(R u80 Z397 80)⟩,(R Z1178 u119 119),(R u98 Z1938 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u80 Z604 80),Z4037,(R u80 Z604 80),(R u80 Z604 80)⟩,(R u82 Z1322 82),(R u98 Z2151 98),Z3323⟩,⟨⟨(R u80 Z806 80),Z4133,(R u80 Z806 80),(R u80 Z806 80)⟩,(R (R Z1497 u95 95) u125 125),Z2342,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 (R u1 Z836 1) 18),Z1532,Z2376⟩,⟨⟨(R Z299 u66 66),Z3904,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1057,Z1799,(R Z2751 u125 125)⟩,⟨⟨Z455,Z3981,Z455,Z455⟩,Z1218,Z2020,(R u124 Z3109 124)⟩,⟨⟨Z650,Z4062,Z650,Z650⟩,Z1381,(R (R u107 Z2220 107) u123 123),Z3427⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3739,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z906 82),Z1606,Z2446⟩,⟨⟨Z330,Z3923,Z330,Z330⟩,(R u18 Z1088 18),Z1867,Z2800⟩,⟨⟨(R u107 Z542 107),Z4000,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1248,Z2058,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z670,Z4084,Z670,Z670⟩,Z1421,(R u124 Z2261 124),Z3489⟩⟩,⟨⟨⟨Z184,Z3810,Z184,Z184⟩,(R u115 Z953 115),(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2551 18) 34)⟩,⟨⟨Z349,Z3943,Z349,Z349⟩,Z1130,Z1901,Z2912⟩,⟨⟨Z574,Z4022,Z574,Z574⟩,Z1288,Z2109,(R u127 Z3293 127)⟩,⟨⟨Z724,Z4107,Z724,Z724⟩,Z1441,Z2324,Z3546⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3868,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1009 82),(R u98 Z1736 98),(R u115 Z2679 115)⟩,⟨⟨(R u1 Z408 1),Z3962,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1182,(R u98 Z1948 98),Z2972⟩,⟨⟨Z618,Z4042,Z618,Z618⟩,(R u82 Z1329 82),(R u98 Z2158 98),Z3333⟩,⟨⟨(R u80 Z810 80),Z4138,(R u80 Z810 80),(R u80 Z810 80)⟩,Z1502,Z2356,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3686,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 (R u65 Z862 65) 82),Z1536,Z2381⟩,⟨⟨Z308,Z3909,Z308,Z308⟩,Z1064,(R u34 Z1814 34),Z2762⟩,⟨⟨Z486,Z3985,Z486,Z486⟩,Z1225,Z2039,(R u124 Z3113 124)⟩,⟨⟨Z654,Z4067,Z654,Z654⟩,(R Z1391 u123 123),Z2236,Z3446⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3759,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z912 82),(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨⟨Z334,Z3928,Z334,Z334⟩,(R u82 Z1103 82),Z1880,Z2805⟩,⟨⟨(R u107 Z548 107),Z4008,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1262,Z2063,Z3220⟩,⟨⟨(R Z694 u16 16),Z4090,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1426,Z2276,Z3496⟩⟩,⟨⟨⟨Z194,Z3830,Z194,Z194⟩,(R u115 Z963 115),(R u98 (R u65 Z1695 65) 98),(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨Z353,Z3947,Z353,Z353⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z1906 34),(R u59 Z2926 59)⟩,⟨⟨(R Z587 u16 16),Z4027,(R Z587 u16 16),(R Z587 u16 16)⟩,(R u18 Z1299 18),(R u34 Z2125 34),(R u127 (R u124 Z3297 124) 127)⟩,⟨⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z4113,(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,(R (R Z1471 u31 31) u61 61),(R Z2328 u125 125),Z3560⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3878,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1021,(R u98 Z1742 98),(R u124 Z2690 124)⟩,⟨⟨(R u1 Z424 1),Z3966,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1196,Z1962,(R u124 Z2994 124)⟩,⟨⟨Z627,Z4047,Z627,Z627⟩,Z1341,(R u107 Z2197 107),Z3341⟩,⟨⟨(R u80 Z814 80),(R Z4146 u56 56),(R u80 Z814 80),(R u80 Z814 80)⟩,Z1512,Z2361,Z3617⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3703,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z893 18),Z1542,(R u127 Z2418 127)⟩,⟨⟨Z315,(R Z3914 u56 56),Z315,Z315⟩,Z1071,(R u98 Z1836 98),Z2783⟩,⟨⟨Z512,Z3990,Z512,Z512⟩,Z1229,Z2043,(R u124 Z3117 124)⟩,⟨⟨Z659,Z4072,Z659,Z659⟩,Z1395,(R u124 (R u107 Z2252 107) 124),Z3458⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3765,(R u65 Z129 65),(R u65 Z129 65)⟩,Z922,(R u80 Z1648 80),(R u80 Z2477 80)⟩,⟨⟨Z341,Z3933,Z341,Z341⟩,(R u82 Z1113 82),Z1887,Z2901⟩,⟨⟨Z555,Z4012,Z555,Z555⟩,Z1271,(R Z2088 u43 43),(R Z3225 u125 125)⟩,⟨⟨(R u80 Z701 80),(R Z4096 u56 56),(R u80 Z701 80),(R u80 Z701 80)⟩,(R u124 Z1430 124),(R Z2298 u47 47),Z3517⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3849,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z972 18),(R u34 Z1723 34),(R u115 Z2624 115)⟩,⟨⟨(R u80 Z384 80),Z3952,(R u80 Z384 80),(R u80 Z384 80)⟩,Z1161,(R u34 Z1924 34),Z2947⟩,⟨⟨(R u80 Z596 80),Z4033,(R u80 Z596 80),(R u80 Z596 80)⟩,(R u18 Z1306 18),(R u34 Z2135 34),Z3317⟩,⟨⟨Z761,Z4128,Z761,Z761⟩,Z1490,Z2332,Z3579⟩⟩,⟨⟨⟨Z281,Z3896,Z281,Z281⟩,Z1037,(R u107 Z1777 107),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R u65 Z440 65),Z3971,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1210,(R (R Z1984 u47 47) u55 55),(R u124 Z3003 124)⟩,⟨⟨Z634,Z4052,Z634,Z634⟩,(R u59 Z1351 59),(R u107 Z2203 107),Z3375⟩,⟨⟨(R u80 Z820 80),Z4152,(R u80 Z820 80),(R u80 Z820 80)⟩,Z1516,Z2365,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3642,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u80 Z828 80),(R Z4164 u56 56),(R u80 Z828 80),(R u80 Z828 80)⟩,Z1528,Z2371⟩,⟨⟨Z289,Z3901,Z289,Z289⟩,Z1051,(R u107 Z1790 107),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R u65 Z449 65),(R Z3977 u56 56),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1215,Z2011,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z646,Z4058,Z646,Z646⟩,Z1369,(R u107 Z2214 107),Z3405⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3733,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z901 82),Z1550,(R u127 (R u107 Z2427 107) 127)⟩,⟨⟨Z320,Z3920,Z320,Z320⟩,(R u18 Z1081 18),Z1854,Z2794⟩,⟨⟨(R Z536 u43 43),Z3997,(R Z536 u43 43),(R Z536 u43 43)⟩,Z1235,Z2053,(R u124 (R Z3122 u123 123) 124)⟩,⟨⟨Z666,Z4079,Z666,Z666⟩,Z1406,(R u124 (R u107 Z2257 107) 124),Z3465⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3806,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u115 Z950 115),(R u34 (R u1 Z1663 1) 34),(R Z2512 u51 51)⟩,⟨⟨Z346,Z3940,Z346,Z346⟩,(R u82 Z1121 82),Z1898,(R Z2909 u119 119)⟩,⟨⟨Z565,Z4019,Z565,Z565⟩,Z1282,(R u107 Z2102 107),(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127)⟩,⟨⟨(R u80 Z713 80),Z4104,(R u80 Z713 80),(R u80 Z713 80)⟩,(R u124 Z1438 124),Z2311,Z3540⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3857,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z999 82),(R u98 Z1731 98),(R (R (R u115 Z2645 115) u119 119) u123 123)⟩,⟨⟨(R u80 Z399 80),Z3958,(R u80 Z399 80),(R u80 Z399 80)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z1942 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u80 Z608 80),Z4038,(R u80 Z608 80),(R u80 Z608 80)⟩,(R u82 Z1323 82),(R u98 Z2152 98),Z3325⟩,⟨⟨(R u80 Z807 80),Z4134,(R u80 Z807 80),(R u80 Z807 80)⟩,(R (R Z1499 u95 95) u125 125),Z2343,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3680,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 (R u1 Z838 1) 18),Z1533,Z2377⟩,⟨⟨Z300,Z3905,Z300,Z300⟩,Z1058,(R u34 Z1801 34),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z459,Z3982,Z459,Z459⟩,Z1222,Z2026,(R u124 Z3110 124)⟩,⟨⟨Z651,Z4064,Z651,Z651⟩,(R Z1388 u95 95),(R (R u107 Z2221 107) u123 123),Z3434⟩⟩,⟨⟨⟨Z113,Z3741,Z113,Z113⟩,(R u82 Z907 82),Z1617,(R (R Z2456 u47 47) u64 64)⟩,⟨⟨Z331,Z3924,Z331,Z331⟩,(R u18 Z1089 18),Z1868,Z2801⟩,⟨⟨(R u107 Z545 107),Z4003,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1254,Z2059,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z671,Z4085,Z671,Z671⟩,Z1423,(R u124 Z2265 124),Z3491⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3813,(R Z189 u66 66),(R Z189 u66 66)⟩,Z960,(R u98 (R u65 Z1689 65) 98),(R u34 (R u18 Z2560 18) 34)⟩,⟨⟨Z350,Z3944,Z350,Z350⟩,Z1132,Z1903,(R u59 Z2915 59)⟩,⟨⟨Z581,Z4024,Z581,Z581⟩,(R u18 Z1293 18),Z2115,(R u127 Z3294 127)⟩,⟨⟨Z735,Z4109,Z735,Z735⟩,Z1447,(R Z2325 u125 125),Z3547⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3873,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1010 82),(R u98 Z1737 98),(R u115 Z2680 115)⟩,⟨⟨(R u1 Z417 1),Z3963,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1184,(R u98 Z1949 98),(R Z2989 u60 60)⟩,⟨⟨Z621,Z4043,Z621,Z621⟩,(R u82 Z1331 82),(R u98 Z2160 98),Z3335⟩,⟨⟨(R u80 Z811 80),Z4140,(R u80 Z811 80),(R u80 Z811 80)⟩,Z1503,Z2357,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3688,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 (R u65 Z864 65) 82),Z1539,(R u127 Z2411 127)⟩,⟨⟨Z309,Z3910,Z309,Z309⟩,Z1065,(R u98 Z1826 98),(R Z2776 u56 56)⟩,⟨⟨(R Z509 u66 66),Z3986,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1226,Z2040,(R u124 Z3114 124)⟩,⟨⟨Z656,Z4069,Z656,Z656⟩,(R (R Z1392 u95 95) u123 123),Z2241,Z3447⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z914 82),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2462⟩,⟨⟨Z335,Z3930,Z335,Z335⟩,(R u82 Z1107 82),Z1881,Z2897⟩,⟨⟨Z550,(R Z4009 u56 56),Z550,Z550⟩,Z1264,Z2064,Z3221⟩,⟨⟨(R Z695 u16 16),Z4093,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u124 Z1427 124),Z2281,Z3498⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3835,(R u1 Z195 1),(R u1 Z195 1)⟩,Z964,(R u34 Z1719 34),(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨(R Z375 u16 16),Z3948,(R Z375 u16 16),(R Z375 u16 16)⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z1910 34),(R u59 Z2928 59)⟩,⟨⟨(R Z588 u16 16),Z4029,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u18 Z1302 18),(R u34 Z2128 34),(R u127 Z3298 127)⟩,⟨⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z4124,(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,(R (R Z1473 u31 31) u61 61),Z2329,Z3572⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3879,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1023,(R u98 (R Z1745 u66 66) 98),(R u124 Z2691 124)⟩,⟨⟨(R u1 Z426 1),Z3967,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1199,(R (R Z1979 u47 47) u55 55),(R u124 Z2995 124)⟩,⟨⟨Z628,Z4049,Z628,Z628⟩,(R u59 Z1345 59),(R u107 Z2198 107),Z3345⟩,⟨⟨(R u80 Z815 80),Z4147,(R u80 Z815 80),(R u80 Z815 80)⟩,Z1513,Z2362,Z3618⟩⟩⟩,⟨⟨⟨⟨Z88,Z3704,Z88,Z88⟩,(R u18 Z894 18),Z1545,(R u127 (R u107 Z2420 107) 127)⟩,⟨⟨Z316,Z3915,Z316,Z316⟩,Z1072,(R u98 Z1837 98),Z2787⟩,⟨⟨Z513,Z3991,Z513,Z513⟩,Z1231,Z2044,(R u124 (R Z3118 u123 123) 124)⟩,⟨⟨Z660,Z4074,Z660,Z660⟩,Z1397,(R u107 Z2253 107),Z3460⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3773,(R u65 Z130 65),(R u65 Z130 65)⟩,Z934,(R u80 Z1649 80),(R u80 Z2481 80)⟩,⟨⟨Z342,Z3935,Z342,Z342⟩,(R u82 Z1114 82),Z1888,Z2904⟩,⟨⟨(R u107 Z556 107),Z4015,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1273,(R u107 Z2091 107),(R Z3226 u125 125)⟩,⟨⟨Z704,Z4097,Z704,Z704⟩,Z1432,(R (R Z2299 u47 47) u61 61),Z3524⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3850,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z981 18),(R u34 Z1724 34),(R u115 Z2630 115)⟩,⟨⟨(R u80 Z387 80),Z3953,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1167,(R u98 Z1932 98),Z2948⟩,⟨⟨(R u80 Z597 80),Z4034,(R u80 Z597 80),(R u80 Z597 80)⟩,(R u18 Z1308 18),(R u34 Z2137 34),Z3318⟩,⟨⟨(R Z776 u95 95),(R Z4129 u56 56),(R Z776 u95 95),(R Z776 u95 95)⟩,(R Z1494 u95 95),Z2333,Z3582⟩⟩,⟨⟨⟨Z282,Z3897,Z282,Z282⟩,Z1038,(R u115 Z1778 115),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R u65 Z441 65),Z3972,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1211,(R Z2005 u119 119),(R u124 Z3004 124)⟩,⟨⟨Z637,Z4053,Z637,Z637⟩,(R u59 Z1356 59),(R u107 Z2205 107),Z3380⟩,⟨⟨(R u80 Z824 80),(R Z4158 u56 56),(R u80 Z824 80),(R u80 Z824 80)⟩,Z1519,Z2367,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3644,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u80 Z829 80),Z4166,(R u80 Z829 80),(R u80 Z829 80)⟩,Z1529,Z2374⟩,⟨⟨Z293,Z3902,Z293,Z293⟩,Z1052,(R u115 Z1791 115),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u65 Z450 65),Z3978,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1216,Z2013,(R (R u59 (R (R Z3042 u43 43) u51 51) 59) u60 60)⟩,⟨⟨Z647,Z4060,Z647,Z647⟩,Z1370,(R (R u107 Z2217 107) u123 123),Z3417⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3735,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z902 82),Z1551,(R u127 Z2428 127)⟩,⟨⟨Z328,Z3921,Z328,Z328⟩,(R u18 Z1083 18),Z1855,Z2795⟩,⟨⟨Z539,Z3998,Z539,Z539⟩,Z1236,Z2054,Z3177⟩,⟨⟨Z667,Z4080,Z667,Z667⟩,Z1411,(R u107 Z2258 107),Z3467⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3808,(R Z165 u2 2),(R Z165 u2 2)⟩,Z951,(R u34 (R u1 Z1666 1) 34),(R u115 Z2525 115)⟩,⟨⟨Z347,Z3941,Z347,Z347⟩,Z1126,Z1899,(R Z2910 u119 119)⟩,⟨⟨Z568,Z4020,Z568,Z568⟩,Z1285,(R u107 Z2103 107),(R u127 (R u124 Z3291 124) 127)⟩,⟨⟨Z716,Z4105,Z716,Z716⟩,(R u124 Z1439 124),Z2317,Z3542⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3861,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1000 82),(R u98 Z1732 98),(R (R (R u115 Z2646 115) u119 119) u123 123)⟩,⟨⟨Z402,Z3960,Z402,Z402⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z1943 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u80 Z610 80),Z4040,(R u80 Z610 80),(R u80 Z610 80)⟩,(R u82 Z1325 82),(R u98 Z2154 98),Z3327⟩,⟨⟨(R u80 Z808 80),Z4136,(R u80 Z808 80),(R u80 Z808 80)⟩,Z1500,Z2344,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3682,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 (R u1 Z840 1) 18),Z1534,Z2378⟩,⟨⟨Z302,Z3906,Z302,Z302⟩,Z1059,(R u34 Z1803 34),Z2753⟩,⟨⟨Z460,Z3983,Z460,Z460⟩,Z1223,Z2029,(R u124 Z3111 124)⟩,⟨⟨Z652,Z4065,Z652,Z652⟩,(R (R Z1389 u95 95) u123 123),(R (R u107 Z2222 107) u123 123),Z3439⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z909 82),(R (R Z1628 u31 31) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨⟨Z332,Z3925,Z332,Z332⟩,(R u18 Z1094 18),Z1872,Z2802⟩,⟨⟨Z546,Z4004,Z546,Z546⟩,Z1259,Z2061,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z677,Z4086,Z677,Z677⟩,(R u124 Z1424 124),(R u124 Z2266 124),Z3493⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3816,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u115 Z961 115),(R u98 (R u65 Z1692 65) 98),(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨Z351,Z3945,Z351,Z351⟩,Z1135,Z1904,(R u59 Z2916 59)⟩,⟨⟨Z585,Z4025,Z585,Z585⟩,(R u18 Z1296 18),Z2117,(R u127 (R u124 Z3295 124) 127)⟩,⟨⟨(R (R Z745 u16 16) u31 31),(R Z4110 u56 56),(R (R Z745 u16 16) u31 31),(R (R Z745 u16 16) u31 31)⟩,(R (R Z1469 u31 31) u61 61),(R Z2326 u125 125),Z3551⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3874,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1011 82),(R u98 Z1739 98),(R u124 (R u115 Z2681 115) 124)⟩,⟨⟨(R u1 Z421 1),Z3964,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1187,Z1955,(R Z2991 u60 60)⟩,⟨⟨Z622,Z4045,Z622,Z622⟩,(R u82 Z1332 82),(R u98 Z2163 98),Z3337⟩,⟨⟨(R u80 Z812 80),Z4144,(R u80 Z812 80),(R u80 Z812 80)⟩,Z1504,Z2358,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3690,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 (R u65 Z866 65) 82),Z1540,(R u127 (R u107 Z2414 107) 127)⟩,⟨⟨Z310,Z3911,Z310,Z310⟩,Z1069,(R u98 Z1827 98),Z2781⟩,⟨⟨(R Z510 u66 66),Z3987,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1227,Z2041,(R u124 Z3115 124)⟩,⟨⟨Z657,Z4070,Z657,Z657⟩,(R (R Z1393 u95 95) u123 123),(R (R Z2247 u43 43) u60 60),Z3452⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 (R Z916 u66 66) 82),Z1643,(R u80 Z2470 80)⟩,⟨⟨Z336,Z3931,Z336,Z336⟩,(R u82 Z1108 82),Z1882,Z2898⟩,⟨⟨(R u107 Z551 107),(R Z4010 u56 56),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1265,Z2070,Z3222⟩,⟨⟨(R u80 Z698 80),Z4094,(R u80 Z698 80),(R u80 Z698 80)⟩,Z1428,Z2285,Z3500⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3847,(R u1 Z200 1),(R u1 Z200 1)⟩,Z970,(R u34 Z1720 34),(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨(R Z378 u16 16),Z3949,(R Z378 u16 16),(R Z378 u16 16)⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z1917 34),(R Z2937 u61 61)⟩,⟨⟨(R Z590 u16 16),(R Z4030 u56 56),(R Z590 u16 16),(R Z590 u16 16)⟩,(R u18 Z1303 18),(R u34 Z2131 34),(R u127 Z3299 127)⟩,⟨⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z4125,(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R Z749 u16 16) u31 31) u47 47)⟩,Z1478,Z2330,Z3575⟩⟩,⟨⟨⟨Z275,Z3881,Z275,Z275⟩,Z1025,Z1746,(R u124 Z2693 124)⟩,⟨⟨Z429,Z3968,Z429,Z429⟩,(R Z1205 u56 56),(R (R Z1982 u47 47) u55 55),Z2997⟩,⟨⟨Z631,Z4050,Z631,Z631⟩,Z1349,(R u107 Z2200 107),Z3351⟩,⟨⟨(R u80 Z816 80),Z4148,(R u80 Z816 80),(R u80 Z816 80)⟩,Z1514,Z2363,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3725,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z896 18),Z1546,(R u127 Z2422 127)⟩,⟨⟨Z317,Z3917,Z317,Z317⟩,Z1074,(R u98 Z1839 98),Z2788⟩,⟨⟨Z517,Z3992,Z517,Z517⟩,Z1232,Z2045,(R u124 (R Z3119 u123 123) 124)⟩,⟨⟨Z663,(R Z4075 u56 56),Z663,Z663⟩,Z1399,(R u107 Z2254 107),Z3462⟩⟩,⟨⟨⟨Z139,Z3774,Z139,Z139⟩,(R Z939 u51 51),(R u80 Z1652 80),Z2482⟩,⟨⟨Z343,(R Z3936 u56 56),Z343,Z343⟩,(R u82 Z1115 82),Z1892,(R Z2906 u119 119)⟩,⟨⟨(R u107 Z557 107),Z4016,(R u107 Z557 107),(R u107 Z557 107)⟩,Z1274,(R u107 Z2093 107),(R Z3227 u125 125)⟩,⟨⟨Z707,Z4098,Z707,Z707⟩,(R u124 Z1433 124),(R (R Z2300 u47 47) u61 61),Z3525⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3854,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z984 18),(R u34 Z1726 34),(R u115 Z2636 115)⟩,⟨⟨(R u80 Z388 80),Z3954,(R u80 Z388 80),(R u80 Z388 80)⟩,(R Z1176 u95 95),(R u98 Z1936 98),Z2958⟩,⟨⟨(R u80 Z598 80),Z4035,(R u80 Z598 80),(R u80 Z598 80)⟩,(R u82 Z1316 82),(R u98 Z2145 98),Z3319⟩,⟨⟨(R u80 Z804 80),Z4130,(R u80 Z804 80),(R u80 Z804 80)⟩,(R (R Z1495 u95 95) u125 125),Z2339,Z3589⟩⟩,⟨⟨⟨Z283,Z3898,Z283,Z283⟩,Z1043,(R u115 (R u107 Z1780 107) 115),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R u65 Z443 65),Z3973,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1212,(R Z2008 u119 119),(R u124 Z3007 124)⟩,⟨⟨Z639,Z4055,Z639,Z639⟩,(R u59 Z1357 59),(R u107 Z2207 107),Z3395⟩,⟨⟨(R u80 Z825 80),Z4159,(R u80 Z825 80),(R u80 Z825 80)⟩,Z1520,Z2368,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3651,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 (R u1 Z833 1) 18),Z1530,Z2375⟩,⟨⟨(R Z296 u66 66),Z3903,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1053,(R u115 (R u107 Z1792 107) 115),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u65 Z452 65),Z3980,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1217,Z2016,(R u124 Z3108 124)⟩,⟨⟨Z648,(R Z4061 u56 56),Z648,Z648⟩,Z1375,(R (R u107 Z2219 107) u123 123),Z3420⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3738,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z903 82),Z1552,Z2435⟩,⟨⟨Z329,Z3922,Z329,Z329⟩,(R u18 Z1087 18),Z1866,Z2799⟩,⟨⟨Z541,Z3999,Z541,Z541⟩,Z1247,Z2056,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z668,Z4083,Z668,Z668⟩,(R Z1418 u60 60),(R u124 (R u107 Z2259 107) 124),Z3488⟩⟩,⟨⟨⟨Z172,Z3809,Z172,Z172⟩,(R u115 Z952 115),(R u34 (R u1 Z1668 1) 34),Z2539⟩,⟨⟨Z348,Z3942,Z348,Z348⟩,Z1129,Z1900,Z2911⟩,⟨⟨Z573,Z4021,Z573,Z573⟩,Z1286,(R u107 Z2106 107),(R u127 Z3292 127)⟩,⟨⟨Z722,Z4106,Z722,Z722⟩,(R u124 Z1440 124),(R Z2323 u125 125),Z3543⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3866,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1007 82),(R u98 Z1735 98),(R u124 (R u115 Z2678 115) 124)⟩,⟨⟨Z406,Z3961,Z406,Z406⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z1944 98),Z2965⟩,⟨⟨Z615,Z4041,Z615,Z615⟩,(R u82 Z1328 82),(R u98 Z2157 98),Z3328⟩,⟨⟨(R u80 Z809 80),(R Z4137 u56 56),(R u80 Z809 80),(R u80 Z809 80)⟩,Z1501,Z2345,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3684,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 (R u65 Z859 65) 82),Z1535,Z2379⟩,⟨⟨Z307,Z3908,Z307,Z307⟩,Z1063,(R u34 Z1810 34),Z2761⟩,⟨⟨(R Z484 u2 2),Z3984,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1224,(R Z2034 u56 56),(R u124 Z3112 124)⟩,⟨⟨Z653,Z4066,Z653,Z653⟩,(R (R Z1390 u95 95) u123 123),Z2223,Z3445⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3758,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z910 82),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨⟨Z333,Z3927,Z333,Z333⟩,(R u18 Z1095 18),Z1875,Z2804⟩,⟨⟨(R u107 Z547 107),Z4007,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1260,Z2062,Z3218⟩,⟨⟨Z690,Z4089,Z690,Z690⟩,Z1425,(R u124 Z2268 124),Z3495⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3823,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u115 Z962 115),(R u98 (R u65 Z1694 65) 98),(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨Z352,Z3946,Z352,Z352⟩,(R (R Z1151 u31 31) u55 55),Z1905,Z2922⟩,⟨⟨(R Z586 u16 16),Z4026,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u18 Z1297 18),(R u34 Z2119 34),(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4111,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,(R (R Z1470 u31 31) u61 61),(R Z2327 u125 125),Z3553⟩⟩,⟨⟨⟨Z244,Z3875,Z244,Z244⟩,(R u82 Z1012 82),(R u98 Z1740 98),(R u124 (R u115 Z2682 115) 124)⟩,⟨⟨(R u1 Z423 1),Z3965,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1190,Z1958,(R u124 Z2992 124)⟩,⟨⟨Z625,(R Z4046 u56 56),Z625,Z625⟩,Z1337,Z2166,Z3339⟩,⟨⟨(R u80 Z813 80),(R Z4145 u56 56),(R u80 Z813 80),(R u80 Z813 80)⟩,Z1510,Z2359,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3697,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z891 18),Z1541,(R u127 Z2416 127)⟩,⟨⟨Z314,Z3913,Z314,Z314⟩,Z1070,(R u98 Z1828 98),Z2782⟩,⟨⟨(R Z511 u66 66),Z3988,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1228,Z2042,(R u124 Z3116 124)⟩,⟨⟨Z658,Z4071,Z658,Z658⟩,Z1394,(R u107 Z2250 107),Z3456⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,(R u65 Z128 65),(R u65 Z128 65)⟩,Z917,(R u80 Z1646 80),(R u80 Z2474 80)⟩,⟨⟨Z340,Z3932,Z340,Z340⟩,(R u82 Z1109 82),Z1886,Z2900⟩,⟨⟨(R u107 Z554 107),Z4011,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1268,Z2083,(R Z3224 u125 125)⟩,⟨⟨(R u80 Z700 80),(R Z4095 u56 56),(R u80 Z700 80),(R u80 Z700 80)⟩,(R u124 Z1429 124),(R (R Z2297 u47 47) u61 61),Z3506⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3848,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z971 18),(R u34 Z1721 34),(R u115 Z2623 115)⟩,⟨⟨(R u80 Z381 80),Z3951,(R u80 Z381 80),(R u80 Z381 80)⟩,Z1156,(R u34 Z1918 34),Z2946⟩,⟨⟨(R Z591 u16 16),Z4031,(R Z591 u16 16),(R Z591 u16 16)⟩,(R u18 Z1305 18),(R u34 Z2132 34),(R u127 Z3300 127)⟩,⟨⟨(R u80 Z754 80),Z4126,(R u80 Z754 80),(R u80 Z754 80)⟩,Z1479,Z2331,Z3578⟩⟩,⟨⟨⟨Z276,Z3895,Z276,Z276⟩,Z1032,(R (R Z1770 u43 43) u51 51),Z2700⟩,⟨⟨(R u65 Z437 65),Z3969,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1208 u56 56),(R (R Z1983 u47 47) u55 55),Z2998⟩,⟨⟨Z633,Z4051,Z633,Z633⟩,(R u59 Z1350 59),(R u107 Z2201 107),Z3355⟩,⟨⟨(R u80 Z817 80),Z4151,(R u80 Z817 80),(R u80 Z817 80)⟩,Z1515,Z2364,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3726,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z898 18),Z1547,(R u127 Z2424 127)⟩,⟨⟨Z318,Z3918,Z318,Z318⟩,Z1076,(R u98 Z1841 98),Z2789⟩,⟨⟨Z518,Z3993,Z518,Z518⟩,Z1233,Z2047,(R u124 (R Z3120 u123 123) 124)⟩,⟨⟨Z664,Z4076,Z664,Z664⟩,Z1400,(R u124 (R u107 Z2255 107) 124),Z3463⟩⟩,⟨⟨⟨Z146,Z3801,Z146,Z146⟩,(R Z941 u51 51),(R Z1654 u95 95),Z2488⟩,⟨⟨Z344,Z3937,Z344,Z344⟩,(R u82 Z1119 82),Z1893,(R Z2907 u119 119)⟩,⟨⟨(R u107 Z558 107),Z4017,(R u107 Z558 107),(R u107 Z558 107)⟩,Z1277,Z2096,Z3229⟩,⟨⟨(R u80 Z709 80),Z4101,(R u80 Z709 80),(R u80 Z709 80)⟩,(R u124 Z1436 124),(R (R Z2302 u47 47) u61 61),Z3536⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3855,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z997 82),(R u34 (R Z1729 u2 2) 34),(R (R (R u115 Z2641 115) u119 119) u123 123)⟩,⟨⟨(R u80 Z396 80),Z3956,(R u80 Z396 80),(R u80 Z396 80)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z1937 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u80 Z603 80),Z4036,(R u80 Z603 80),(R u80 Z603 80)⟩,(R u82 Z1319 82),(R u98 Z2148 98),Z3321⟩,⟨⟨(R u80 Z805 80),Z4132,(R u80 Z805 80),(R u80 Z805 80)⟩,(R (R Z1496 u95 95) u125 125),Z2341,Z3591⟩⟩,⟨⟨⟨Z287,Z3899,Z287,Z287⟩,Z1044,(R u107 Z1781 107),Z2732⟩,⟨⟨(R u65 Z446 65),Z3974,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1213,(R Z2009 u119 119),Z3010⟩,⟨⟨Z643,Z4056,Z643,Z643⟩,(R u59 Z1361 59),(R u107 Z2209 107),Z3397⟩,⟨⟨(R u80 Z826 80),Z4161,(R u80 Z826 80),(R u80 Z826 80)⟩,Z1525,Z2369,Z3639⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
