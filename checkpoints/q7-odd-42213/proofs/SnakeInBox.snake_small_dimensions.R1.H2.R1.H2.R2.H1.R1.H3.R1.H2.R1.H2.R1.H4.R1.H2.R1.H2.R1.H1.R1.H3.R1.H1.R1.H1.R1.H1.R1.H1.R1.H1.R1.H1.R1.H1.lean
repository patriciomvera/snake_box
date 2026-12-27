import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit003456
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 20 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 20) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 20 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 20, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 20, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 20 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit003456
namespace Q7.Orbit003456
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
    (ports : Ports p a b c d e len = [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit003456
namespace Cert003456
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
end Cert003456
namespace Cert003456
open Q7.Orbit003456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 20, 36, 56]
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
end Cert003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 20 36 56 = [0, 0, 3, 4, 5, 6] := by decide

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
end Q7.Orbit003456

namespace Q7.Orbit003456
open Cert003456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit003456


open Q7.Orbit003456 Cert003456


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
private def s2728311 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 17249067257) (lf 155655) (lf 155655)) (node (lf 106113677910173) (lf 125356540198966) (lf 106113677910173) (lf 106113677910173)) (lf 68723839311901) (lf 140202833862815)) (node (node (lf 43432789811215) (lf 3309863) (lf 43432789811215) (lf 43432789811215)) (lf 26940786663461) (lf 1441187619047702560) (lf 9076870068535266394278)) (node (node (lf 30238650343447) (lf 3178845) (lf 30238650343447) (lf 30238650343447)) (lf 8781505959783715618958) (lf 6375989319) (lf 17248919729)) (node (node (lf 837756402579759250) (lf 85772107743256) (lf 837756402579759250) (lf 837756402579759250)) (lf 11437260579116744491030) (lf 1549304248486510616) (lf 8121122920))) (node (node (node (lf 13221601413) (lf 9482770506747171569856) (lf 13221601413) (lf 13221601413)) (node (lf 123708011454617) (lf 1884262) (lf 123708011454617) (lf 123708011454617)) (lf 103915996946589) (lf 53332555800609)) (node (node (lf 82209907429036952849072136) (lf 3391797) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 6789194545579406164104) (lf 9445602264933327044768) (lf 16712016103)) (node (node (lf 87421443301511) (lf 3408231) (lf 87421443301511) (lf 87421443301511)) (lf 11879702673) (lf 53331750395921) (lf 811091)) (node (node (lf 6936696433977169445004) (lf 98966515908636) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115288719541) (lf 53332555816989) (lf 8389615675))) (node (node (node (lf 11208351879) (lf 3178761) (lf 11208351879) (lf 11208351879)) (node (lf 99517145063557) (lf 138553766936676) (lf 99517145063557) (lf 99517145063557)) (lf 69823350956079) (lf 6913040483)) (node (node (lf 14161240211) (lf 3408193) (lf 14161240211) (lf 14161240211)) (lf 7315267629) (lf 127007486173319) (lf 16980484301)) (node (node (lf 1253401) (lf 3359091) (lf 1253401) (lf 1253401)) (lf 3691405331) (lf 1728659) (lf 1859795)) (node (node (lf 105014032031887) (lf 117658348077086) (lf 105014032031887) (lf 105014032031887)) (lf 106115288604825) (lf 15101304989) (lf 14020088509751603462204))) (node (node (node (lf 92918464454789) (lf 3522841) (lf 92918464454789) (lf 92918464454789)) (lf 10846928735012546469894) (lf 140200551866551) (lf 9003056068993060733092)) (node (node (lf 10537312403) (lf 3260747) (lf 10537312403) (lf 10537312403)) (lf 4228259887) (lf 7315497029) (lf 17114718383)) (node (node (lf 6789122479188201341064) (lf 3506559) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716973740197) (lf 12617969311018801217558) (lf 16980549813)) (node (node (lf 53328528793625) (lf 138549740404776) (lf 53328528793625) (lf 53328528793625)) (lf 12819325083) (lf 69825498701855) (lf 14093884496544365527102)))) (node (node (node (node (lf 1204359) (lf 17249067201) (lf 1204359) (lf 1204359)) (node (lf 123705863954585) (lf 139650191573046) (lf 123705863954585) (lf 123705863954585)) (lf 106115557187765) (lf 140202699579599)) (node (node (lf 113809185431687) (lf 3457321) (lf 113809185431687) (lf 113809185431687)) (lf 10920940892388331929636) (lf 106115691421857) (lf 9076870067985174806694)) (node (node (lf 47832447000599) (lf 3375457) (lf 47832447000599) (lf 47832447000599)) (lf 35737416622097) (lf 7449731087) (lf 1153052362330144944)) (node (node (lf 1286173) (lf 100065759117336) (lf 1286173) (lf 1286173)) (lf 1396149973036613654) (lf 14967087323) (lf 141303956299961))) (node (node (node (lf 1105927) (lf 3227907) (lf 1105927) (lf 1105927)) (node (lf 1351717) (lf 125358687682646) (lf 1351717) (lf 1351717)) (lf 7084401006900703232156) (lf 12986944728738332016672)) (node (node (lf 7674638256168252850316) (lf 3522869) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8560118009301034123400) (lf 15369609413) (lf 15638241449)) (node (node (lf 118207768879239) (lf 3178857) (lf 118207768879239) (lf 118207768879239)) (lf 12953460909) (lf 14027448465) (lf 2023669)) (node (node (lf 8117414157133615890572) (lf 117658213859356) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115288719529) (lf 68725987057693) (lf 17114833147))) (node (node (node (lf 13356032135) (lf 3293455) (lf 13356032135) (lf 13356032135)) (node (lf 125906229436549) (lf 139653412798566) (lf 125906229436549) (lf 125906229436549)) (lf 69823216672815) (lf 59930430971941)) (node (node (lf 29138736029715) (lf 3547567) (lf 29138736029715) (lf 29138736029715)) (lf 90673421238059478307602444) (lf 126458200121478) (lf 139104127590573)) (node (node (lf 48929945329673) (lf 3187075) (lf 48929945329673) (lf 48929945329673)) (lf 12550856883) (lf 14832672917) (lf 8389599349)) (node (node (lf 8191075032088930599054) (lf 136350046027806) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 7084382990303170461848) (lf 16980353229) (lf 139104127525053))) (node (node (node (lf 756683911430455428) (lf 3391773) (lf 756683911430455428) (lf 756683911430455428)) (lf 127005338443943) (lf 140200551833759) (lf 61029942616135)) (node (node (lf 10537345173) (lf 3211601) (lf 10537345173) (lf 10537345173)) (lf 7449468967) (lf 14832771277) (lf 131407143362735)) (node (node (lf 828750302635278472) (lf 86871082516496) (lf 828750302635278472) (lf 828750302635278472)) (lf 103916265447573) (lf 122609976533143) (lf 17114800375)) (node (node (lf 18143888220177) (lf 1474612) (lf 18143888220177) (lf 18143888220177)) (lf 9224227824150620029082) (lf 69825364418639) (lf 140204578693311)))) (node (node (node (node (lf 4630585349) (lf 141304224751809) (lf 4630585349) (lf 4630585349)) (node (lf 88521223381137) (lf 125357211287616) (lf 88521223381137) (lf 88521223381137)) (lf 139100906021045) (lf 9371954918371161194702)) (node (node (lf 113810124955783) (lf 3244331) (lf 113810124955783) (lf 113810124955783)) (lf 97318121824421) (lf 106115557171377) (lf 66527500754985)) (node (node (lf 47830836371463) (lf 3539297) (lf 47830836371463) (lf 47830836371463)) (lf 35737416572945) (lf 14966972615) (lf 1153051262549885104)) (node (node (lf 51129237069845) (lf 123155503644696) (lf 51129237069845) (lf 51129237069845)) (lf 101717107859607) (lf 14967070931) (lf 9445854497302812360888))) (node (node (node (lf 4764852231) (lf 3318163) (lf 4764852231) (lf 4764852231)) (node (lf 55528894308389) (lf 139652339056726) (lf 55528894308389) (lf 55528894308389)) (lf 1564735) (lf 141302345490593)) (node (node (lf 1543675923) (lf 3473719) (lf 1543675923) (lf 1543675923)) (lf 163831125229612) (lf 1630279) (lf 1941613)) (node (node (lf 118209782145171) (lf 3342701) (lf 118209782145171) (lf 118209782145171)) (lf 11879653521) (lf 15101206673) (lf 2007219)) (node (node (lf 86441664369572614550798358) (lf 136349911810076) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136901614297257) (lf 15101305051) (lf 17114816699))) (node (node (node (lf 22541666164741) (lf 3277077) (lf 22541666164741) (lf 22541666164741)) (lf 1368103) (lf 140200686117051) (lf 107598678076773038304034852)) (node (node (lf 29138736029701) (lf 3342661) (lf 29138736029701) (lf 29138736029701)) (lf 12684992677) (lf 1794253) (lf 69826438291535)) (node (node (lf 10330573015638421438472) (lf 3416479) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1482805) (lf 134154513055892) (lf 8389566517)) (node (node (lf 8191210140077751713934) (lf 100066832859176) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 4094124083) (lf 9298167940976811278492) (lf 9445872513899808129212))) (node (node (node (lf 95117487743109) (lf 3440927) (lf 95117487743109) (lf 95117487743109)) (lf 100617059360903) (lf 9371810785588751483038) (lf 13208364209916567371846)) (node (node (lf 99516339626117) (lf 3473751) (lf 99516339626117) (lf 99516339626117)) (lf 12819243183) (lf 13758931085) (lf 16040960209)) (node (node (lf 32437673631771) (lf 1179664) (lf 32437673631771) (lf 32437673631771)) (lf 6936804533563976614036) (lf 1108003719927611542) (lf 17114783975)) (node (node (lf 53328528777233) (lf 126455917625396) (lf 53328528777233) (lf 53328528777233)) (lf 68723839311931) (lf 123710025195735) (lf 9445881521099733975230)))) (node (node (node (node (lf 10000343173) (lf 17249018081) (lf 10000343173) (lf 10000343173)) (node (lf 123705863938193) (lf 139650862661696) (lf 123705863938193) (lf 123705863938193)) (lf 139101174472885) (lf 9371950412022486253726)) (node (node (lf 927837191354310790) (lf 3391789) (lf 927837191354310790) (lf 927837191354310790)) (lf 97318121808009) (lf 7121298999747529801888) (lf 1621361843598295080)) (node (node (lf 84023517438318590189256710) (lf 3457381) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 97318524493969) (lf 14966972559) (lf 958515)) (node (node (lf 85837127663781805736230924) (lf 138548666662936) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 9076653869361651925142) (lf 16846119067) (lf 1153058410180968632))) (node (node (node (lf 10134560903) (lf 3449251) (lf 10134560903) (lf 10134560903)) (node (lf 10773348923201055662084) (lf 138553498501216) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 35738356211759) (lf 1153045214564941984)) (node (node (lf 10403111059) (lf 3391803) (lf 10403111059) (lf 10403111059)) (lf 12483674284) (lf 1468220762757849094) (lf 1639378441399271468)) (node (node (lf 118209782145159) (lf 3285391) (lf 118209782145159) (lf 118209782145159)) (lf 3691421747) (lf 5839151123) (lf 2023603)) (node (node (lf 105014166282391) (lf 98966650126366) (lf 105014166282391) (lf 105014166282391)) (lf 136902151184565) (lf 14832853149) (lf 14020088513050675347548))) (node (node (node (lf 84122371432583) (lf 3408153) (lf 84122371432583) (lf 84122371432583)) (lf 56628540153895) (lf 106115691307167) (lf 130307497435301)) (node (node (lf 86321931657363) (lf 3342663) (lf 86321931657363) (lf 86321931657363)) (lf 15906218125) (lf 5436448837) (lf 17114718439)) (node (node (lf 101715631349911) (lf 3359103) (lf 101715631349911) (lf 101715631349911)) (lf 11363716799950764785684) (lf 48934106587207) (lf 2040053)) (node (node (lf 35736342749213) (lf 123156577386536) (lf 35736342749213) (lf 35736342749213)) (lf 12685107379) (lf 53332690001999) (lf 1720444884832075870))) (node (node (node (lf 918828892453707908) (lf 3195173) (lf 918828892453707908) (lf 918828892453707908)) (lf 819750800968704134) (lf 35738356260913) (lf 128108608413863)) (node (node (lf 6641530511650192507012) (lf 3211609) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16040452263) (lf 5436465223) (lf 16040730801)) (node (node (lf 87421711769747) (lf 126453501706256) (lf 87421711769747) (lf 87421711769747)) (lf 9002857884217955877012) (lf 53332287348761) (lf 16577781943)) (node (node (lf 53330676293657) (lf 105565330604086) (lf 53330676293657) (lf 53330676293657)) (lf 35738221977629) (lf 140202833862871) (lf 141304359002361))))) (node (node (node (node (node (lf 141838207991812) (lf 141304358969569) (lf 141838207991812) (lf 141838207991812)) (node (lf 123705863954589) (lf 126456051843126) (lf 123705863954589) (lf 123705863954589)) (lf 33538661785629) (lf 140202699612375)) (node (node (lf 9961593105863934074886) (lf 3375401) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 57727112241189) (lf 11806208975238779502624) (lf 8781695141208057757862)) (node (node (lf 47830836387863) (lf 3277149) (lf 47830836387863) (lf 47830836387863)) (lf 1450033) (lf 7449731143) (lf 15906513073)) (node (node (lf 981886983952629915) (lf 86871619387416) (lf 981886983952629915) (lf 981886983952629915)) (lf 1396149973036711974) (lf 6376104027) (lf 8121122904))) (node (node (node (lf 11074183301) (lf 3162371) (lf 11074183301) (lf 11074183301)) (node (lf 123708011454609) (lf 2031736) (lf 123708011454609) (lf 123708011454609)) (lf 139100905971885) (lf 12986944728738600517712)) (node (node (lf 6493974569610265067656) (lf 3424565) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8560118009301034123428) (lf 9445602263833815416992) (lf 15638257833)) (node (node (lf 100615985504407) (lf 3424615) (lf 100615985504407) (lf 100615985504407)) (lf 106114751766697) (lf 1513254010252525584) (lf 811059)) (node (node (lf 8117288054694580748428) (lf 100066027552796) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 101717107974313) (lf 68725718605853) (lf 8523833435))) (node (node (node (lf 13355835527) (lf 3211529) (lf 13355835527) (lf 13355835527)) (node (lf 125906229469349) (lf 139653278580836) (lf 125906229469349) (lf 125906229469349)) (lf 69823350956063) (lf 15504023779)) (node (node (lf 7748434236364146507923) (lf 3440961) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4094009381) (lf 127008023044231) (lf 16980484269)) (node (node (lf 18143619768341) (lf 3539315) (lf 18143619768341) (lf 18143619768341)) (lf 12282405043) (lf 14698602707) (lf 1859763)) (node (node (lf 122606218076303) (lf 123155906297886) (lf 122606218076303) (lf 122606218076303)) (lf 136902151184553) (lf 139103322218701) (lf 141304224768221))) (node (node (node (lf 92919001325701) (lf 3162395) (lf 92919001325701) (lf 92919001325701)) (lf 10847144907794660253702) (lf 140200551866527) (lf 9003074083391570215076)) (node (node (lf 12147925139) (lf 3293515) (lf 12147925139) (lf 12147925139)) (lf 3288719375) (lf 5167947789) (lf 16040714415)) (node (node (lf 720660063086346376) (lf 3539327) (lf 720660063086346376) (lf 720660063086346376)) (lf 101716973740181) (lf 12617996333166656798742) (lf 2007269)) (node (node (lf 35736342749201) (lf 139649252048936) (lf 35736342749201) (lf 35736342749201)) (lf 16845889723) (lf 69825364451415) (lf 141304358985951)))) (node (node (node (node (lf 9798992004) (lf 141304358772929) (lf 9798992004) (lf 9798992004)) (node (lf 106113677910161) (lf 1572928) (lf 106113677910161) (lf 106113677910161)) (lf 106115557187741) (lf 122609976598687)) (node (node (lf 96217938927759) (lf 3522857) (lf 96217938927759) (lf 96217938927759)) (lf 10920940888539839889416) (lf 106115691389105) (lf 1908841)) (node (node (lf 30238650327059) (lf 3408225) (lf 30238650327059) (lf 30238650327059)) (lf 35737416605737) (lf 14027448519) (lf 1071986469257216176)) (node (node (lf 18143888236565) (lf 105563317338136) (lf 18143888236565) (lf 18143888236565)) (lf 11437260579116744491030) (lf 14832853203) (lf 136905775456441))) (node (node (node (lf 1543577607) (lf 3252619) (lf 1543577607) (lf 1543577607)) (node (lf 29140078370853) (lf 126458199326806) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401697964) (lf 12986944727638820388896)) (node (node (lf 7674638256168252850312) (lf 3359031) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8560118009301034107016) (lf 13758931077) (lf 136904835899561)) (node (node (lf 118209782161559) (lf 3260777) (lf 118209782161559) (lf 118209782161559)) (lf 11879686289) (lf 15101206733) (lf 2056437)) (node (node (lf 1302559) (lf 123155772080156) (lf 1302559) (lf 1302559)) (lf 106115288719513) (lf 68725718491165) (lf 16980599003))) (node (node (node (lf 1122313) (lf 3326223) (lf 1122313) (lf 1122313)) (node (lf 810742502202318980) (lf 138555109113976) (lf 810742502202318980) (lf 810742502202318980)) (lf 69823216672799) (lf 107598678076773038304280644)) (node (node (lf 29139004465171) (lf 3178821) (lf 29139004465171) (lf 29139004465171)) (lf 11879686309) (lf 647245) (lf 130307497500845)) (node (node (lf 10330320810210796666888) (lf 3219847) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12282388627) (lf 134155184259268) (lf 8121131109)) (node (node (lf 8191210140627843104918) (lf 138549069316126) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9150449853405433594024) (lf 14832738461) (lf 9445872513900345131228))) (node (node (node (lf 1155085) (lf 3490077) (lf 1155085) (lf 1155085)) (lf 100616656707719) (lf 140200551768223) (lf 61029942616103)) (node (node (lf 99516071190661) (lf 3359063) (lf 99516071190661) (lf 99516071190661)) (lf 7449600047) (lf 15906513101) (lf 1144045712428351662)) (node (node (lf 828750302635262088) (lf 92368640737296) (lf 828750302635262088) (lf 828750302635262088)) (lf 101716973625493) (lf 1108007568553951430) (lf 16712130791)) (node (node (lf 35736342732825) (lf 117659824472116) (lf 35736342732825) (lf 35736342732825)) (lf 1548349) (lf 69825364418591) (lf 140203773386943)))) (node (node (node (node (lf 2483200005) (lf 17249050849) (lf 2483200005) (lf 2483200005)) (node (lf 106113677893785) (lf 126456722931776) (lf 106113677893785) (lf 106113677893785)) (lf 139100906021021) (lf 8265145767599913156766)) (node (node (lf 113811198828687) (lf 3260715) (lf 113811198828687) (lf 113811198828687)) (lf 92919941079177) (lf 106115557171361) (lf 66527500738601)) (node (node (lf 47832447049751) (lf 3375461) (lf 47832447049751) (lf 47832447049751)) (lf 11215841098488869093392) (lf 16040714439) (lf 1007733)) (node (node (lf 51129505521685) (lf 125354526933016) (lf 51129505521685) (lf 51129505521685)) (lf 105015642742935) (lf 16846151899) (lf 1153058410315284664))) (node (node (node (lf 2617434119) (lf 3326211) (lf 2617434119) (lf 2617434119)) (node (lf 55528088969221) (lf 125359358771296) (lf 55528088969221) (lf 55528088969221)) (lf 35738356244535) (lf 123709890896033)) (node (node (lf 1812111379) (lf 3506487) (lf 1812111379) (lf 1812111379)) (lf 1433773) (lf 56630687948871) (lf 68726792429645)) (node (node (lf 100615985488007) (lf 3162479) (lf 100615985488007) (lf 100615985488007)) (lf 12953460881) (lf 1008921229322190992) (lf 2056439)) (node (node (lf 86441664369572614550798350) (lf 138548935098396) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 136901614297241) (lf 139103322218715) (lf 16846119099))) (node (node (node (lf 22541666230281) (lf 3277079) (lf 22541666230281) (lf 22541666230281)) (lf 30239724216359) (lf 106115691372719) (lf 130307766132933)) (node (node (lf 29139004465157) (lf 3162439) (lf 29139004465157) (lf 29139004465157)) (lf 15906218149) (lf 1794255) (lf 69826438291503)) (node (node (lf 88520954929301) (lf 3441021) (lf 88520954929301) (lf 88520954929301)) (lf 33538661720085) (lf 1098999269451923604) (lf 7852564533)) (node (node (lf 1318945) (lf 105564391079976) (lf 1318945) (lf 1318945)) (lf 8254906427) (lf 1826911) (lf 9335178535360133824700))) (node (node (node (lf 112709673787525) (lf 3490079) (lf 112709673787525) (lf 112709673787525)) (lf 127005875364007) (lf 9371810785588483047582) (lf 13208364209916567371814)) (node (node (lf 10537312389) (lf 3490135) (lf 10537312389) (lf 10537312389)) (lf 16040468655) (lf 15906611405) (lf 16040960177)) (node (node (lf 50029859676187) (lf 117657408552976) (lf 50029859676187) (lf 50029859676187)) (lf 9002857885867424759972) (lf 1108007568553853078) (lf 17114783959)) (node (node (lf 53330676293661) (lf 136351522422836) (lf 53330676293661) (lf 53330676293661)) (lf 33539064504349) (lf 140202833862875) (lf 9445881521099197104318)))) (node (node (node (node (lf 11074084997) (lf 17249018049) (lf 11074084997) (lf 11074084997)) (node (lf 123708011454621) (lf 1753174) (lf 123708011454621) (lf 123708011454621)) (lf 106115557073053) (lf 1843297)) (node (node (lf 44533509398543) (lf 3178801) (lf 44533509398543) (lf 44533509398543)) (lf 128104447385737) (lf 9445602264933595545776) (lf 15638257893)) (node (node (lf 87421443301523) (lf 3506533) (lf 87421443301523) (lf 87421443301523)) (lf 11879702697) (lf 16040714383) (lf 1007715)) (node (node (lf 103914386186381) (lf 139648178307096) (lf 103914386186381) (lf 103914386186381)) (lf 9076626847213796245654) (lf 9224371956933029675162) (lf 2056315))) (node (node (node (lf 11208302727) (lf 3514795) (lf 11208302727) (lf 11208302727)) (node (lf 99517413531813) (lf 139653010145376) (lf 99517413531813) (lf 99517413531813)) (lf 35738356211743) (lf 9445746397716005126304)) (node (node (lf 12013723795) (lf 3522875) (lf 12013723795) (lf 12013723795)) (lf 1417261) (lf 1468229558850871302) (lf 16980484325)) (node (node (lf 6715326495144419672198) (lf 3309935) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3959857203) (lf 6107586579) (lf 2056419)) (node (node (lf 122606352326807) (lf 100066161770526) (lf 122606352326807) (lf 122606352326807)) (lf 101716973658265) (lf 139103053766813) (lf 14020088513050675347516))) (node (node (node (lf 92918464454791) (lf 3424537) (lf 92918464454791) (lf 92918464454791)) (lf 56627600613383) (lf 140200686117039) (lf 9003074085041039229124)) (node (node (lf 99516071190675) (lf 3162443) (lf 99516071190675) (lf 99516071190675)) (lf 8707709976289488437388) (lf 6241787981) (lf 16040911055)) (node (node (lf 101715094462601) (lf 3383707) (lf 101715094462601) (lf 101715094462601)) (lf 11363716796102272647188) (lf 48934106488855) (lf 16712114357)) (node (node (lf 53328528793629) (lf 125355600674856) (lf 53328528793629) (lf 53328528793629)) (lf 12685107355) (lf 69825498701911) (lf 1720444884832075838))) (node (node (node (lf 1171471) (lf 3309861) (lf 1171471) (lf 1171471)) (lf 1035923583082487942) (lf 35738221944865) (lf 127008828350631)) (node (node (lf 1237015) (lf 3227993) (lf 1237015) (lf 1237015)) (lf 12819226767) (lf 6376005711) (lf 17248919785)) (node (node (lf 102815008792731) (lf 136349106503696) (lf 102815008792731) (lf 102815008792731)) (lf 9002857885867424645268) (lf 66526426882073) (lf 16577650871)) (node (node (lf 53330676293649) (lf 1490998) (lf 53330676293649) (lf 53330676293649)) (lf 68723839311925) (lf 123710025162911) (lf 17249067261))))) (node (node (node (node (node (lf 1106053) (lf 141304358969537) (lf 1106053) (lf 1106053)) (node (lf 88521357598865) (lf 136351656640566) (lf 88521357598865) (lf 88521357598865)) (lf 68723570810925) (lf 122610245099679)) (node (node (lf 87420906365063) (lf 3408169) (lf 87420906365063) (lf 87420906365063)) (lf 26940786663433) (lf 1441187619047604256) (lf 9076843046387410583718)) (node (node (lf 30238247673863) (lf 3211615) (lf 30238247673863) (lf 30238247673863)) (lf 35737416622121) (lf 5302181903) (lf 15638077617)) (node (node (lf 981886983818403986) (lf 92369177608216) (lf 981886983818403986) (lf 981886983818403986)) (lf 1396149973036711958) (lf 6376087579) (lf 66528238960728))) (node (node (node (lf 13221666949) (lf 3187075) (lf 13221666949) (lf 13221666949)) (node (lf 7084274890716363292816) (lf 2064508) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139100905971869) (lf 12986944728738600517664)) (node (node (lf 7674566190327676371080) (lf 3473717) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8560081976655523119240) (lf 1613893) (lf 136904835915945)) (node (node (lf 118208171548823) (lf 3457383) (lf 118208171548823) (lf 118208171548823)) (lf 11879686313) (lf 15101206735) (lf 679987)) (node (node (lf 8117414157133615939732) (lf 105563585773596) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101717107974297) (lf 68725987057741) (lf 8523833403))) (node (node (node (lf 11208417415) (lf 3211535) (lf 11208417415) (lf 11208417415)) (node (lf 125905424130181) (lf 136354877866086) (lf 125905424130181) (lf 125905424130181)) (lf 69823216705591) (lf 15436906723)) (node (node (lf 1220629) (lf 3506497) (lf 1220629) (lf 1220629)) (lf 7315234853) (lf 117661570228358) (lf 15906480301)) (node (node (lf 48929945346069) (lf 3252619) (lf 48929945346069) (lf 48929945346069)) (lf 12550840499) (lf 14430134419) (lf 1728691)) (node (node (lf 122608365592727) (lf 125354929586206) (lf 122608365592727) (lf 122608365592727)) (lf 136902151184537) (lf 123709890863261) (lf 141304224653533))) (node (node (node (lf 92919001391241) (lf 3195163) (lf 92919001391241) (lf 92919001391241)) (lf 100617059377319) (lf 105015642808479) (lf 9003074085041038983332)) (node (node (lf 86321931657349) (lf 3342667) (lf 86321931657349) (lf 86321931657349)) (lf 7449485359) (lf 7315628109) (lf 140203773452495)) (node (node (lf 828750302635278484) (lf 83572547584016) (lf 828750302635278484) (lf 828750302635278484)) (lf 103915996995749) (lf 12617996332616565440534) (lf 16443547829)) (node (node (lf 53328528793617) (lf 100067638165556) (lf 53328528793617) (lf 53328528793617)) (lf 12550824091) (lf 52232909938719) (lf 141304358887647)))) (node (node (node (node (lf 1089541) (lf 17249050873) (lf 1089541) (lf 1089541)) (node (lf 123705863954577) (lf 117660629778496) (lf 123705863954577) (lf 123705863954577)) (lf 139101174472891) (lf 140202699579551)) (node (node (lf 113810124972175) (lf 3162411) (lf 113810124972175) (lf 113810124972175)) (lf 10920940892388331929608) (lf 106115691323553) (lf 66527500755045)) (node (node (lf 47832446984211) (lf 3490145) (lf 47832446984211) (lf 47832446984211)) (lf 26941055115281) (lf 14966989007) (lf 1153052362329948336)) (node (node (lf 51129505521691) (lf 1245208) (lf 51129505521691) (lf 51129505521691)) (lf 101717107957927) (lf 16846135515) (lf 141303956283577))) (node (node (node (lf 4764803079) (lf 3260675) (lf 4764803079) (lf 4764803079)) (node (lf 55528357437477) (lf 136353804124246) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808194401632412) (lf 123710025212065)) (node (node (lf 7674638256168252833928) (lf 3408183) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 385069) (lf 15369543813) (lf 16712016041)) (node (node (lf 100615985488019) (lf 3178861) (lf 100615985488019) (lf 100615985488019)) (lf 106114751733905) (lf 123709085556881) (lf 2007267)) (node (node (lf 34636831121431) (lf 125354795368476) (lf 34636831121431) (lf 34636831121431)) (lf 136902151184567) (lf 12839366271999406604316) (lf 16980598971))) (node (node (node (lf 22541666164743) (lf 3522833) (lf 22541666164743) (lf 22541666164743)) (node (lf 1026915284316102788) (lf 139654620758136) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 106115691405495) (lf 107598678076773038304280612)) (node (node (lf 15944596496389) (lf 3227973) (lf 15944596496389) (lf 15944596496389)) (lf 12685025453) (lf 181425459019852) (lf 1135037413527748780)) (node (node (lf 10330573015638421454868) (lf 3375485) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 12550824083) (lf 120960373522580) (lf 8121131061)) (node (node (lf 8191210140627843104910) (lf 139648580960286) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 9150449853405433495704) (lf 16980353181) (lf 9445872513900345131196))) (node (node (node (lf 24740957921293) (lf 3359007) (lf 24740957921293) (lf 24740957921293)) (lf 127005875314855) (lf 7084410014100092207262) (lf 57731273252903)) (node (node (lf 10268876933) (lf 3408215) (lf 10268876933) (lf 10268876933)) (lf 7449468943) (lf 14832738501) (lf 16040960233)) (node (node (lf 1269787) (lf 98965710602256) (lf 1269787) (lf 1269787)) (lf 103915996881045) (lf 999917328870719638) (lf 16712130775)) (node (node (lf 53328528777241) (lf 123157382692916) (lf 53328528777241) (lf 53328528777241)) (lf 35738222026805) (lf 69825364353055) (lf 9445881521099734106334)))) (node (node (node (node (lf 4630683653) (lf 17249050817) (lf 4630683653) (lf 4630683653)) (node (lf 123705863938201) (lf 136352327729216) (lf 123705863938201) (lf 123705863938201)) (lf 106115557138605) (lf 9371954918371161129118)) (node (node (lf 927828394321764486) (lf 3309867) (lf 927828394321764486) (lf 927828394321764486)) (lf 128104447402149) (lf 106115557105825) (lf 1621361843598311524)) (node (node (lf 47832446984199) (lf 3391845) (lf 47832446984199) (lf 47832446984199)) (lf 11215908654132681342992) (lf 13893165199) (lf 958563)) (node (node (lf 51131384569877) (lf 126454038577176) (lf 51131384569877) (lf 51131384569877)) (lf 7010591510958326464662) (lf 14967070875) (lf 1121531563521933496))) (node (node (node (lf 4764917767) (lf 3350935) (lf 4764917767) (lf 4764917767)) (node (lf 55528894341157) (lf 126458870415456) (lf 55528894341157) (lf 55528894341157)) (lf 35738356244511) (lf 1153045214564942032)) (node (node (lf 10134659219) (lf 3522871) (lf 10134659219) (lf 10134659219)) (lf 1532077) (lf 47834057990151) (lf 68726792429613)) (node (node (lf 118208171532423) (lf 3211631) (lf 118208171532423) (lf 118208171532423)) (lf 7084346957107568115856) (lf 1728595) (lf 2023651)) (node (node (lf 86441664369572614550765582) (lf 139648446742556) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115288703145) (lf 123709890977949) (lf 1144052860663316666))) (node (node (node (lf 9739988966106397196292) (lf 3293463) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 56628003282983) (lf 106115691372703) (lf 130307766132901)) (node (node (lf 10182728842672787832836) (lf 3211591) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12684992653) (lf 14631420108) (lf 1648378493358686254)) (node (node (lf 101715094462613) (lf 3506557) (lf 101715094462613) (lf 101715094462613)) (lf 11363464594523139899412) (lf 134155184144532) (lf 16980582645)) (node (node (lf 18144022470681) (lf 1376296) (lf 18144022470681) (lf 18144022470681)) (lf 94905178124558541550665754) (lf 53332690034775) (lf 9445872510601273245884))) (node (node (node (lf 95118293082253) (lf 3522847) (lf 95118293082253) (lf 95118293082253)) (lf 127005338427527) (lf 9371806279240076607646) (lf 13208337187768711561254)) (node (node (lf 12147990677) (lf 3539287) (lf 12147990677) (lf 12147990677)) (lf 12819226791) (lf 8707854109071898083468) (lf 17248936145)) (node (node (lf 10404368998033204142098) (lf 123154966773776) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9002857885867424759956) (lf 9076798001593970114710) (lf 17114783927)) (node (node (lf 35736342700049) (lf 138550545711156) (lf 35736342700049) (lf 35736342700049)) (lf 68723570860085) (lf 123710025195679) (lf 9445881518900173848766)))) (node (node (node (node (lf 13221568645) (lf 141303956119745) (lf 13221568645) (lf 13221568645)) (node (lf 106113677861009) (lf 1835104) (lf 106113677861009) (lf 106113677861009)) (lf 139101174472877) (lf 53332690051105)) (node (node (lf 44532435656713) (lf 3211569) (lf 44532435656713) (lf 44532435656713)) (lf 128104984289417) (lf 9445602264933595545760) (lf 136904835916005)) (node (node (lf 100615582834835) (lf 3539301) (lf 100615582834835) (lf 100615582834835)) (lf 106114751783057) (lf 8781650092566125265038) (lf 1007699)) (node (node (lf 103914654638229) (lf 86871887822876) (lf 103914654638229) (lf 103914654638229)) (lf 9076653869361651826838) (lf 1810525) (lf 8523849851))) (node (node (node (lf 13355786375) (lf 3547567) (lf 13355786375) (lf 13355786375)) (node (lf 95119098552453) (lf 126459138850916) (lf 95119098552453) (lf 95119098552453)) (lf 69823350956087) (lf 1153045214564843680)) (node (node (lf 14161207443) (lf 3350935) (lf 14161207443) (lf 14161207443)) (lf 3288703013) (lf 127008023109831) (lf 15906676941)) (node (node (lf 7895918115861830975622) (lf 3342703) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3557187603) (lf 1761491) (lf 2056403)) (node (node (lf 122608365609119) (lf 105563719991326) (lf 122608365609119) (lf 122608365609119)) (lf 136901614280873) (lf 15101305037) (lf 14020088513050675216444))) (node (node (node (lf 92919001325703) (lf 3473689) (lf 92919001325703) (lf 92919001325703)) (lf 56628540203047) (lf 140200686117023) (lf 9003074085041039229092)) (node (node (lf 10268876947) (lf 3195211) (lf 10268876947) (lf 10268876947)) (lf 1433647) (lf 7315529805) (lf 16040911023)) (node (node (lf 88520954912905) (lf 3408255) (lf 88520954912905) (lf 88520954912905)) (lf 11363716799950764670996) (lf 12617996333166656897094) (lf 16980549861)) (node (node (lf 18144022437905) (lf 126455112319016) (lf 18144022437905) (lf 18144022437905)) (lf 16845873339) (lf 53332690001951) (lf 1720444884831944766))) (node (node (node (lf 17043571204103) (lf 3162407) (lf 17043571204103) (lf 17043571204103)) (lf 1035927981531652230) (lf 11806208975238779502624) (lf 131407143297191)) (node (node (lf 30238247673875) (lf 3277145) (lf 30238247673875) (lf 30238247673875)) (lf 16040583343) (lf 7449747535) (lf 15906709713)) (node (node (lf 120407194837147) (lf 138548129792016) (lf 120407194837147) (lf 120407194837147)) (lf 1499191) (lf 66526963769369) (lf 2039929)) (node (node (lf 88521357631641) (lf 117659958689846) (lf 88521357631641) (lf 88521357631641)) (lf 35738221912093) (lf 140202833862863) (lf 141304359002337))))) (node (node (node (node (node (lf 1204357) (lf 17249067233) (lf 1204357) (lf 1204357)) (node (lf 106113677910169) (lf 138550679928886) (lf 106113677910169) (lf 106113677910169)) (lf 68723570810909) (lf 140202699612319)) (node (node (lf 96216999387271) (lf 3424553) (lf 96216999387271) (lf 96216999387271)) (lf 57727649128487) (lf 1441187618913386528) (lf 9076870068535266164902)) (node (node (lf 47830433718279) (lf 3318163) (lf 47830433718279) (lf 47830433718279)) (lf 26941189333009) (lf 7449862223) (lf 1153052362330144976)) (node (node (lf 981886983952621714) (lf 98966247473176) (lf 981886983952621714) (lf 981886983952621714)) (lf 1396146124410372118) (lf 104576584825608357357961242) (lf 8121024600))) (node (node (node (lf 13221798021) (lf 3195139) (lf 13221798021) (lf 13221798021)) (node (lf 8265006124671624773776) (lf 2080894) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139100905906333) (lf 12986944728738600452128)) (node (node (lf 7674638247921714299016) (lf 3506485) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8560118005452542083208) (lf 178125984538628) (lf 16712016101)) (node (node (lf 100615582834823) (lf 3539303) (lf 100615582834823) (lf 100615582834823)) (lf 106114751766673) (lf 123709085573265) (lf 13651140117477859147826)) (node (node (lf 8117414157133615939724) (lf 1277980) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 136901614297269) (lf 53332555702301) (lf 8255135803))) (node (node (node (lf 13355901063) (lf 3244303) (lf 13355901063) (lf 13355901063)) (node (lf 125906229502117) (lf 138553901154406) (lf 125906229502117) (lf 125906229502117)) (lf 34638307647519) (lf 1876069)) (node (node (lf 15944596496403) (lf 3522881) (lf 15944596496403) (lf 15944596496403)) (lf 7315365933) (lf 126457663250566) (lf 139104127590605)) (node (node (lf 48929945346057) (lf 3449251) (lf 48929945346057) (lf 48929945346057)) (lf 12148170899) (lf 14698569875) (lf 9224480056518695862450)) (node (node (lf 7010483411371519295630) (lf 126454441230366) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 136901614182553) (lf 139103322218653) (lf 141304224522429))) (node (node (node (lf 684626317392527492) (lf 3277083) (lf 684626317392527492) (lf 684626317392527492)) (lf 96218610196615) (lf 140200551833775) (lf 1892455)) (node (node (lf 99516339658901) (lf 3178833) (lf 99516339658901) (lf 99516339658901)) (lf 4228243495) (lf 14027432133) (lf 140203773452463)) (node (node (lf 828746454143238280) (lf 85771570872336) (lf 828746454143238280) (lf 828746454143238280)) (lf 103916265447589) (lf 118211661586583) (lf 2007221)) (node (node (lf 53330676293663) (lf 105565196386356) (lf 53330676293663) (lf 53330676293663)) (lf 16845856923) (lf 69825364451359) (lf 141304358756543)))) (node (node (node (node (lf 1409359877) (lf 141304224751841) (lf 1409359877) (lf 1409359877)) (node (lf 123708011454623) (lf 123158187999296) (lf 123708011454623) (lf 123708011454623)) (lf 103916399665309) (lf 140202699514015)) (node (node (lf 96217938911367) (lf 3195179) (lf 96217938911367) (lf 96217938911367)) (lf 10920940892388331913224) (lf 141300197744801) (lf 57731273498665)) (node (node (lf 30238650327047) (lf 3514795) (lf 30238650327047) (lf 30238650327047)) (lf 35737416605713) (lf 16040730831) (lf 1153052362061512880)) (node (node (lf 33537051025429) (lf 117657945423896) (lf 33537051025429) (lf 33537051025429)) (lf 105015777091735) (lf 14832853147) (lf 1153058410315284712))) (node (node (node (lf 1543626759) (lf 3293443) (lf 1543626759) (lf 1543626759)) (node (lf 29139809902597) (lf 138552827412566) (lf 29139809902597) (lf 29139809902597)) (lf 9298010295745849426076) (lf 123710025113761)) (node (node (lf 1204243) (lf 3424567) (lf 1204243) (lf 1204243)) (lf 483373) (lf 125358017388676) (lf 1117020816129425576)) (node (node (lf 118208171532435) (lf 3309933) (lf 118208171532435) (lf 118208171532435)) (lf 12953460905) (lf 14027432081) (lf 2007251)) (node (node (lf 86441664234464075638292494) (lf 126454307012636) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 101717107875993) (lf 12839492372788972978204) (lf 17114816731))) (node (node (node (lf 22541129293829) (lf 3178773) (lf 22541129293829) (lf 22541129293829)) (node (lf 1026919682631049348) (lf 139654889193596) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 106115691405471) (lf 107598678058756990325784612)) (node (node (lf 29139004497941) (lf 3293509) (lf 29139004497941) (lf 29139004497941)) (lf 15906250925) (lf 1695949) (lf 1957999)) (node (node (lf 10330573015638421454856) (lf 3391869) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 837769598330101906) (lf 134155184259220) (lf 8389566565)) (node (node (lf 8191210140627843072142) (lf 98967321215016) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 4228358203) (lf 139103053652125) (lf 9445872513900345000124))) (node (node (node (lf 86321394720901) (lf 3408159) (lf 86321394720901) (lf 86321394720901)) (lf 127004935774343) (lf 9371810785588751548574) (lf 61029808136231)) (node (node (lf 12147957909) (lf 3424599) (lf 12147957909) (lf 12147957909)) (lf 11879702695) (lf 15906480325) (lf 17248936173)) (node (node (lf 17044376608787) (lf 100065222246416) (lf 17044376608787) (lf 17044376608787)) (lf 134702859460773) (lf 1108007568553951382) (lf 16712130743)) (node (node (lf 35736342732817) (lf 125356405981236) (lf 35736342732817) (lf 35736342732817)) (lf 35738222026781) (lf 105784551419033653416149022) (lf 9445881521099734106302)))) (node (node (node (node (lf 9463472261) (lf 141304224555201) (lf 9463472261) (lf 9463472261)) (node (lf 106113677893777) (lf 138551351017536) (lf 106113677893777) (lf 106113677893777)) (lf 106115557138589) (lf 9371954918370892693662)) (node (node (lf 927837190414786694) (lf 3326251) (lf 927837190414786694) (lf 927837190414786694)) (lf 101716705222823) (lf 141300197728417) (lf 1621361843598311464)) (node (node (lf 84022336846697872777953286) (lf 3424613) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 106114751783081) (lf 16040845519) (lf 958547)) (node (node (lf 85837127663781805736280084) (lf 136349643374616) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9076653869361651925158) (lf 14698569883) (lf 1153058410315186360))) (node (node (node (lf 4765048839) (lf 3416479) (lf 4765048839) (lf 4765048839)) (node (lf 55528894275589) (lf 136354475212896) (lf 55528894275589) (lf 55528894275589)) (lf 69823350956091) (lf 1013431976714698912)) (node (node (lf 12013707411) (lf 3359035) (lf 12013707411) (lf 12013707411)) (lf 1532079) (lf 56630687883271) (lf 1639370194458083372)) (node (node (lf 118209782210711) (lf 3244399) (lf 118209782210711) (lf 118209782210711)) (lf 1466419) (lf 6107619411) (lf 2023635)) (node (node (lf 88521357615255) (lf 92369580261406) (lf 88521357615255) (lf 88521357615255)) (lf 106115288703129) (lf 16980353243) (lf 2072701))) (node (node (node (lf 9740061023700435124228) (lf 3375385) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 30239321546759) (lf 140200686117047) (lf 128108474179749)) (node (node (lf 10182836931262867980292) (lf 3293511) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 15906349229) (lf 1679437) (lf 1648386740299874350)) (node (node (lf 88520954929289) (lf 3539325) (lf 88520954929289) (lf 88520954929289)) (lf 11363716799950764785700) (lf 1761367) (lf 16712114405)) (node (node (lf 18144022470673) (lf 117659019165736) (lf 18144022470673) (lf 18144022470673)) (lf 12819341499) (lf 69825498701915) (lf 2089087))) (node (node (node (lf 112710479126669) (lf 3178789) (lf 112710479126669) (lf 112710479126669)) (lf 127005875298439) (lf 1581121) (lf 131407277777095)) (node (node (lf 12147925125) (lf 3178841) (lf 12147925125) (lf 12147925125)) (lf 11745419407) (lf 1695823) (lf 17248936113)) (node (node (lf 10404369013426366930962) (lf 125353990062096) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 9002839869819446395028) (lf 66526963769431) (lf 16577781975)) (node (node (lf 53328528744465) (lf 139650057355316) (lf 53328528744465) (lf 53328528744465)) (lf 35738221977645) (lf 123710025162959) (lf 9408965512754617893054)))) (node (node (node (node (lf 11074117765) (lf 17248821441) (lf 11074117765) (lf 11074117765)) (node (lf 123705863905425) (lf 1867876) (lf 123705863905425) (lf 123705863905425)) (lf 139101174472861) (lf 53332690018337)) (node (node (lf 44533509398537) (lf 3375413) (lf 44533509398537) (lf 44533509398537)) (lf 128105521160329) (lf 9445602264933595480224) (lf 128108608659625)) (node (node (lf 118207768879251) (lf 3359079) (lf 118207768879251) (lf 118207768879251)) (lf 12953460911) (lf 1712209) (lf 1007667)) (node (node (lf 121508719763613) (lf 92369446043676) (lf 121508719763613) (lf 121508719763613)) (lf 9076653868811560468630) (lf 68725987057755) (lf 8389615707))) (node (node (node (lf 10134610055) (lf 3383707) (lf 10134610055) (lf 10134610055)) (node (lf 125905692598437) (lf 136354743648356) (lf 125905692598437) (lf 125905692598437)) (lf 35738356146207) (lf 1153045214430625952)) (node (node (lf 12013756563) (lf 3375425) (lf 12013756563) (lf 12013756563)) (lf 4094042157) (lf 118211393151111) (lf 15906676909)) (node (node (lf 7896026205551422750854) (lf 3482023) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3959873587) (lf 1794259) (lf 2056371)) (node (node (lf 122606218076311) (lf 1294366) (lf 122606218076311) (lf 122606218076311)) (lf 136901614280857) (lf 16980386013) (lf 14020088513050138345532))) (node (node (node (lf 84122371432581) (lf 3490073) (lf 84122371432581) (lf 84122371432581)) (lf 56628540137479) (lf 105015911309471) (lf 8707908163813707907236)) (node (node (lf 99516339626131) (lf 3244363) (lf 99516339626131) (lf 99516339626131)) (lf 3288719399) (lf 5436448781) (lf 17114718415)) (node (node (lf 101715631349909) (lf 3441023) (lf 101715631349909) (lf 101715631349909)) (lf 103916265447603) (lf 12617996333166656897046) (lf 2072821)) (node (node (lf 35736342749209) (lf 136350717116456) (lf 35736342749209) (lf 35736342749209)) (lf 12819325107) (lf 69825498701903) (lf 1720444884026638398))) (node (node (node (lf 25840603766799) (lf 3211559) (lf 25840603766799) (lf 25840603766799)) (lf 1384489) (lf 1441187619047702576) (lf 9076870068535266394310)) (node (node (lf 47830433718291) (lf 3391835) (lf 47830433718291) (lf 47830433718291)) (lf 16040452239) (lf 5436465167) (lf 15906709681)) (node (node (lf 102814874558611) (lf 139647641436176) (lf 102814874558611) (lf 102814874558611)) (lf 34638307581975) (lf 1549291054346977304) (lf 66528238960728)) (node (node (lf 88521357631633) (lf 123157516910646) (lf 88521357631633) (lf 88521357631633)) (lf 68723839311917) (lf 123710025097375) (lf 141304359002305))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x29460ec843b0901 0x294e25985d90ab9 0x16452ac05f0015 0xe5439c839c94af) (w 0xdc4398837a872b 0xdee1a1839886e3 0x112c1cec79d0fb9 0x114422d82b894b3)) (q (w 0x296e38e87dc88a3 0x158a48ac9511229 0x53c42b883f11d6 0x1f5439587d094bb) (w 0x17742bc85628fa3 0x297e1db83748fab 0x29863b986090ad5 0x22aa531c95b11d5))) (q (q (w 0x299e42b8a6592b6 0x253a534c5e114b1 0x29b64858a6b92a2 0x1acc2d286250f72) (w 0x197c396866494df 0x112412983828cbf 0x21dc44882390562 0x208c41488251056)) (q (w 0x1d0c34046658006 0x2240534a718e72 0x1fb2044c4d500f2 0x12ba539c7370e7a) (w 0x152c2a786bb004a 0x14fc3af87ab0f96 0x6a41ed818694eb 0x298c42b4a778346)))) (q (q (q (w 0x1c7c1c24a798abe 0x257c4598a7b8fba 0x23bc47988391076 0x17fc2fa84d494fb) (w 0x2a06392855e94ff 0x153c01280e10015 0x1cbc2a64a838a96 0x1cf42a7454d8aaa)) (q (w 0x2a163af87cb0aab 0x44c543c3390709 0x2a2e3d487ca9513 0x1dcc2b74a8d8ebe) (w 0x131a548c125151f 0x2a4e2b6856f0eee 0x253454ac95b12b1 0x17ac3de87dd152f))) (q (q (w 0x4840054a998f3a 0x1cdc2b94a9b8236 0x33c1ac456d8ada 0x1f5608187d48ae7) (w 0x2a2e3aa87f91515 0x2a763ad87611495 0xae254fc7330f95 0x5a2227c44f08b2)) (q (w 0x25444344aa1840e 0x1ea43ff87ce90d3 0x2a96077854e9547 0x28dc4e4820f1429) (w 0x2aa64a888c0954f 0x2aae3c98769144d 0x1e5e3cc87290f2d 0x27844ed86bb1519))))) (q (q (q (q (w 0x252c46e479993c6 0x2abe3d487ce955b 0x2564558c95b1211 0x20fc4a087269567) (w 0x2ad63aa878e9283 0x18e255bc7590f1d 0x15dc3144ab99016 0x2af623582b89577)) (q (w 0x228a55fc7f90f1d 0x24fc4784ac1928e 0x299444f48f1924a 0x1dd423483989587) (w 0x274c1d789f8958b 0xeac1e089d0958f 0x2ac44754ac7958e 0x2b2641f889e9563))) (q (q (w 0x2314486c90f1219 0x2b3655488a09597 0x15ba567c7550f25 0x1c743ec4ad18bf6) (w 0x2b563d487cc95a7 0x1f72552c7671549 0x1c643c14ad7887a 0x256c45f4ad98706)) (q (w 0x2b763fe8aae95b7 0x2672432c94b10c9 0x299445f4adf8426 0x2b8e07789a095c3) (w 0xae2572c73906e9 0x22ac1c14ae78646 0xd7438c835495d3 0xd7607789e886ab)))) (q (q (q (w 0x2bae3ad875513e9 0x1f42576c0ef13e5 0x20c442a4aef8d76 0x215641d886a9063) (w 0x238a435c75f0f9d 0xac42668895120e 0x107437082b895e3 0x1db43c94af3881a)) (q (w 0x2bde5118a1b15eb 0xdd257cc76f0f25 0x2a57dc0e3068e 0xcbc24d4afd81c6) (w 0x2c06370870895ff 0x1f3a581c74b0f05 0x2c1e3b08b058832 0x2c26103845d0941))) (q (q (w 0x225e1588835112d 0xe62585c53d0a9d 0x296c2ae4b0d8eea 0x2c461358394961f) (w 0x1f3a589c7230c9d 0xae258ac4250ec2 0x11842338b178d86 0x2c6e3d682b89633)) (q (w 0x2962548c60d1521 0x1e0a58ec6271566 0x3a45714b1f8e9a 0x17343af854e95c7) (w 0x16e42e584d49643 0x2c9616582b89647 0x1f42593c9511141 0x173e2e78b298d82)))))) (q (q (q (q (q (w 0xae2595c2650729 0x2b6c4ac4b2d88c2 0x121a597c48515b7 0x8844f34b31959a) (w 0x18c43e74b3393da 0x2cd635887d08c63 0x269a59bc21502c5 0x17ec2b64b3987f2)) (q (w 0x2cf64ad891e9677 0xe6a59fc7a30fb9 0x166a5a0c7370e8a 0x170c31a4b438f56) (w 0x2d1e35d8708968b 0x1e4a44ac8950561 0xbd423a4b498ed2 0x144c3754b4b87ae))) (q (q (w 0x2d3e2778706969b 0x16245a8c4ed09a9 0x2d5639887ca96a7 0x157a5abc32f0941) (w 0x23ac4ac8b5994b6 0x2a5adc909107e 0x6625aec129023e 0x1dec1cd4b5f8b52)) (q (w 0x49c08e800a96c3 0x2d962bb856296c7 0x2d9e109841f0945 0xd3a5b4c4bd1435) (w 0xf0c1dc8279056e 0x22ac21e838896d7 0x227c3fb883f144e 0xd3c067835907be)))) (q (q (q (w 0xf7e19b89fb13d2 0xe1c5b6cae10901 0xbd43fb8a27087a 0x10041ef83bd04f2) (w 0x287c3a78b6b1416 0xcdc05d800b095a 0x269c512874703da 0x13542dc85b70b1a)) (q (w 0x9442a7855109da 0xe444fd80fb0eb2 0x20fc455838687bf 0xfe41ac889f16df) (w 0x16343da4b718672 0x2dac13c8747056e 0x282c1e188051022 0x198450f875316e2))) (q (q (w 0x8c4d3854b13d2 0x2c079802501ee 0x27ec1ef80c5016a 0x94454980fb0722) (w 0x1d643c787950a7a 0x2dae560895287bf 0x16a420387bd06b2 0x2a0a5b8c751019e)) (q (w 0x10ec1c14b739646 0x18344558a0b137e 0x227c513883f100a 0xce45b883590f3a) (w 0x251c4a94b75880e 0x2de65b587bc96ef 0x8c43cd8b7b86aa 0xec41c689d50e8e))))) (q (q (q (q (w 0x9442038b7513f6 0x3dc57e4b758e9e 0x2dd45bec9e915fb 0x196c2a88a1f018a) (w 0x172427984ed144a 0x1e542ce858909aa 0x1d645b989a70f1e 0x16a45ba4b7f8a7a)) (q (w 0x2e064068a2496eb 0x13542548a1f16ea 0x2dc4f487470b26 0x314012800b01c6) (w 0x269c5bf854f0a96 0x1e543c783df16e6 0x1dac262853d0eb2 0x19ec33e86790092))) (q (q (w 0x2dd62d487bc87bf 0x2a5bfcb6907bd 0x73a5c1c0ed01ba 0x25cc4e080ab02b6) (w 0x2e160e981fb03ce 0x17425c3c4ad0aa1 0x153c5b984ab0b1a 0xd3c3a38b898aa2)) (q (w 0x55408f8b8b96ba 0x15445a9854e971b 0x1ed25c7cb8316a7 0x2e4615b85930fc6) (w 0x295a5c9ca970f75 0x1b343854a5782f2 0x2d4c1b18746972b 0x2b841c04b979722)))) (q (q (q (w 0x25325ccc43b14a2 0x1ef41c08b9b94ca 0x264c3ce843d0e9e 0x15443fb84ad1336) (w 0x4bc00580f71712 0x16a407d8b991306 0x2e5c4c08a930802 0xf244cc853d16e6)) (q (w 0xe061be84770c36 0x55408f85671715 0x15ba2b3c37d0c36 0x1ef25c5c53d171e) (w 0x22fc4a684810c42 0x10f41c188ab12b6 0x159c5c54b978f3a 0x1e3413f8381077e))) (q (q (w 0x2e6c1c14381856e 0x2e663ce843d0f7a 0x14f40aa8b8916b9 0x10f4400899a96bb) (w 0x253441f88ab0712 0x260420085a90f7a 0x15bc07d8b5d1332 0x14f45b987471722)) (q (w 0xe0419b87190e3e 0x186c1be827905ea 0x1e3413f804904a2 0x261c1d389888703) (w 0xecc1df89e49713 0xadc5c64b899712 0x14f41d982791716 0x1c2c35e89929723))))))) (q (q (q (q (q (q (w 0xd54181851f0462 0x242c45184870c4e 0x254c41b88391182 0x1ef406284d5129e) (w 0x174c5a985930f36 0x2a4c3a381f30b52 0xfec1c8838d1302 0x26644c48b730ea2)) (q (w 0x9fc30d853d1722 0xe045c483510f1a 0x1f0c3a343818092 0x55408f854f069e) (w 0xe021c6c53d1716 0x10f41c14381901a 0x1f0e3ac87948f1b 0x36400543818702))) (q (q (w 0x2d743a34b9181ca 0x9e415b838d069e 0x2e2c1d983bf023e 0x2e6e29e87591316) (w 0x3ec0628b531525 0x22ac451838706b2 0x25344a9883f1072 0x26042d484070f7a)) (q (w 0x2dcc3a8879d0672 0x26644c389891336 0xee41d688051022 0x14f43ca8b9b078a) (w 0x186c13f83810eb2 0x286c25e804904a2 0x19e433e867b16fe 0x2db41c143818ed6)))) (q (q (q (w 0xe342b348a3887a 0x274413c82b71716 0x26341d983bf078e 0x12f402487590f2a) (w 0x19e433d8b7f1436 0x253a1c0c3810ed6 0x261e24085679552 0x19e43b58381156d)) (q (w 0x2a4e072816a8703 0x2aa644389471185 0x14442cac5950c21 0x2e5a5a9c1cf038e) (w 0x289c51283fb0ea2 0x94419c8801101a 0x1e543c783b313f6 0x282c33c876b0eb2))) (q (q (w 0x1e541e283bf13d2 0x2dfe33c876b0eb2 0xd5a5cbc7b30e8d 0x101c2d48b9b96f2) (w 0x2dfc4c64b9d8ea2 0x228a1c0c3810af2 0x2a5bfc3f903e6 0x15bc0128b9f816a)) (q (w 0x16342c9854b0a9e 0x79c4c14ba18a7a 0x133455689349747 0x14f45b94ba58daa) (w 0x2c3a5d3c049098a 0x20e441d895f11e6 0x176c1c188af1166 0x251c4774839887a))))) (q (q (q (q (w 0x1574477c95f1077 0x20e438f872515ae 0x1ea43f648398bb6 0x2ea64a388ae961f) (w 0x1f741c18bab92be 0x2ebe4a28828975b 0xae25d8c0031122 0x251c4434bb38846)) (q (w 0x2ece2088bb2910f 0x13340018baf11bd 0x1f6422086d4975f 0x1ef25dac79d073a) (w 0x1ef25dbc837129e 0xce41ab4bb994da 0x2ef638d864c9777 0xe0a5dfc5db0ab9))) (q (q (w 0x109c15c4bc18672 0x2acc3ee44138826 0x20ce41a88329787 0xae241ac3470185) (w 0xddc1ba845f05a2 0x18925e2c34306f6 0x243c4794bc79216 0x1d1a5e4c8b311e7)) (q (w 0xd2415c45978b2e 0x2f3621e8bc09797 0x1d1a5e7c43d1759 0x1e743de4bd18f56) (w 0x17842258bac97a7 0x29b43154bd58f3a 0x2f5e226849c94db 0x2f663128acb0901)))) (q (q (q (w 0x12025edc9870f79 0x2f7e1ac8bdd959a 0x1c2428586c509a9 0x2ee43124be18e1e) (w 0x1c3c16787069773 0x2f96558862497c7 0x1b325f3cbc90ac5 0x9e25f4c70717c6)) (q (w 0x2ada14bc2ef052e 0xae25f5c6790ed6 0x159c3dd4bed8f62 0x2fc61fd88a297df) (w 0xe1a5f9c33903f2 0xce42b18bf59792 0x2fe62ed8bf78212 0x19e45fdc76b0f1d))) (q (q (w 0x218641e886097fb 0x20a641588290005 0x196a415c83f15d1 0x21640a84ae98eae) (w 0xbd4177849a97ff 0x1c3c27586cc9803 0x5ec0e54c038e12 0x301e029814e980b)) (q (w 0x24f2604c543172d 0x1ac43854c0b912e 0xe62607c51f181b 0x304e1398c119796) (w 0x222a60ac34306e5 0x20f445a488b907a 0x305e13482b8916b 0xac241ec83d1151)))))) (q (q (q (q (q (w 0x224415848a99762 0x2ec639183829123 0x133260cc71b0c95 0x102415c48df91be) (w 0x108420782b89837 0x20044068a4e983b 0x30860be859a983f 0x2162611c7af0c0e)) (q (w 0xdd2612c8a112a2 0xb441ba4c278046 0x2fe05f834e9853 0x1e34615c71f15ad) (w 0x242441f88ab12b2 0x3052616c1f90c52 0xe9c1bd4c2f874e 0x30ce364865c9863))) (q (q (w 0x269261ac1010711 0x1f7261bc1f903da 0x30ee3c68c398e3e 0x208e41288230005) (w 0x2222412c44b1869 0x30f642e8889927e 0x158261fc1ed0c49 0x42419c8c4197ea)) (q (w 0x20dc2e98bc69887 0x3116082814e978f 0x230c42dc94710b5 0x3ec062814c988f) (w 0x312e21d83889893 0x2f962ed8be5177d 0x26ea626c7a90fdd 0x10dc6054c4f8206)))) (q (q (q (w 0x1f643ee82eb0daa 0x2ff63aa8bfc98a3 0x314e062859d0a9d 0x27e44f38bf91419) (w 0x315e2db84d498ab 0x14f42a8854f09da 0x2ff262cc755098a 0xef43ca4bfd901a)) (q (w 0x316e3ad86790ed6 0xe1a62ec9090c49 0x1fd262fc5610e4a 0x19f43b587b51002) (w 0x131428884d317fa 0x12b43304c618092 0x31960058b9518c7 0xd9c63087470a82))) (q (q (w 0x19f433c876b06be 0xacc5fe875b0cf6 0x133c17782f5056e 0xd7e02484c50a16) (w 0xddc630c34718c9 0x131428584cf15fa 0x9245ca4c658eb6 0x1504633c00b172b)) (q (w 0x131428584cf0e8e 0xd7c63283650eb6 0x19ec5fe82b305de 0x1dac02486790cfa) (w 0x22ac4758c5e98cb 0x319440087b498bf 0x19e43b5835f0f22 0x134c15b8bfd0eb6))))) (q (q (q (q (w 0x10b21afc049098a 0x14f45b987950772 0x1243b5835f097a 0xacc3ad8bfd0cf2) (w 0x12f41ef435f856e 0xd1c6334b73931a 0x31963ad837506e2 0x1c2a630c36118c1)) (q (w 0x9342a085510cb2 0x31841bc8b950016 0x19ec33e867918ca 0x2ff462d8afd0eb6) (w 0x133c1af82ef0566 0x1245b984c50a16 0x2bf61d3879486bf 0x1dac62d835f04f2))) (q (q (w 0xd7e3ad86790092 0x2f6a5cac10918bd 0x1e74451843d0e32 0x3186068815098b7) (w 0x18a43dd8303181d 0x22fc484894d090e 0x31960808b6e981f 0x15ba5b6cb6d1781)) (q (w 0x319e31280fb0ba6 0x31a65178bf9140d 0x2fe45f9881b1419 0x26345fe8b7318d2) (w 0x2fce25882510702 0x1d1a5fcc0490989 0x7440bd87b5017e 0x2fe426985150a22)))) (q (q (q (w 0x3ec2188b711346 0xe744dd85350e4a 0x25643ea8bbf0ac6 0xfec607883f11d6) (w 0x176c40d8c5503f2 0x1d443ce8bf313fa 0x12c43eb8b7318d2 0x19f433c82510ed6)) (q (w 0x2ff44c683810cf6 0x1ef25b9c75906be 0x2fe61ac8bf38e3e 0x315641b88a1129e) (w 0x20dc21888c10901 0xd643cd88a10fee 0xfec0fc875116e2 0x2f1c4504c69819e))) (q (q (w 0x7e43a8835918d2 0x2f1e2d480cf07f6 0x2822431c94910c5 0x31ae5b98c699002) (w 0x2db25d3c759174d 0x2e545b44b6d87f6 0x12c43de894d107e 0x2e542ce8a82972b)) (q (w 0x10c43fb873d0f36 0x124128876b16da 0x7e43ac83810cfa 0x14441fd8751131a) (w 0x1eec1818c0c9507 0x20fc45f894d090e 0x310c084871d18be 0x142c25e8a831462)))))))) (q (q (q (q (q (q (q (w 0x19e412884b1174e 0x31ac5b983810cfa 0xfec3a8898d03f2 0x2dcc40089b49507) (w 0x319c1c34a839506 0x28c4455890b0a7a 0x2284621883f106e 0x2dc41ac871d113e)) (q (w 0x2a0c06785a9178e 0x1dac258875107f6 0x2dcc1c0867d04a2 0x26340fc8c6b0672) (w 0x286241bcb73183e 0x206c5b988371002 0x158c5588628906f 0x228608189be907f))) (q (q (w 0x19e43b583ad0f29 0x2a241bc8370eb2 0x20dc5054a838656 0x2dce256854c906f) (w 0x18425cacbfd1449 0x1f8e28887e30b26 0x2e9e4eb85db13c5 0x2da45e3c5db144d)) (q (w 0x242c312880117fb 0x30364c681f90702 0x1ef43ce8801144d 0xfec6068951129e) (w 0x1d1a4a7cb950ea2 0x2ed2606c5410696 0x252c4ad893512b2 0x13343ce88dd181e)))) (q (q (q (w 0x13dc3338a2717fa 0x253c2d2859f1002 0x19e45ca83fb0ea2 0x26340fc83810cfa) (w 0x2e560bc80c2929f 0x253c4f44bb581c2 0x20dc4f4494f86be 0x1fda1afc35f129e)) (q (w 0xd7c5f5483788c6 0xd7c1ef898c86bf 0xf7e40089f686bf 0x1d444aa88a717f1) (w 0x27ac25e838c929f 0x1fe415b89f71072 0xf144fa827913ce 0xecc5c483bf078e))) (q (q (w 0x1dac12887950f1e 0x19ec33c80490962 0x2bac1af81410702 0x2bae02f80a493eb) (w 0x1dac5fcc3b30f85 0x2f3a5fec35f0cf2 0x256c4414bcf8672 0xadc1c6878e9887)) (q (w 0x1e541e3804904f2 0x19e43b584bd06a2 0x2ff44fa835f0cf6 0x317e4068790871b) (w 0xd7c33c876b078e 0xbbc406870e98cf 0x19f433c8c6704f2 0xe34262850b17fa))))) (q (q (q (q (w 0x17342a7438d8092 0x31ae0be81a498cf 0x4940e38a5702c5 0x7ec4e5897d14af) (w 0x13f436a4c6d83ce 0x272c2f087df0c52 0x223c4a5893514ae 0xc2c1f6897d0562)) (q (w 0x31b424288a30622 0x10f419c80491722 0x22fc2588839145e 0x257c455895b1212) (w 0x9445e688af128e 0x295e19c8b7e915f 0x844242831112f9 0x295c4d988af03a6))) (q (q (w 0x278416e82f705ea 0x1e5445f83c704f2 0x10f45e688ab12b6 0x124128881b142e) (w 0xf1c4f048ab940e 0x6140608746915f 0x199c4558c1e8183 0xd7c1c086790ed6)) (q (w 0x1e3c5fe838d13ea 0x1e5a1c6c6790ed6 0x74c0b548ab878e 0xe363ac838c93eb) (w 0xd5a52bc43b1781 0x76c5dc4b9197ba 0x26f25eec751080e 0x1e525e7c9bb179e)))) (q (q (q (w 0x1ed40604c6d8766 0x3042cc85968183 0x73c060c0bf03fa 0xadc17b82f503a2) (w 0xf1c1e28279179e 0xd4402482510f2a 0x18442c88b8e8b2f 0x144430d80491716)) (q (w 0x31c61e387c298df 0x1dac5fe8c6f0b2d 0x1edc1af867b0cf2 0x165e1c6879d0eb2) (w 0x2e2a5fec53d0add 0x3040e84b8b897a 0xbd45c589c116a6 0xf1c13c82b705ee))) (q (q (w 0x1243b587c30766 0xd7c30d867b0cf2 0x174c2ed838d0f6e 0x3063ac83510b2e) (w 0x25342a6859d0f71 0x23ac54d895b095a 0x9442ed8563179e 0x3ec3ce87510962)) (q (w 0x2e1419c8bf083a3 0x1b340e889fd141a 0x133c285870b0d62 0xa5c3db8251098a) (w 0x2e320aac1550092 0xbd40aa84bd0a7a 0x9e415982b705ee 0x1f0c1d983c7078a)))))) (q (q (q (q (q (w 0x19ec33c80490ed6 0xd7c1c0861b0cfa 0x1d641a8838d0f6e 0xf943a341558182) (w 0xadc13c41d187ce 0x1d1c3ca834f078e 0x185c2c881230236 0x15a428887e30c22)) (q (w 0x1dac06081550092 0xd7c30d867b0cf2 0x2f52060c75906a2 0x2a5460741558672) (w 0xfec22181e70fba 0x1d441e2815513f2 0x9443e185e10f3a 0xe0433e86790ed6))) (q (q (w 0x31b4060838d06be 0xd7c3ac86790ed6 0x2ab448240c1944e 0x1bc5754155899a) (w 0x165e3d8883687cf 0x121a04bc2f7012d 0x101c4d246118622 0x30640080c08c2f)) (q (w 0x2e2c5c78b5d0fed 0xecc1e3827905ea 0x1dac3ac87c30a7a 0x186c33e86790092) (w 0x12f41af838d0f6e 0xefc3ad87948fc7 0x1d1c19b8bd4906f 0x27dc0928b5d1372)))) (q (q (q (w 0x14f43f18b8b1712 0x12f441b87590f86 0x19e4024876b04a2 0xd7c0a0861b0cf6) (w 0xe36060838d0f6e 0x27ac4f3883907bd 0x9445c483bf078a 0xd7c0a083810962)) (q (w 0x19e43e1838d0182 0x105460d40c18ed6 0xe06168842c86bf 0x19e43b580c1156d) (w 0xe3656183588183 0xf7e2428ae10711 0x19ee3ad83a70f21 0x19723f1c5fb0c6d))) (q (q (w 0x206451d48eb89de 0x279e5f580c1120b 0x1542556c4a50a99 0x20044f34aeb8a7a) (w 0x110c3ee49e797d6 0x1c8c3264b538bd6 0x1f0a5c2c35b16bb 0x13ac3844b8b878a)) (q (w 0xbdc04c4b8d8e1e 0x127418e835e971f 0x19541b94bcf8942 0x1e4c39987390f9a) (w 0x2aa5eac75b0f2e 0x5cc5784beb8116 0x251c4af4bf182e2 0x306e3ac8792981f))))) (q (q (q (q (w 0x31b615982b508e1 0x31be00380050279 0x31ce3ad881d15e9 0x1eec5bbcb77122d) (w 0x31de2fb856a98eb 0x309e1a18c27185d 0x30be2a185f10ad5 0x1dec09885450ae1)) (q (w 0x31ee098800a98f3 0x31f625182cb06e1 0xae263fc05312e1 0xdca640c40b0836) (w 0x320e15a8345049a 0x321602380490735 0x321e36886d315e1 0x9ea644c6430d01))) (q (q (w 0xe6c1cc8c8505ea 0xdda645c12b0ae2 0x3236075816b0036 0xe2a52cc5eb14b1) (w 0x257c45887e10e3e 0x248c4928947127e 0x324618f84a0991f 0x128425184531901)) (q (w 0xae46408bd69927 0x2f5e6498329063e 0x245a647cc8f0ce5 0x243c48d4917928e) (w 0x256656489589237 0x248a564c6b10f99 0xca42274c0f981e 0x249264ac49d0946)))) (q (q (q (w 0x149431e4925927e 0x32662fd863c992f 0x326e29285f70c79 0x9ea48fcc43123d) (w 0xe5c1cc82ef024e 0x2fc603f8bf09887 0x5bc03e807f1151 0x75c0d881b502e2)) (q (w 0x15c433c839a80fb 0x24fc48c46798256 0x5a400c81649233 0x32762ce854c927f) (w 0x1a7464fc7570f29 0x1a843cb4ca18ed6 0xdd41eb83809947 0xbbc250438186ee))) (q (q (w 0x329620a835f089e 0x12742518327089d 0xc740458300994f 0x10541af8ca5089e) (w 0xca415c4ca5994e 0x1274251844d08a6 0x32ae13983969953 0x19d2656c7490efd)) (q (w 0x113415c4caf8962 0x32ce0bd83e89963 0x32d600c801b06e1 0x1f3265bc6911441) (w 0xbc45924cb98d76 0x32ee01e8684964b 0x1fba65ec0ef0aa1 0x1d0c1b94cbf8e76))))))) (q (q (q (q (q (q (w 0x1d0c1bb4cc18e5a 0x14f465e4cc38e5a 0xbcc3f74cc58ece 0x20ce419800285e7) (w 0xe6a663c31f06bd 0x114c1af4cc984ee 0x73a665c4a30942 0xf5c2384ccd8116)) (q (w 0x33462218a98999f 0x10b2596c4671659 0x9241bb4cd3856e 0xbe41cb4cd58eca) (w 0x1ea423387ef19af 0xbd41cd4cd98eea 0x19ca66dc34306f6 0x1de46554cdd8c82))) (q (q (w 0xdec66d8cce9957 0x30a66148376999f 0x4fa547c5f9151d 0x231a66fc007000a) (w 0x258c24188c79192 0x336c5e28cce8907 0x2eca5e2c34306ea 0x1fba667c34319b2)) (q (w 0x246c42f4cd997da 0x83c22784a09237 0x338e022839699c3 0x153a491c9471245) (w 0x103415c49478b7e 0xadc2174ce5883a 0x190c33f4ce78566 0x33ae00e855099d3)))) (q (q (q (w 0x1cdc39480ed02d6 0x33be22a839499db 0xe7243ac8c910e9 0x1e743ed4b939726) (w 0x33ce3ce8b5299e3 0x1fd43f886e117d9 0x291c20089ae99eb 0x289420089a699ef)) (q (w 0x33cc2218b2e99f3 0xd0c0918ac4965f 0x165c55e8cf4958b 0x32a255ec7710db2) (w 0x128a665cccb198e 0x198a67dc4150652 0x1fc267ec7cb0e76 0x33fe5f682b908c6))) (q (q (w 0x1fce3f987330fe9 0x1fd64e381131405 0x34061a18347027d 0x2e3a681c5eb0739) (w 0x10404b4b8f8082 0x25e3b78c308083 0x2fa618c76d156d 0x1dbc33d40bf87ca)) (q (w 0x19ee3b687c287cb 0x30ca562c3a51589 0xe9c6134c338eba 0xf9e10883e6984f) (w 0x32f2631c76318c5 0x44c6254cbd8ece 0x33f63ae8cfc9a0b 0x329a609c7791825))))) (q (q (q (q (w 0x1d3c5374ca78416 0x2f762d48bdc94df 0x329233cc7770cf1 0x20bc0014ca58416) (w 0x209e4138002905f 0xac2001c82d0005 0x223c158482d911a 0xac644982b0911b)) (q (w 0xf52164c8990591 0x22e41ea488f916e 0xf5645d83d49127 0x133244cc8db0999) (w 0x238426648b791ba 0x22ee47184cc9173 0x161a266c8e50999 0x250c393458791fe))) (q (q (w 0x21b64ad886c8e4f 0xb22447c95b111d 0x254444942c992a2 0x161e4a885869127) (w 0x21ca42fc90f10bd 0x23244264873921e 0xf5646483d4909b 0x234a43ec94910f9)) (q (w 0x252449948c99292 0x20b64a4882c91a7 0x21e244cc9491131 0x252c41348799296) (w 0x22364a5888c904f 0x233245bc94b116d 0x251447d48cd928a 0x237649c892a91b7)))) (q (q (q (w 0xac2001c9390005 0x24e445c42b19272 0x212648388489173 0x235a467c907119d) (w 0x241c41748d7920e 0x22ee48388ba905f 0x309a425c8bd1095 0x304c1ca48bd8eb6)) (q (w 0x238e2688a7491c3 0x322a472c7331741 0x1404448fb8ef6 0x23fe1188b848113) (w 0x241e53986df09a9 0x10ec5448ae108f9 0x19461188650921f 0x24ae1188b1306ad))) (q (q (w 0x1b0448385fd09a9 0x16fc2a78a850a7e 0xfec4d949078ebe 0x1a4c50f493387f2) (w 0xcf419d88a89273 0x250e1aa8359045e 0x1d4c59389151255 0x10ec08983849257)) (q (w 0x25263bc8684928b 0x22d41c2494b84da 0x112c52c895192c6 0x1c1a4adc1130672) (w 0x1f3a52cc6bd0a56 0x10b41ba4a7585ae 0x2c4e39f87b11852 0x2e16121834706ed)))))) (q (q (q (q (q (w 0x1542586cb2d1619 0x1b643844ba1894a 0x10ec5044c138d46 0xce44a24c278886) (w 0x341e12083769917 0x2682589c72b1625 0x2902684c3fb0802 0x18d2685c7490e96)) (q (w 0x343e2fe8d0d8a4a 0x27ea688c5410015 0x27ba689c9bf0876 0x6d268ac74b0e9a) (w 0x6d404081b117e2 0x243e1fc890e8103 0x2fc619c838d1511 0x24643264d178876))) (q (q (w 0x17343e84d19914a 0x347622d84a09a37 0x127418e83271961 0x114c2504cb18946) (w 0x32c4672831d1a3f 0x348e25285529a43 0xd14692c02306e5 0xb3c58d4c839906)) (q (w 0x306a167c7d10f9e 0x96c4544b1b8eda 0x1ea43f8425584aa 0x8c169824c9a4f) (w 0x1f3c39f837306ea 0x320c1ba4d298fa2 0xc7415c4c83868a 0x3f44144327864e)))) (q (q (q (w 0x2cfe2eb8b3e9a57 0x3372696c0cd02a1 0xd146594d2f84b2 0x151409780c29a63) (w 0x37c0bc83471a67 0x214e00188529a6b 0x3f469bc3410709 0x175e2eb86249a73)) (q (w 0x214269dc7ad0f9d 0x16842eb48518006 0x34f627880788baf 0x153a69fc101029d) (w 0x1d842e68d4181ea 0x3f4063814c9a87 0x351e12c86749a8b 0x3ec53d4d498c82))) (q (q (w 0x352e2b585710ba6 0x153a6a6c4f30f9d 0x181426a4d4f81ee 0x31c4174d518c16) (w 0x355612b83869aa7 0x34aa6abc45d093d 0x31242b74105820a 0x18a42ce85d30a9e)) (q (w 0xe12624c53d0c56 0x2a5453d4d2b8202 0x29ee4888909116a 0x127a6acc0c50a9d) (w 0x842574d5b8862 0x182c2b64d5d89e2 0x35863d087bc9abf 0x4be09781350015))))) (q (q (q (q (w 0x1f6a63dc13918f5 0x2b526b1c2e105ca 0x1b0c2284d658ffe 0x355e4048d569acf) (w 0xc5618a882d1135 0x35a6291889911cd 0x35ae253883311a1 0xe841ba4d6d802a)) (q (w 0x1dec5fe4d6f8686 0x35ce3fd8b0e9ae3 0x35d63bd813717f9 0x115c24d841519e9) (w 0xe226bbc8090742 0x1f026bcc2e105be 0xfc46b04d7b857e 0x35f61058d569ac3))) (q (q (w 0x1acc26c8c190f71 0x35e42880d69833 0x1e1a428c77717f9 0xd433a4d7f8afa) (w 0xb9416f8cdc806b 0x36063a5878499bb 0x140628085070ce1 0x35be3b084191add)) (q (w 0x129a01ac0330069 0x359c56a4d8389b2 0x361e36c870e9b0b 0x30526c4c6410c95) (w 0x362e1d087610832 0x3636503881513f1 0x20a448180c70b5d 0x113a6c7c8df1172)))) (q (q (q (w 0x1cfc3e74d918d86 0x1e943ee4d9386f2 0x1c8c3254d95886e 0x364e3b08d929b2f) (w 0x1f2a6ccc6d90fe5 0x13f43ec4d9b8d62 0x12026cec5df0c52 0x14f46a04d9f886e)) (q (w 0x9c0054da18ece 0xfc421a84809b47 0x369e361824c9b4b 0xa2a622c04d1889) (w 0x1444174da98026 0x35ee1608d7a9b57 0xa326d6c76706ed 0x12126d7c85d1112))) (q (q (w 0x4041c34db1887e 0x154427685d09b67 0x36de36f8b0e9b6b 0x1d8421186c315a9) (w 0x36ee0fc8a0a9b73 0x2a26dec3210571 0x25f26dfc08d0a52 0x2aba4bec9670b9a)) (q (w 0x37063b08aaf8ff6 0x80467a8329093d 0x1ada6e1c80908ba 0x1b526e2c8bb125e) (w 0x24e46bf4dc7927a 0x367e1f88d9e9b93 0x372e182830b1129 0x373636e82730d01))))))))) (q (q (q (q (q (q (q (q (w 0x33d26e7c7fb1b71 0x1dd422b8d770652 0x1d142a74d779012 0x1214554828c9ba3) (w 0x374e12984391553 0x2bc26e4cdc91445 0x230c2404d959b2a 0x375e3d687d29bab)) (q (w 0x372a422c8450105 0x303c3ef4dd9905e 0x30ac1c24c0f9a5e 0x33d2615ca65152a) (w 0xa326edc80908a2 0x114466c491f923e 0x33664048329063e 0x127a6eeca950fb9))) (q (q (w 0x19d26efc3330416 0x19043478d2f0a06 0x111c4544de184b2 0x36cc1c4833f0682) (w 0xb043264de38202 0x378c38c822d0512 0x22d444589151b66 0x20926f1c9271242)) (q (w 0x1f326f2c14f14ce 0x4046f24de78de6 0x235e46b88949bcb 0x20946f4cbab14d1) (w 0x37b60b788269bd7 0x37be1d386a10cf5 0x2c3da83dd1179 0x1d1c09c813111ca)))) (q (q (q (w 0x14f440688010ade 0xd0c3b6875b1636 0x22f66f78645074e 0x164c3da83dd1905) (w 0x200435086450e8e 0x2c6c29e867b101a 0xe9c45e876d0eb6 0x239613f88bd8686)) (q (w 0x153c2a884ed095d 0x37c600380e31bdf 0x14a42e881ff0149 0x2f4a6f9c4d3011a) (w 0x37d621e8987930e 0x30c467c8801144e 0x131c26a86a10b72 0x186c3db874f1be6))) (q (q (w 0x1eb43e64df38b3a 0x1bfc15c8bb31bef 0x14a4053832b0642 0x203462c8c31011a) (w 0x13b40108df3144a 0x2c07b854f0aa2 0x15ac0238df10276 0x1db43ad853d0ade)) (q (w 0x20926f9c9fb143e 0x231c45a8485050a 0x37240a08df2850b 0x148a6fccc7f0096) (w 0x312431288e709b6 0x12e442f890d1192 0xe2433a8de11166 0x288432082591bc6))))) (q (q (q (q (w 0x4043b6868b0d42 0x29a414289629193 0x23246188801144e 0xa16029804d00a2) (w 0x217c46a8d45104d 0x19d46f088b30972 0x190412c8de30712 0x269c34586a11442)) (q (w 0x28944068d431862 0x1443ad853d050a 0x26fc6898101009a 0x3762142c5d313f6) (w 0x22d46cf84851a72 0x10f41ce8963118e 0x16842d38d689193 0x2a546578d4a91cf))) (q (q (w 0x244448488b5167a 0x30b436888e70c4a 0x28843208259181e 0x30c44d3868b0d42) (w 0x14c3b6853d1a86 0x2324512880d087a 0x18345138051009a 0x27ec6fc85d3050a)) (q (w 0x282c50f8dc911ca 0x212c1718082850b 0x22fc46c81b5090a 0x22cc53284b910e6) (w 0x378c1c486751bc2 0x1a84510864104b2 0x289c4008c310d16 0x37b40d842e39192)))) (q (q (q (w 0x22cc25c887311aa 0x378c1c486751bc2 0x1a84510864104b2 0x350c61889a70d16) (w 0x344c1718a25101a 0x14c0268051137e 0x235a171c9fb0a7a 0x120425c830b07de)) (q (w 0x249445f8675090a 0x1b4436988b114ca 0x190412c8c0f0712 0x269c34586a11442) (w 0x28944068d431862 0x1834513843d1192 0x27ec6f985d305c6 0xa140a3853d117a))) (q (q (w 0x13463f8a1f1416 0x9fc0a0804b00a2 0x1b0c3e641479b92 0xb8e15c8bb3050b) (w 0x15bc2b580470275 0x1d6c29e8df10973 0x1e745dc484b8eda 0x153c5a8855091ab)) (q (w 0x1fb439d868091af 0x239635088010db2 0x239e3f6873b0cfd 0x1a8447286d90182) (w 0x22d449348e59002 0x2f6a607c38316a3 0x12025edc5a90802 0xc146e94bef97de)))))) (q (q (q (q (q (w 0x299e5338388985b 0x2da43434c49829e 0x20ac4414caf8db6 0x344c3068a269a8b) (w 0x299454a8c3a9a97 0x289c30689be9877 0x374e350878e9b3f 0x288440086a11861)) (q (w 0x20046184de3944e 0x1d3c3ce8bda9bdb 0x3d46fcca25134e 0x182c61888d7101a) (w 0x28844df86a10c0a 0x18926fdc53d0eb6 0x22241454acb9596 0x96448f86749bfb))) (q (q (w 0x37e248fc68f0c82 0x10f446b8c590b72 0x247c5108de3097a 0x746f989710622) (w 0x2c07b85511616 0x15ac42581350962 0x37c450f876d0ade 0x22f44fd875b0a7a)) (q (w 0x217c0a5484b84fe 0xe2406288b318b3 0x1824080825911ae 0x352c6cf8de30c06) (w 0x352e4fd853d144e 0xa407e82331151 0x12040a5828b07de 0x215c44189a70016)))) (q (q (q (w 0x3d407b830b117e 0x30b45548c3b018a 0x182c347825911ae 0x287c4df8dfb0c0a) (w 0x10f42e9853d1be2 0x1d6c0a0884b1a96 0xa613f88bd13f6 0x350c0d8818f134d)) (q (w 0x289443984810296 0x37ac45988bf10ae 0x40421e88251876 0x152c00684ae81fb) (w 0x289426885891192 0x30c4657880d0c2a 0x96412b8a210d42 0xa40d580fd04a2))) (q (q (w 0x212c2e98d4b0fae 0x282c29e88bd13f6 0x9fc30d8141028e 0xa66e4876d0eb6) (w 0x53a07ec7f915a9 0xd7a0a3c28d187a 0x329c6528bcf05fa 0x206c58d42338416)) (q (w 0xa66e480290772 0xfbe194831f0571 0x1142425cc6510ad 0x1cfc1bb48bd9b72) (w 0x372440d8dba9193 0x8cc4b84aa98052 0x36ec1dc8c2d937e 0xa40f081f71552))))) (q (q (q (q (w 0xc8405440299b92 0x22fc53283849553 0x10ec2f08c2a9877 0x31962b38486987b) (w 0x9e2615c43d1855 0x3296342867f05f2 0xdd21efc25907bd 0x353407e4ca79a4a)) (q (w 0x2b261f58ac89a4b 0x1f626a5c5450015 0x1f62559c6251566 0x1b7c5f44d4d8f3a) (w 0x1b042e48a8c9b73 0xc8404580a89b77 0x1b8423587ee9b93 0x3d460e83749bc7))) (q (q (w 0xa60148a1a9be7 0x37e63b488010f1d 0x27026fdc54906f1 0x369c1b94dff8202) (w 0x1ccc39c87cd194e 0x36c61848db09c03 0xe12701c57d1445 0x12ba702c1010876)) (q (w 0x14043144e0789de 0x10e412e83828a03 0x41412f838684bb 0x41644a8891105e) (w 0x382627e84f90ce1 0x1bc00545018a02 0x16c030800a9c17 0x383e01489d49c1b)))) (q (q (q (w 0x384605580170151 0xe5a709c30f090d 0x180c2b54e1584ca 0x312e0808c4a9c2f) (w 0x19fc4f3c9e70d01 0x1eea70cc7690fae 0x144c2634e1b87f6 0x16c426a46778cee)) (q (w 0x131270fc5bd1c3b 0x388602385110ad2 0x2a4055801700f1 0x2b3e4078ace802f) (w 0x11be23782b708e5 0x1542239c8031691 0x105463e4e238eb2 0x313263ec80b08a2))) (q (q (w 0x18b43184e258eea 0x389e40987ca8c63 0x1f2a714c5bf0a99 0xfbc68f4e2b8d76) (w 0x38b6654840d19ca 0x592664c7791991 0x1b6466c4e2f8256 0x4945684e318ee2)) (q (w 0x32ee01d8cba95a3 0x2d22719c01b18c5 0xec0b34b49900a 0x1c742af4e358736) (w 0x1894558855e9c6f 0x38e6095856e9563 0x359271dc74d0efd 0x1b84672849b0de6))))))) (q (q (q (q (q (q (w 0x1e745ee4e3d989a 0x2edc4ae4e3f8bc2 0x101c1ce8bb78f3a 0x138c0cc4e418b52) (w 0x390e3ff8c4c89c7 0x5aa716c8151c59 0x20443c94e4580be 0x1640054e478eaa)) (q (w 0x392e35087949c93 0x39363aa880d0f25 0x2d060958b410ae1 0x15bc727c511098d) (w 0x114424e4e518ae2 0x16745584e5399f6 0x9c32b824c9cab 0x59401c816a9caf))) (q (q (w 0x2ee438e8ab09cb3 0x29b653687c09cb7 0xddc72ecc290499 0x398603a80ac9cbf) (w 0x1972731c76706e9 0x1e42732c6bf048e 0x1a02733c76b0d42 0x1972734c67f0182)) (q (w 0x1a9c3c84e6b8c86 0x190c5744e6d9002 0xbf466b4e6f8d3a 0x4b4099800a99af) (w 0x39ce29e85709ce3 0xd0c3b78ce3012d 0x338e45e8e3c812f 0x2a8a73ac04504f5)))) (q (q (q (w 0x189273bc41f0b9a 0x190c7344bc39786 0x1e4273cc76b0d3a 0x126a73dc76b0d3a) (w 0x23c433a4e7d8dfe 0x39fe29e854a91e3 0x395a740c7691a4d 0x20143f84e579852)) (q (w 0x3a162df87d09d07 0x39ca690c2231a41 0x6fc0d14e878272 0x14dc55841bb8376) (w 0x121a0dfc59f0baa 0x15826bdc3ff1af6 0x190c3a345618212 0x18e2745c7571d13))) (q (q (w 0x942a74e8d903a 0x3a463ac8e8f8a96 0x258c43a844b0361 0x18aa749ca690bc2) (w 0xd1c6d14e9583da 0x53274bc37106ea 0x7e40a64e99819e 0x176c21e8a7c9d37)) (q (w 0x3a7e37087f29d3b 0x3a862ee81db1561 0x3a8e3b886d90fd9 0x2a42752c05f02c5) (w 0x3947524a918a7a 0x3a9e2fe87f281cb 0x10045e94ea98dbe 0x2e163b28b849d57))))) (q (q (q (q (w 0xdd474b87451979 0x3abe10381649d5b 0x1f42758c7770ae1 0xed41b84eb3883e) (w 0x19642a94eb58486 0x1b7c30787f29d6f 0x1d7c2e687d29d73 0x3af63af89469d77)) (q (w 0x247275fc7a91bc5 0x14442b84ec1907a 0x1db42b74ec38ade 0x15c428886149d8b) (w 0x3b261dc83749d8f 0x582695c3391a55 0x3a02765c20500ca 0x1d544a34e818ff2))) (q (q (w 0x153c27685509d9b 0x36d66da854e9d9f 0x3b12768c4bd14c1 0x30ec2404ed38c12) (w 0x3b5e18884849dab 0x2b5a736c7571cd9 0x1dac6e94ed98f3a 0x3b6e34e8bfa9ba7)) (q (w 0x153276ec44b1a55 0x11c2b74edf8b7a 0x12fc2b64ee18ad6 0x14f477044bf826a) (w 0x21cc4594ee38eda 0x381421d81b11dcb 0x20643c74e058202 0x1aec32e4ee78eda)))) (q (q (q (w 0x3bae02285709dd3 0x18d2776c2030c71 0x1b042574eef8ba6 0x1d6c7644ef18d76) (w 0x3bce2ed8ed89d93 0x3bd619c875106b1 0x3bde02e83c10551 0x319a77cc7130f05)) (q (w 0x14f4633c75f01d2 0x3bf6379849e9df7 0x1fca77fc32f1ded 0x1d747154f018dbe) (w 0x3c0e39e87ce9c57 0x3c16399873d1dc1 0x3b960d88ee50709 0xd62783c1eb0901))) (q (q (w 0x77c2404f098672 0x3c3619787109e17 0x36c1a385450185 0x1a4c3c24f0f823e) (w 0x3c4e2a0854e9e23 0x3c5615182f50941 0x1c326fbc6bb1bed 0x17c45a14f1785e2)) (q (w 0x2c1640b8b049687 0x32e2196c32d0945 0x10f423f4cb98eba 0x39de3af8e769e33) (w 0x3c6e2f987af0b35 0x3c76286850f0fe5 0x1f2a78fcee10015 0x13ac2a58f218e7a)))))) (q (q (q (q (q (w 0x18f2275c75f09ce 0x10f41c24f238442 0x150c7704f258672 0x3ca635287949e4f) (w 0x2c2a795c3c50f2d 0x2b2796c75901d2 0x1e42797c52f00ee 0x3afa798c75b0772)) (q (w 0x1b8c3844ebf8ff6 0x3cd613f86ae9e67 0x1c3a79bc1f30901 0x3b45c34f398dbe) (w 0x3cee2ee8624970f 0x162479ec4c70ad5 0x3cfe76785d109a6 0x2c2a7a0cf1d0e19))) (q (q (w 0x3bc5854f438ebe 0x3d1e1d98c9e9e8b 0x38d27a4c5430add 0x204c5774e35824e) (w 0x3d363bd839e9e97 0x1ea435d87fb0f95 0x1fe43c94f4f8eba 0x1d5462f4f518eaa)) (q (w 0x3d4e22b839498bf 0x3d562df875f0a95 0x3d5e2df87fd1519 0x36b27acc26d0735) (w 0x940b34dad81de 0xf45a04f5b803a 0x18525a0c77b0076 0x1dbc5fc4f5d89a2)))) (q (q (q (w 0x1dbc35687c297f3 0x35be0778d6e9ebf 0xdda7b0c6a118bd 0xdda7b1c3430eca) (w 0x3d963b2824301b6 0xdd26dbc5fd1b6d 0xfec2404f678746 0x133c2928db89ed3)) (q (w 0x2a041c34db9900e 0x30742318d309ed7 0xc84698c2b917da 0x130c6a54f6d8656) (w 0x352e3bb856d0ade 0x3dbe3bd86a71e8d 0x228c5cc861d1759 0xdca30ec43d0f3a))) (q (q (w 0x2b9a7b8c243068a 0xc6c1544ae7862e 0x1de41cb4f7384d2 0x3dde3b8867e9eeb) (w 0x9827bcc0270495 0x986338867505d2 0xd0c1d380f506ed 0x79c4b446718eb2)) (q (w 0x7e45d14f7b83f6 0x3df638c83849747 0x3dfe20f88150fa1 0x375e15c84131bad) (w 0x2d0e2d985431685 0x38921f0c3e10309 0x2a041c24e25965a 0x3e065318a650212))))) (q (q (q (q (w 0x1f2c16b83d70571 0x15dc3124f838f9e 0x3a660ea8e989f0b 0xe5401f81230129) (w 0x385a01fc0410756 0x722020c7730a86 0x3742a8409587c2 0x2dd20e4c7370e52)) (q (w 0x2d621f0c79d080e 0x1e0a5bac43d0bb6 0x2ee270bc55f0e2e 0x38527c3c5a90802) (w 0x19e447d4e1588a6 0x1d9c07b8d068cf3 0x9ac05c813c91f7 0x4f60ec84808173))) (q (q (w 0x2ff2644c2731911 0x87c0554d078bf2 0x2b4c2af4f898a62 0x3e2e029815095a7) (w 0x3d125a0cb4102d1 0xdda7c6c7610b7e 0x81c24e4f8f8e8a 0x3e4e38b855e9f23)) (q (w 0x3e5636c87711899 0x2bd27cbc005095d 0x1f6a7ccc75b077e 0x20043c84f9b9756) (w 0x15ba7cfc6ad1f3b 0x8842504fa18e7a 0x3e961df8c1a9f47 0x3e9e3e187391b59)))) (q (q (q (w 0x3ea63ce85db0fb1 0x300a7d5c7490f05 0x5427d6c8090db2 0x11446484faf83d2) (w 0x394e7298cfb06be 0x13125abc45716ad 0x78479d4fb18a26 0x3ed62bb87829f67)) (q (w 0x3ede3b586a10f85 0x1e5270cc6d91c31 0x2cd27dcc76f0762 0x171c3e74b3587d6) (w 0x2ab60628aac9f77 0x3e427a3c76f1e8d 0x3c0c4a34f918782 0x18fa4a3c75f0b7e))) (q (q (w 0x110c2404f038a1a 0x16be26d85ae9f7b 0x2efa7dfc77919d1 0x3f066ce84f90e3a) (w 0x3862644c7791911 0x3145d04e198d42 0x391e1e28e469743 0x1baa7e1c4530729)) (q (w 0x3f1638487110a1e 0x1c427e3c6c30fa1 0x18f27e4c6c10a56 0x14f475e4fcb8a62) (w 0x3f3e20f85ce9f9b 0x6a42a687631ab9 0x1d8c2a74d5d8a9e 0x123c1ca4fd18b82)))))))) (q (q (q (q (q (q (q (w 0x3f27eac1691fa7 0x1d6458540fd8eaa 0x25e1d380969617 0x3e52762c53d1d89) (w 0x1da47a84f958ff6 0x3d163b38f449ea3 0x343a7e7c8151f9d 0xccc6be4d0f900e)) (q (w 0x23963b888e49afb 0x3c42734c76b1cd1 0x14f47694f118e96 0x13ae27484ea9da7) (w 0x37da741c7691d05 0x1dac7454df78eba 0x3a1e3bd8e869d17 0x353a582c7611609))) (q (q (w 0xebc7af4d4f8ece 0x3dce3518f729ebf 0x3d927b8c7651ee1 0xefc7d34f658776) (w 0x238e2db88e29f4f 0x243a328c7530ca1 0x1ea4589490f83b2 0x36063468d809627)) (q (w 0x34926f8c7671be1 0x78c6d84d258f52 0xf863a883e09b63 0x241a665c3a11995) (w 0x7cc5ed4907900e 0x37ce3b38df297b7 0x34a2700c7291c01 0x20247294d298ec2)))) (q (q (q (w 0x22f640488bc9ca7 0x348278ac3171e29 0x77c7024d21902e 0x23fe3a988fe9c0b) (w 0x3062171c76105c5 0x20246714c198e9e 0x38f63ff8e3c99c7 0x1a0e34187350d0d)) (q (w 0x3d92343c7691cd9 0x1a3c6974e6d868e 0x37c62a08df09a5f 0x1e02692c7f91a49) (w 0x136c60c4f658e9a 0x39063a88e409833 0x28f2671c76119c5 0x362a7ebc6910d26))) (q (q (w 0x1d4c3274fd98476 0x354a7edc6410462 0x1cf475b4d53819a 0x364e3e787d11b26) (w 0x173407a85551629 0x32dc4ea45558ebe 0x3ade63f898c962b 0xf3c05880351151)) (q (w 0xa241ad835705c2 0x222c41e8bc1070e 0x3f7612c8339116a 0x3f7414482bf06ad) (w 0x96419c888b107a 0xbac6a28288857f 0x34bc12c868f19ba 0xd4058882e99bb))))) (q (q (q (q (w 0xd6c3278387002a 0x220c593891514ca 0x190419c8753110a 0x351612c868f0462) (w 0x20f415f800f06b5 0x138425342bf8672 0x193c32680111fbb 0x351414582bf123a)) (q (w 0x1a3c3a98895119e 0xce466e864104b2 0x14ec3934cdd8462 0x2334253453b8f4e) (w 0x1e9e270872791be 0x33743d3853b1ad5 0x193c32684e10582 0x37843a982bf123a))) (q (q (w 0x19d4145802d0512 0xafe32082590d1e 0xa2a29dc23706b5 0x1e4212dc25b009a) (w 0x317a3d3c76f0762 0x13bc3e848cd8d5a 0x2be61d38af898bf 0x1ce465e8e571b59)) (q (w 0xefc07787930e6e 0x29945318f6a9a8b 0x395e35687a69ad7 0x1d4c1ad8ec10c9d) (w 0xf3c1e883828c9f 0xf465d88672879f 0x2ec60138657095d 0x1d9c65e8f6b9d9e)))) (q (q (q (w 0x1740054fdf81de 0x1ea43ba87469fc3 0x1b0c21187d09fc7 0x16cc2e184d48847) (w 0x3f9607f855e8b67 0xe1a7f3c69313c5 0x39127f4c10d0682 0x39746d64e4581d6)) (q (w 0x5aa72ec0ef0ece 0x9a479f4feb8442 0x125466f82a106be 0x5ac7478167040e) (w 0x1ce403180050ece 0xdc420b84190686 0x23ec3a280ef0482 0x2b9c2504f3f876e))) (q (q (w 0x17842ee8a309fdb 0x27042ed89cc9fdf 0x1b9c3fb4fef9fde 0x3fce13382a09fe3) (w 0xa8460d87371fbd 0xedc24a84970552 0xdd43a28dee9fbf 0x3bc3b38eb51feb)) (q (w 0x3f7c5114eb5876e 0x3bc14a829b02d6 0xa5679f8eb5076e 0x3bde79f8ef70015) (w 0x3f7e24a829902d5 0x3f7c1218df11ded 0x2a77bc0ef076e 0x59c0228fdf9be2)))))) (q (q (q (q (q (w 0x90c14a8ef70526 0x3cfc75a83b701de 0x2b9c7f982b8852b 0x3fce1a3800b00ba) (w 0x1054204829506ee 0xedc07787671d6a 0x10247f942959e7e 0x1d9c1b88377082a)) (q (w 0x3ad679f83b701de 0x1141218f3f1fbd 0x3bc75a829302ce 0x1d9c7fa4293876e) (w 0x90c79f83b701de 0x15dc3bf4ff39d6a 0x342c50e81291436 0x1a2c12182950832))) (q (q (w 0x3fcc77b829b02ce 0xedc0778eb50526 0x3cfc75a82431fbe 0x25a40f8899c8527) (w 0x76c0f28966852b 0x15dc50d41e5852a 0xfec3a8861c852b 0x3c0c31c429b8672)) (q (w 0x3ad63fc8b0e8c3b 0x384a77bc3431ecd 0x30ec23f4e1383ea 0x46261dc43d0672) (w 0x4661c283830066 0x2e160718b851be1 0x3c0e01c803d0ad9 0x3cfe22581130711)))) (q (q (q (w 0x1e8e3d185e30fb1 0x12ea7b3cc2714f9 0x1d042a944bb91b2 0x136c31248d98e5a) (w 0x203455a44db8c52 0x16243094ab58eda 0x3c2e2218f0a9fbf 0x39327f9c6ab1f71)) (q (w 0xc3c2914ff58eda 0xc3e45b8af111d2 0x1c4c61c81e717bd 0x148e22185e10fba) (w 0x23a6417888104c5 0x2c408782e90cd6 0x29942f08c2b179a 0x26341d789fa9fef))) (q (q (w 0x59403282269ff3 0xa5477d812b02ce 0x28944c689fb0c36 0x2c7c3c08ff71ff2) (w 0x1f7c0d584771446 0x17843ee8713073a 0x22fc009827f018a 0x79c22185230902)) (q (w 0x3fee2be8b1e9ff3 0x15e4590853d1459 0x16bc45c89029ffb 0x189431484db09fa) (w 0x3fec52589b11ffa 0x23144868ff9019e 0xe743ef81e70902 0x3142218b3f0bc2))))) (q (q (q (q (w 0xbc41948b98a46 0x64406581b10366 0x226448085af01a6 0x18a426d84fd099a) (w 0x243445f886d0c4a 0x2b041ab45af918a 0x30e43ee87131172 0x79c6ea84430bc2)) (q (w 0x162430a48b98886 0x15c4560c5111207 0x14f43af8bfd0a9e 0x275c4e8812b0ef6) (w 0x26143c08fb51fee 0x6ac3eb89e113be 0x153a5fec0c50c36 0x1dec29e856f1582))) (q (q (w 0x286c3bd853d0ae2 0x186c50d812b0ebe 0x2f0451289fb131a 0x288c3c08fb50506) (w 0x1f7c0d587d717fa 0x17843ee8713073a 0x22fc53280c50886 0x3ff42d742838026)) (q (w 0x3fec0678a4b1362 0x230459383570506 0x1f7c0f388b90902 0x1c4c59f839d1872) (w 0x31422185e10fba 0x2c2c50d42838a46 0x268c7f989ac9173 0x2b042e688b89583)))) (q (q (q (w 0x8ac4ea8a250eaa 0xbb443382b1046a 0x34ac0d881b502ee 0x3240678579028a) (w 0x3140f385e10886 0x964457867a828b 0x281c4a28bcd145e 0x39e452386a71e8e)) (q (w 0x110c3ef86cf1872 0xba445448af8bc2 0x30ac5e680b1021e 0x281a45cca650bc2) (w 0x8c44f088b91ebe 0x1f7c4578a41046a 0x299400985e10886 0x237447e48af9332))) (q (q (w 0x3b1a45cc5810d32 0x236c46f4a2f8b6e 0x1e5c1e389889583 0x275440686ad0f4e) (w 0x2cc0d847a78eaa 0x218c4274bfd8162 0x1e9a431c0d502ee 0x1f743d2882d0456)) (q (w 0x1f7c0f381b505da 0x16023d3c5e10886 0x14840414dd58efa 0xc4414884711be) (w 0x1e9c47b8dd50aca 0x142443181910c4e 0x30f40d881b505da 0x2ff4531801314b6))))))) (q (q (q (q (q (q (w 0x29940a288af03ce 0x1e943ef8b3f10da 0x110c2f0839d0fba 0x8ac34c82608acb) (w 0x24dc44886d5046a 0x8e434a828c84c3 0x1a6649488770d2b 0x192e11886970c95)) (q (w 0x1b4c17282e90d32 0x148402a8261055a 0x13f46c188df09ba 0x15649488cb1082) (w 0x64446f85090365 0x220402a86270b4e 0x156c0888829105e 0x2cfc3ef8c39128a))) (q (q (w 0x1f743d2871b0e26 0x79c5fe884f01aa 0x160400984430bc2 0x1e940a2877d11ee) (w 0x1f7c1ce8b3f0fba 0x1a5202ac4430bc2 0xab436982e50c96 0x8ac45c803484c3)) (q (w 0x98444886d5046a 0x23f446d887911ba 0x137426c858111f2 0x64431384fd1132) (w 0xac01781b310c6 0x234c41181110066 0x1c6c389856500aa 0x2ff459e80130efa)))) (q (q (q (w 0x21b4532814503ce 0x1f743d287df167e 0x243422185e1073a 0x230c4628915110e) (w 0x79c24088bf1182 0x2e4414185230886 0x79c61c87dd0e26 0x1202015c4430bc2)) (q (w 0x2cfc291802b0b5e 0x110c3ef81e7073a 0x1a947dc402b8bc2 0xd6538839a805f) (w 0x156514823113ad 0x5164b188c70901 0xae0f384430056 0x3f6c32684e10d71))) (q (q (w 0x6ce11887530c82 0x8e611c882f10f5 0x2922130c7691d69 0x2efa141c7690ed6) (w 0x1c8c33944e18aee 0x2f0227ecb3d070e 0x4c42b745099f36 0x317a291c5450ef6)) (q (w 0x8c41ad456589da 0x192e5798e428b5f 0x1a56154801b0545 0x6a234bc73f16a9) (w 0x1a0a16cc2d905ae 0x4ac6b84699982e 0x226448085ac8d73 0x352c263856c8b5b))))) (q (q (q (q (w 0xd6400982388f4f 0xadc214423986ae 0xe8c60a48418566 0x9bc2618684908f) (w 0x175446f48638eee 0x9945e5486d8bb2 0x335243bc395161a 0x294243cc0eb074a)) (q (w 0x21ee21d838515c2 0x3932440c7791eb1 0xe8c47d48878ede 0xce408483849133) (w 0x22e601e84c4915f 0x3ab2469c69b0d01 0x23763b380ef1cb2 0x23f634080490cfd))) (q (q (w 0x5aa480c12b0735 0x2f02494c169016a 0x96461a493784b2 0x2cfe0ee814e94b7) (w 0x3b8c5aac53d1e79 0x1da43f74bfd8eda 0xb1c66e4805900a 0xce449b8357088a)) (q (w 0x220c59e8a65164e 0x8c444289150c9a 0xe6261ec68f0c82 0x3faa62fc3971cea) (w 0x217c74c4d7181da 0xa2661e82889b07 0x18fa6eac0ed02d5 0x1dc43f74e758446)))) (q (q (q (w 0x3ad608485629d5b 0x196a25dc8330975 0x390a763c65d1ef2 0xeac7174e438ee2) (w 0x47c06e81669c5f 0x3d7e3a48fb49eb3 0x3de62ed8e9d0ac5 0x1e0c45f87131bb9)) (q (w 0xe9472e4f9b890a 0x14f47aa4e5d8686 0x1d7c29e8e8e9f73 0xb1c3264ff78b7e) (w 0x17046d042c38586 0x2b36566847e858f 0x96411887530511 0xcf412a42898d1e))) (q (q (w 0x7e424242558676 0x3fe63a587809b43 0xdca41cc2591071 0x2eb27fec7290e72) (w 0x3ffe3c087190e26 0x131a775c0491dd5 0xd4c24350018092 0x400e3ce87ba86a7)) (q (w 0x1f7a802c76d0f29 0x10f474e8a8112a2 0x401e2ed85790212 0x3de4540866f1759) (w 0x401c2bc85db1d3a 0x321a337c109087a 0x12bc2a54f798b3e 0x40262ed8622a00f)))))) (q (q (q (q (q (w 0x121a805c0e902c9 0x2a044a84acb9596 0x3b64806ca7d12a3 0x5a2807c43d0212) (w 0x2b0c1ab501180b2 0x8c43a98356a027 0x10e02184c6a02b 0x404e11887532025)) (q (w 0xd5a75ac5db1d69 0x1b443ec50178676 0x17043f145df8bbe 0x8b4185828e8fc7) (w 0xd2c0968bb4a033 0x95c4144bb58a82 0x41c419501b9122 0x1d243c0501d81fe))) (q (q (w 0x40860fc8f68a03f 0x128261fc5a9187d 0x223443f50238752 0x10dc44a502584c6) (w 0x115481150278882 0x40a60798b72a047 0x19ca815c5310e19 0x2a044a246738e36)) (q (w 0x59a38dc5dd0226 0xa041ab502d81da 0x22d441e847f1782 0x214c08c4281918e) (w 0x214e109900a8233 0x3eea76bc1fb1dad 0x35327ddc813084a 0x402e2f4855d0a06)))) (q (q (q (w 0x34a2817c6b50f75 0x2922694c419102e 0x40c61cd87790eea 0x40ce11883f906a9) (w 0x370e6e1841b19e9 0x3d4a817c3ff205d 0x115c1cc4f538756 0x9dc34250358756)) (q (w 0x113422982b8a06f 0x36a281dc3992073 0xfdc1aa4da9801e 0x8ac332503d8456) (w 0x3dda332c2310672 0x40fe34d86d90c86 0x27e281ac7752069 0x592820c9a3083e))) (q (q (w 0xfd480b50438756 0x63e0c7847c87eb 0xf4e1c183d31281 0xd524a0c3b706e1) (w 0x3ab280bc22b0806 0x1b6446950458db2 0x2a469c7710c86 0x1cec32d5047824e)) (q (w 0x412e34d865aa093 0x127269bc10d1a6d 0x31f61db822118fa 0x6560ca81930901) (w 0xf4a825c6432095 0x10e444a43d3867e 0x3f2e1118fcaa09b 0x1274251832308a1))))) (q (q (q (q (w 0x414635f865ca09f 0x2b9a829c6a9047e 0x22f457f5055881a 0x10342288fec917b) (w 0x2bfe3ff904f083a 0x22f620c87ff1179 0x2b9a56fc20715bd 0x413e251849d089a)) (q (w 0x10346728ae71a3d 0x378c67f4ae7a09e 0x347e2358e9e99ff 0x19043264de39766) (w 0x24404a81cea0af 0x1ca457240918242 0xe5c0db80b8812b 0x21dc15c834907d2))) (q (q (w 0xfec3e040b98eea 0xfa638f8356836f 0xd5c11c82bd08fd 0xfb41fb889490ef) (w 0x4166200899e95cb 0x3fc21f4c3e90f79 0x259a235c77108d6 0x25a27f8c1fd040a)) (q (w 0x3fc67f8899d0422 0x370282dc06502d5 0x2c426e0c7fb1bc6 0xc9415c4b11824e) (w 0x40c74c4de38636 0x1d40bd82b8a0bb 0x417e20981a9034a 0x211e3b28243108d)))) (q (q (q (w 0x117e232845f0571 0x2e2811d0552045 0x115c24d83170646 0x415628987ec8173) (w 0x349c62685170c25 0x181c30784d4a0c3 0x419616887d0a0c7 0xd5a2c3c79f0b0d)) (q (w 0x2202833c3f7046a 0xc9438450698696 0x2202835c6a30db2 0x1d0c4a5506d8686) (w 0xb9c131494b9102 0x41c6358864ca0df 0x413a839c26d1ee9 0x408e40b820f2046))) (q (q (w 0x3e442518323089d 0xaa4354824e8647 0xbc41504f918542 0x17fc26a50759766) (w 0x41e61628356a0ef 0x18ee40985250c75 0xae283dc81f17ad 0x11fa602c45f180a)) (q (w 0x1a8c4a54d639ac6 0x1aec3ae90489297 0xa8a824ce2b0d52 0x320283ec695049e) (w 0x324e8278c93062e 0x413e091820902c9 0xd0c614903b1789 0x385670a835ea0ff)))))))))) (q (q (q (q (q (q (w 0x385283ac36d20e9 0x22e41544e158686 0x420e11f8c32a103 0x1582842c6dd0d01) (w 0x4240a6456191e2 0x421e298863e91e3 0x1f2418d86e30e19 0x181c26a50899766)) (q (w 0x42364098e2aa117 0x423e35d86a90cb9 0x3dc46608c330571 0xa9c15582ef1766) (w 0x3dc640c87969983 0x18c7f050918d5a 0x39c60e83709fc3 0x33061218cc081cf))) (q (q (w 0x25c26cbcd970709 0x22b41c2509383ea 0x425e4068796a12b 0x1352794c76b1e51) (w 0x3a0a2dac5b50b8a 0xba43ed4e8388ba 0x1da4401878ea133 0x324e10d8c92a137)) (q (w 0x39b43548fe11981 0x39b6321908e9983 0x300a7cfc7691f3d 0x4276640841b0dc2) (w 0x29c42898de32101 0x9b4440894b0692 0x252e2208d629103 0x2a6b1c6cf0d05)))) (q (q (q (w 0x20f443b508182f2 0x30940a6509f918e 0x428e642800aa143 0x135264fc6ab193d) (w 0x2a5c77950a58a4a 0x14ac31f4a9797a6 0x324e1d48c92a14f 0x532854c3c72121)) (q (w 0x180477650ab83be 0x5f60be81a29ddb 0x128a856c7570f21 0x2eba857c2131902) (w 0x358a5d7c4b70966 0x10cc8264d638962 0x10342278feca09b 0xc8e1038323083a))) (q (q (w 0xd247f6d0850571 0x1de422f839f0e86 0x42ce29584d4a163 0x1ea405c50b58a4a) (w 0x42aa05cc3a915ce 0x104c3e750ab8206 0x42e60ff80a2a16f 0x199285dcb3d057d)) (q (w 0x2fd42af4665845e 0xb3e17882ce97eb 0x42f635086a71479 0x2474489888b2175) (w 0xce432082310c9a 0xf4e53283d29227 0x1ea43f785171a4d 0x3ec67d88ca4a177))))) (q (q (q (q (w 0x3e2a603c1f7180d 0x103419341f783ee 0x11541058cb10942 0xee420c8e009963) (w 0x300462f48119022 0x405c4a14c01872e 0x380641e83549287 0x23fe1aa8b3511fd)) (q (w 0x126a7c5c66506b5 0x3e5285fc7cd1b22 0x1b3c3844d859b0a 0x430e396867ea183) (w 0x2202774c75d1dd1 0x431613682a902ae 0x390a7f3cfe71485 0xfbc58046e78dce))) (q (q (w 0x1aec65c840d19ca 0x2c063d4868b1fae 0x390e3b282431cd9 0x1b9a736c79b1759) (w 0x1b9e672841d08a2 0x40e2811c3a92045 0xe40334fd99fb2 0x27ec05c8a26a18f)) (q (w 0xea4132907c8173 0x30941aa507d9402 0x432e36e8ce4a193 0x3dd2866cdf707dd) (w 0x433e6f183d907ae 0xae2835c6c320d5 0x1cec3d68e690dba 0x2c5c3e850d18d86)))) (q (q (q (w 0x1f3c39d87ad1b9a 0x435623182b8a1a7 0x2faa86bc6a11445 0x1de401a4beb8642) (w 0x43661778708806b 0x30e41ad50dba10a 0x437e36084d4a1bb 0x104c21386e11c49)) (q (w 0x415e3479056a1c3 0x4362871c6e30e0d 0x2b6c61c50d985f2 0x10f4451848121cb) (w 0x43a63768e24a1cf 0x32e476382d10cb9 0x1aec3ae87330e6a 0x26aa875c6a7101a))) (q (q (w 0xb2c32e50ed83d6 0x16ec3e942cb9d8e 0x9446b150ef8f56 0x43a636190e89ac7) (w 0x1f743ec8437190d 0x43c654a8ad6990f 0x1cec3d68dcd0571 0x43d60918162a1e7)) (q (w 0x1e4a735c69b1cd5 0x380287bc76f0766 0x34641ab4e0187d6 0x18d268cc3eb0d62) (w 0x48c0b450f98bfe 0x19941ab50fb8766 0x43f65e4855e8ccb 0x10a287fc04d029d)))))) (q (q (q (q (w 0x4194619510187ae 0x3e0442b4c338d92 0x440e1158356a0cb 0xd62872d0e517bd) (w 0x441619c843d159a 0x349269ec0211a79 0xd0c44c4d258eaa 0x2b3e3b68ace9133)) (q (w 0x2c4243cc34310f1 0xe8c8364b11875e 0x3b6e3ab8edaa0db 0x3f6a6dbc7fd1b6d) (w 0x204c7e44fdb8d1e 0x3eee3b08fba9f93 0x22f23f1c2030fc5 0x1d7484748bd876a))) (q (q (w 0x3c263a68f08a11f 0x3eca6e6c7791b99 0x1d4c29d4fb38af2 0x35163ac8d448a77) (w 0x419a75ac5791d69 0xed470a50678ea6 0x41ee10d907a9c2b 0x386a5abc80916ad)) (q (w 0x1d440db4e1b8ea2 0xc8e1e08322836f 0x3302573c3a915cd 0x1a848684cc18776) (w 0x43863fd90e0a1a3 0x31f237dc6fb21d1 0x240484c7d9016 0x6ce34781b28123)))) (q (q (w 0x41d26e1c45d1b85 0x1a3c489507586d2 0x220635188809227 0xafa83ec2b320f9) (w 0xdf47b342bf8462 0x4276404909c9ecf 0xdd2040c1d70101 0x3d43b085cd1ba2)) (w 0x3a442574dd1884a 0x152c27787970ca6 0x1ccc2df87cb0e6e 0x43a640787551836)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289377796),(11,515044718053547161499015979150),(20,8412530502476195242009),(21,4685909879624235917343),(23,1121530463137489065),(26,71939646596753318401589398),(31,62266801009150399167463567),(32,140202431144134),(33,126457663250575),(42,8412679160296561352741),(62,5801001898111737049873366395265028),(64,5801001902343641559859117187842065),(68,4422080338314117699579800034803847),(72,549711271537550549223010934919),(74,1112492474403037332),(75,1121500773102297223),(92,5192923320879358670314356899561526),(95,100067639189659),(96,1121523314164293729),(107,1918587496001439842308),(114,5903665252851260727429),(115,6789217066326187810969),(126,1148557009912430780),(130,51509674068472335329081600336944316420),(140,51509329277412593564895366843241381892),(151,118208171532420),(158,11806208975238779363357),(162,1724914395572043808),(163,2109588490735310590562870363340808),(170,192970331111500),(190,66499000473372251483439244),(199,792301272474824569175759085589),(202,11806335077677747380245),(217,901327947572958998693593579561),(219,14020088505352482988085),(221,67405731727066671241920652),(223,37782510941183411803652118),(228,135802840621203),(232,9076897086833086128283),(242,711654512695975969),(251,84628386437713650757304337),(281,9445602261634590695569),(284,51177630844839428400516100105909190662),(298,31131795439656287464644612),(301,89464348038143194538647559),(302,11437445232199360462895),(304,1148557009912447198),(320,8782570580117619737042018246213673),(321,136905774579814),(322,9445872513900344737965),(324,38387195256937462955900969),(329,1008912431551160473),(330,117655865139289),(331,833265998501306502),(333,38388006895667805359087654),(344,220455974060076),(351,7261835529744121302002566739337220),(353,107598678058756990325727277),(355,123709488013469),(356,126034501461787381667758092),(357,604186074354943536044875063464),(359,77380587606836832391102641),(364,8744747577974843482260),(369,9445872513896452366510),(377,77380661420849018577494191),(391,222853690697250030531020988462),(394,2361444477154332344336),(401,9445872482559229943961),(403,106115355779217),(406,77378373745326615426236561),(425,96716463884617087231197205),(426,1387141674136010772),(430,10268876852),(431,106115557138606),(440,846777897163456660),(445,9076653869361651949718),(448,5111771392894879038909064716451988),(454,11474397264393022095380),(458,855785096552431766),(462,1720444885033271358),(487,1396149423549374502),(488,886458763938104537795170590758),(489,124825870961233410323308582),(490,130870721258093759498174490),(495,255035295425001063863829135382),(496,14020097521897922011165),(498,1153058409375260853),(499,7674552683927042113669),(500,940927521757207821935511511076),(503,12953534641),(506,11363757363134139375652),(521,139100905914525),(529,1153060607593193645),(551,106115691282591),(552,140200686117036),(559,105015642783903),(565,9408965504507206557855),(567,1144019871287656606),(569,1148554810553540792),(577,14130498728526183006240),(604,609133602644441514852582883474),(605,3763487110841554223108),(607,999917328669073543),(614,224306412503116),(621,12986944728738331992096),(624,103367843595034403728408646),(625,703177750449056501326776868884),(629,140754468610253),(638,1022632168259496368033604354070),(640,7261974179330826700152283356323872),(644,38387896273748508990152742),(657,122060220588179),(669,11363649242107861958661),(678,14765555860),(682,140754468380829),(688,17282053276055929747872016554103455769),(690,1153060606586691772),(691,3121473),(694,122060220711062),(697,93091568025196665124397081),(707,126035128804232467466305562),(714,9371954918370892693659),(715,9408947493956987871391),(726,3542193746400837730332),(727,93091568209844249846685716),(729,139103322218702),(730,123709890871453),(743,1153060606586618013),(747,106390158035981287140098077),(751,14093884496543895789647),(776,11806208974137992675345),(779,7084252354570109820981),(782,1153045214430617760),(792,76473782561664169179316385),(797,9335065933273747808416),(805,9408979023550479843517),(807,257522057164172478927826354196),(808,107598382910851808959569961),(815,1062977070777794724),(818,3457034754752140524294922453904578424734892038),(823,314473646016451012195346997273),(824,1121496924677243037),(825,13208422760010325221414),(827,131407277514886),(828,576945045818252768327840891033),(829,136904768676024),(833,1071984270166769830),(835,140204444524728),(842,8560118009301034123397),(843,1153060608667254963),(844,71939646596761015184359593),(860,122060220588185),(883,1148557008704118973),(893,1148557009107099831),(909,846844682201284956692020650015),(915,405366852517666820),(966,11437553318590417354790),(971,140754200363192),(972,77379369779402714337017896),(977,1720444884026613847),(979,8191322755906690662532),(993,136905708339384),(1000,1153060608667254972),(1002,12618009843414641926169),(1009,1013428127618293917),(1017,1153061708313116862),(1018,8486322015906839584791),(1026,9408965514403885097150),(1032,76473745681688467896443048),(1041,213856219611140),(1042,11437553313091718209561),(1043,216055242866692),(1044,218254266122244),(1045,1860020734655873062),(1046,213858904293420),(1047,222652312633348),(1048,3318039),(1049,224851335888900),(1050,7748447747163028619411),(1051,1121531562716209305),(1052,2576121064631553076641315351355433),(1053,3449175),(1054,3547445),(1055,240188780625143531241661005846),(1056,864795044384989340),(1058,14462598659849064669190),(1059,1031427681043259561),(1060,3318031),(1061,10367317894894614470681),(1062,3547409),(1064,127008492937366),(1065,869295893689606294),(1066,3514653),(1069,3449113),(1071,3514649),(1072,3547417),(1073,8560329705974398263431),(1074,3219739),(1076,3416349),(1077,1153060609606779068),(1078,1783478785128718412),(1081,3514655),(1082,3547423),(1083,3568538478916780639625292796439160483553099782),(1084,1031424932129742981),(1085,19647258425752038611853334),(1086,3186983),(1088,8523359633541422194838),(1091,139104932528311),(1092,3481897),(1093,3547433),(1094,216057927548972),(1095,124826092160020613624643610),(1096,217707194990636),(1097,126035017979635242799349786),(1098,222105241501740),(1099,224854020571180),(1100,100617462030469),(1104,86867257270295),(1105,38385793119740276106379296),(1108,2140029502323630850052),(1109,1153058409375146137),(1111,11437373172956055117849),(1114,3547447),(1115,216060075294796),(1116,117661570228361),(1117,222657145061452),(1118,1148557006153883817),(1123,3547457),(1124,9261364504478491115668),(1126,1139547611432681641),(1127,3318085),(1129,140203236565158),(1130,2576175539736011349473519827648544),(1131,1098998169940377748),(1132,124809335308436),(1133,3252569),(1134,846777897163423897),(1135,217709342736460),(1136,8523251547150365327510),(1137,17181941979),(1138,1148554809681100897),(1139,633902378211985201893505482950),(1140,30829305680793252013326340),(1141,73753035317191154129739940),(1143,3137879),(1144,84628054391824421409202196),(1145,3514711),(1149,828761849185247365),(1150,9076870068535266394247),(1151,484613270966177413922415724968892382347284),(1152,74356870835014338048475289),(1153,9371954918371362455710),(1154,1157564758922084448),(1155,140204712927380),(1158,3514721),(1159,26296534901074886576562205),(1161,287234733911821991750972809220),(1162,3416421),(1163,3449189),(1164,3481957),(1165,2924825),(1167,31133566412661804285370376),(1169,3449191),(1170,3481959),(1172,828750302635253896),(1173,126034354072493372836585513),(1177,1134992872366907445),(1179,11437445230550093045801),(1180,125352446599209),(1183,828750302635278469),(1184,7121289988698641997972),(1185,6247269378149671555078905619709958),(1186,11437373174605322534943),(1187,1153060607928795284),(1188,8560329705973257527462),(1189,115464222261428487545389103),(1191,15790975927630359339028),(1192,948365436718562591824687849494),(1196,3137845),(1197,4686035992508094652447),(1214,995374690807808016),(1219,314474553190408538990710325280),(1267,616568497283720817802066059390),(1274,828746454008922145),(1303,42208120924935010239861917906332008598),(1320,11806208974138932191261),(1321,103366958043227526810714191),(1322,689131017068421254),(1323,11437274089915827929119),(1324,9445804950009323200717),(1325,93695551328666361425813529),(1326,232759326963731751916120752136),(1327,73751596286481079238598804),(1328,1148536116574019782),(1329,3383639),(1330,3383607),(1331,1265545583842869270),(1332,14093884498192760234015),(1333,3416445),(1334,2535588435190149223542019976560672),(1335,309521885785522518650746675232),(1336,1071984270166614182),(1337,1153061708313116883),(1338,77380587633871627382128813),(1339,544759509646406076895413289100),(1340,10367493556174091599894),(1341,13023973324872827199510),(1342,12655038443398636167190),(1343,123710025072799),(1344,12617996333166656643094),(1345,7674624745369370738828),(1346,1153060608667254932),(1347,1396149973036736534),(1348,11437373172956055117855),(1349,1148557009912430812),(1350,1153061709319864540),(1351,1148541614467727510),(1352,140202162249881),(1353,6789122481387425824901),(1354,3383679),(1355,2576175539736011340463570250334263),(1356,314474553190408551085338230815),(1357,87421443301508),(1358,134702322122872),(1359,9445872512251077689564),(1360,7121271962204766388360),(1361,9408979022452780179644),(1362,120960373399705),(1363,9150310206077084893214),(1364,7674633752568625479820),(1365,1153058410180575358),(1366,14764515349),(1367,1148557009576755388),(1368,240188780772721991280060792854),(1369,314473646274705433077383626784),(1370,139104932921559),(1371,140754200477928),(1372,9408852909568585900192),(1373,106389936675054051826204704),(1374,9445881510652762488991),(1375,9408979025203304497384),(1376,189671796228172),(1377,2548021),(1378,1148518522441425049),(1379,833250047998476328),(1380,9445872513900344090685),(1381,240188780772721979183956623392),(1382,1391648023146627120),(1383,1139547610023649464),(1384,9076811512392851906713),(1385,945889557857576023181557948438),(1386,9445881522748867313852),(1387,14093884496543291547703),(1388,11437526309637506654246),(1389,3137857),(1390,9408979022453115945148),(1391,869283249036443676),(1392,2629943),(1393,84122639171612),(1394,1819489987679658030),(1395,9445872482560169549984),(1396,9187541525778134745284),(1397,134154848600212),(1398,1116976830227611700),(1399,1153060608197492924),(1400,3320765255823988736044),(1401,1148557009240989885),(1402,1153058410180829368),(1403,1153055657374449750),(1404,1153058410180567221),(1405,1098981675520925843),(1406,9187586568371679191221),(1407,9408978994412817555616),(1408,633902378470203568680560566313),(1409,8121000024),(1410,9335178524913699397813),(1411,9445872513898734166197),(1412,77380661164109754017243289),(1413,136903963369620),(1414,9408668240540568223894),(1415,9445881522749001547998),(1416,855784545856987271),(1417,77078282130749907755303060),(1418,126455112474729),(1419,139104127238318),(1420,1148557009106755767),(1421,140754200223928),(1422,2576175533993503016825790451154975),(1423,8120893493),(1424,139102315061396),(1425,14832746653),(1426,105015844151461),(1427,3416373),(1428,1153060607593390268),(1429,7010591510958125162646),(1430,140200551833772),(1431,38388006850631808615448607),(1432,1391648023012311072),(1433,6641553030194527731764),(1434,1153060607592603709),(1435,8301741982433502462088),(1436,85766269542453),(1437,1013428126947205270),(1438,3383655),(1439,84628054139606348930883592),(1440,64986552030352146263359623),(1441,1139534415481462938),(1442,9445872500154973159629),(1443,9445872507302470000816),(1444,1148554810553278648),(1445,9371806280889343991966),(1446,1144045712428294318),(1447,9445804950007913750725),(1448,2941239),(1449,14093884496542821785631),(1450,9076834034239615385734),(1451,9408708773487305892000),(1452,945889557857503962288917823510),(1453,106692389477372496217358358),(1454,107598678076773038303895588),(1455,703187724824897537175839735820),(1456,7932928714643804045462),(1457,100615582834820),(1458,103367622126017478889357334),(1459,77380587377133459179020441),(1460,127007486173270),(1461,3121461),(1462,37781330218940160975093792),(1463,1860016886029533206),(1464,37783433305389451108917273),(1465,125908846542981),(1466,7748727257968783139535257269100566),(1467,3121509),(1468,11400650854583918886972),(1469,309521886338902304169849552916),(1470,10000318516),(1471,314466088827936701284025155613),(1472,17249017980),(1473,10268876934),(1474,101167217844371),(1475,1099004217253896325),(1476,1121498015665127448),(1477,1121531562716307609),(1478,1153052362061488304),(1479,113260906135695),(1480,287221736446443471758726299680),(1481,314474553411877577907929333820),(1482,63475173286816934754680979),(1483,74357940935341590908985522),(1484,2576175539735826751410799137669158),(1485,309521886338902304169849667620),(1486,37783433305389451108974621),(1487,83023128215684),(1488,134154512015381),(1489,711652310518341665),(1490,4095636601008770613294),(1491,9371909852130196578344),(1492,3449143),(1493,3137847),(1494,38387896201690914952200230),(1495,31133160660864922755940356),(1496,128106796458149),(1497,139100905971886),(1498,100615985537171),(1499,14130777986341454708796),(1500,2535603292888472296343975930331168),(1501,11363716799950899028004),(1502,107598936367221066481573924),(1503,103367843486943064869191750),(1504,1396149973036736550),(1505,314473645795076575262272897056),(1506,5152341179578412069757485218709652),(1507,139644487065687),(1508,2810167),(1509,100617327853740),(1510,11437553318590417379366),(1511,77378373754333815486283921),(1512,76473634987712128990462130),(1513,14020097521899197399100),(1514,77380587629359778128920757),(1515,9445602261634724921501),(1516,240188780772721979184090939424),(1517,37783433390982034291671069),(1518,309521885637935051961304080413),(1519,287221736446443471758726266900),(1520,77380034150470326601253037),(1521,1153052362061512877),(1522,314466089824209518745889587232),(1523,11474298200596664598550),(1524,77380550686333686760734924),(1525,7674633752569565028488),(1526,140204578291884),(1527,309521886338974364513270726688),(1528,287228385538451353318900097044),(1529,14020088509750529458227),(1530,232759326963785807757710770198),(1531,232759326963731764562383650841),(1532,136904768413849),(1533,1153058410180968679),(1534,1121522765952377038),(1535,15348087403687419478024),(1536,42540285907390561996526975170991505576),(1537,77380550686333686760472748),(1538,549700692219197856098387468438),(1539,84628386437713650757320721),(1540,74357940935341591244529842),(1541,201764276387884),(1542,9224480056518695641235),(1543,1616826354777866278),(1544,74355948497810652302508182),(1545,9445881513402145570985),(1546,9002857885867559002276),(1547,1040433780048076967),(1548,114861087508177387602452557),(1549,140754200477880),(1550,103915996954781),(1551,141303955308668),(1552,75566055071195379098968221),(1553,9408830389920510238877),(1554,2531609),(1555,1144014365272825887),(1556,9002839869819446468756),(1557,15237582613718174720022),(1558,9445602261634589638672),(1559,1108009218089869510),(1560,140754200363223),(1561,77380587552798587014054061),(1562,11437260579115939127321),(1563,864776896871931929),(1564,1720444882952634419),(1565,38385793119740276307787798),(1566,735374771010397199157640470569),(1567,106390084249006641569308697),(1568,217903744076384856869003640854),(1569,4990042272347147856988088550359193),(1570,84628054247701536751951879),(1571,2629913),(1572,217896187293743957622208512008),(1573,11437274089914821238809),(1574,9445881522749001547966),(1575,6715326459403781218327),(1576,945824577910268267328631742508),(1577,134154512211989),(1578,126035128903311657187844116),(1579,139103053660364),(1580,15827450544176243048456),(1581,314474552304843223513463832608),(1582,15200554017583746711584),(1583,609136019573626447386241253544),(1584,84628054238689389224984581),(1585,1044961022799282309),(1586,1715907196182986784),(1587,139102315061401),(1588,1157562005646721078),(1589,66499000599473590939918484),(1590,1144019871287582878),(1591,963857191877664901),(1592,1121531562716111001),(1593,9187491976833968570549),(1594,13171538285660035973180),(1595,9076811512392852299974),(1596,118210789040275),(1597,118209782145156),(1598,77077322904563873509220500),(1599,79167588868105),(1600,106115557081245),(1601,73752887558569537844977832),(1602,9076694401758298259591),(1603,7748194942240954539450896461865004),(1604,8781695141208258961583),(1605,11437373174605322559519),(1606,73751264213560904599675013),(1607,21103725755664602793293956060455157782),(1608,9445602264933327036576),(1609,9445746381770603176093),(1610,9445602263833815285919),(1611,1153045214564835488),(1612,9445746393866908729503),(1613,1153045214095073440),(1614,13154549853),(1615,1121531562514907305),(1616,136904701681848),(1617,140754200355000),(1618,609136625549358428175966994566),(1619,9002857885867424759941),(1620,9445602263833815474336),(1621,8523251547150365376687),(1622,68727597760600),(1623,9076843046386135253078),(1624,77380587377133459648798865),(1625,75564874335441879278280861),(1626,846777897163235461),(1627,126451958226985),(1628,1153060609606852796),(1629,9076843046387410083975),(1630,115461875736729),(1631,9445881518900173889726),(1632,1139536611954204825),(1633,1022418282630906004),(1634,118210654806169),(1635,106115557138609),(1636,8523224525002509566087),(1637,1153027619761332384),(1638,67102393539577835217404049),(1639,77380661434328480975610037),(1640,314474553190408551085539557407),(1641,9298023808193663434908),(1642,8449437547608159715461),(1643,9076874545743393079471),(1644,1148553160883183793),(1645,9076626847213997645974),(1646,886396201694690895436865437737),(1647,963870386419851397),(1648,77379554359465331444252831),(1649,9408979023550479794357),(1650,139101174472878),(1651,1135011022027219100),(1652,9076870068535266418886),(1653,1098993767732551813),(1654,1112490273768939653),(1655,7121271975399778410646),(1656,1720444885033402430),(1657,14093884498192089227295),(1658,9445881518899099844780),(1659,9298194926832661831741),(1660,138548934615101),(1661,9445602261634590810272),(1662,77380587570812985120686244),(1663,77380661420849020724936863),(1664,7896021713497137275014),(1665,14093884498192089202719),(1666,11437373174605322436639),(1667,1148553160010948758),(1668,810733703222796349),(1669,138553766912117),(1670,1153045214564942031),(1671,140202833838287),(1672,14161068164),(1673,100066161860671),(1674,125356406153333),(1675,287228385649131817761157406740),(1676,4807399052462981910728430068318244),(1677,1153060608666992797),(1678,77380661164109754017374368),(1679,1153061707238989983),(1680,9335065917328413089937),(1681,1098999269451530309),(1682,1148557009912176828),(1683,9445881522749001416894),(1684,626466576952146184164456439976),(1685,11437260579116945760281),(1686,84628054144112147782762501),(1687,13208364209366676987945),(1688,9408654724793481027741),(1689,7932901679850289528979),(1690,968373436358566035),(1691,1396163717401862163),(1692,1396149973036507155),(1693,9445872510600199241915),(1694,108313439338637),(1695,84628054247696588882518024),(1696,1098999269451800733),(1697,139102315258013),(1698,9445854490151758397593),(1699,108202698242201285109932073),(1700,108202698242202934377373737),(1701,1040453574142902404),(1702,1720444885033402462),(1703,120960373399685),(1704,122609976574111),(1705,1823973793681547270),(1706,11437229051169969717255),(1707,9408708775685859311775),(1708,134155184259093),(1709,9445602263833278414911),(1710,8117513251718782230676),(1711,968387732626989206),(1712,14020088509750529499195),(1713,1044962114592628775),(1714,9408979022453853921468),(1715,1148557009106772159),(1716,405368501919383568),(1717,124825059259460919339827222),(1718,342311506240749574),(1719,1139516820879220889),(1720,8301904129062719258757),(1721,1148557009711120606),(1722,122060220588191),(1723,1148539963723669685),(1724,1396146124343336982),(1725,940931148534666665823371108384),(1726,1148524020469325969),(1727,66527433596953),(1728,66527366520920),(1729,129660541019333776495550486),(1730,77380661434358720699572412),(1731,9445881511203122577584),(1732,107598678076773038438522948),(1733,1139516820879220900),(1734,1157525168114368566),(1735,2515249074903823188992562502352900),(1736,1139541010806202527),(1737,633901773675247879287477805204),(1738,7748194933777994114737284432904236),(1739,59156933646640622310766324876195586070),(1740,1153061707843354814),(1741,9445872513900345000045),(1742,945892580172179104599290535968),(1743,122609975935006),(1744,11806353092076257017881),(1745,108312969494662),(1746,11806479192865621934111),(1747,9335119979764321132676),(1748,10920940888539839766533),(1749,14942047361034562379782),(1750,828761849185206425),(1751,10367538570177045381128),(1752,1441187618040832017),(1753,11437229051169768464409),(1754,76171329655755785660235924),(1755,1148557009711014095),(1756,9408974512256620175567),(1757,140754603188429),(1758,102266461061265),(1759,7637744768021773295756),(1760,9408979010358152175775),(1761,77380661402821426129658013),(1762,4021840617514677665836),(1763,1837529677708247086),(1764,7674633752569565028492),(1765,1819489987478298665),(1766,1044962122311065775),(1767,140204712566957),(1768,139100570427549),(1769,140754200461543),(1770,828750302635163781),(1771,76473561164703735578198173),(1772,19647184611749197334495236),(1773,1148553159809441964),(1774,1860056473280430142),(1775,9445602264933595340945),(1776,13208332683068297371689),(1777,12483698857),(1778,314463368375831114154378469384),(1779,77380587633871627516084401),(1780,11474446839726003904543),(1781,38388006895662306659917849),(1782,140204444549335),(1783,1099003667498041476),(1784,15302303891),(1785,828761849185288349),(1786,314474553190408538990576066592),(1787,1153060608197230779),(1788,140204444647656),(1789,73752629344685452112052388),(1790,15680200859556904206344),(1791,7895918079571503816727),(1792,1950162546057314324),(1793,136345952133145),(1794,28412155085398837223964697),(1795,130307430326404),(1796,13208337187768711651407),(1797,707145415577936006),(1798,92918531629193),(1799,8412530541509596594201),(1800,7674638256168252850309),(1801,11806208974138261053457),(1802,9076667382909313130665),(1803,12618117933655197933590),(1804,140204444541154),(1805,14020088513050138124341),(1806,123709890871500),(1807,15101305038),(1808,14966907031),(1809,136903292125332),(1810,9445881522748464226476),(1811,9335178535360133865692),(1812,139103322013844),(1813,1153060609606852828),(1814,1139516820946346144),(1815,7932969247039242313876),(1816,140203236270257),(1817,1044961022799061125),(1818,74355727132375417971966087),(1819,12618126940854452674582),(1820,9076798001593969991833),(1821,66527433523253),(1822,77078356160953568625934520),(1823,38388006895680449608409117),(1824,38388006895683748747452445),(1825,1139537714687156393),(1826,6789217058628868120709),(1827,1139547611432755353),(1828,689131017068421252),(1829,1121531563521925304),(1830,139104933036216),(1831,126458804101254),(1832,9076834030390988685446),(1833,1148524020201070752),(1834,547198817283647986721762836502),(1835,1153058410180567209),(1836,828750302635262087),(1837,20771540433842114880613154476613959702),(1838,8412539555860442194052),(1839,604183654732200676539210301572),(1840,62870636653085369849487496),(1841,846777897163571348),(1842,9003056068993060610221),(1843,1153058410180960440),(1844,9187550532977523703905),(1845,1099008066954502308),(1846,75864781077185156463607846),(1847,1121526065091354820),(1848,100615985488004),(1849,135254360244374),(1850,9445746396615688069265),(1851,140204712665245),(1852,1121527164602982497),(1853,9445854496202428293304),(1854,77379997261472034310291640),(1855,134155184300228),(1856,1148557009912316094),(1857,9408965514402811355295),(1858,1153060608667295932),(1859,118210789040263),(1860,75566940623003906559590578),(1861,9224493560170953719986),(1862,9187491980684071280800),(1863,134155184259205),(1864,136903963328645),(1865,314474552489265612859512143894),(1866,106389051208817216625811481),(1867,73751743860435318383739014),(1868,84628054238688839737745430),(1869,84628386437726844896854036),(1870,103670074941846170930438166),(1871,1153061707239112879),(1872,240188176162233725023968010262),(1873,1153061709118496990),(1874,5903647236803349586053),(1875,9445881514501254799550),(1876,1153061707440578750),(1877,114852638899398225093468189),(1878,9445881521099197178046),(1879,7121271962204766388372),(1880,1040449725517054102),(1881,9445872506202152771741),(1882,103367843486942513972305945),(1883,83572547723273),(1884,1153061706232479903),(1885,1139548160517439645),(1886,139103322128532),(1887,1148557009710604447),(1888,2924853),(1889,1108003719927685270),(1890,136904097587350),(1891,604186074354943536044875022504),(1892,9187347846801680384148),(1893,55616823417926319323906193),(1894,1139547610023608468),(1895,134154513129620),(1896,1148544913002610895),(1897,1148554808607236246),(1898,19647332235249081641074710),(1899,11806353092076256960529),(1900,14093884498192558989367),(1901,140754200355045),(1902,11437553313092724842521),(1903,123708817047700),(1904,1108007568553951367),(1905,136904097587335),(1906,232751467765222564116929134614),(1907,1121530463204942039),(1908,1139538264443338916),(1909,1108003719927357575),(1910,9445881507354093281437),(1911,1153045214430625887),(1912,139104127328388),(1913,115457101809195093984813111),(1914,11363757332347545362452),(1915,9002857885317668872340),(1916,8255381592),(1917,139102650605721),(1918,77380071066462727657980064),(1919,8560158537849188327559),(1920,1153061707239252158),(1921,122060220211335),(1922,138003609215111),(1923,11806208975238779346969),(1924,11363739317949035880468),(1925,11806488200064943775769),(1926,9445795942808658911401),(1927,968373436022988947),(1928,66527232196649),(1929,134155183751315),(1930,633895424932924320242417828000),(1931,9445804952206936891567),(1932,11806488200064943972400),(1933,9408852908469007302810),(1934,1153061706366836926),(1935,9076798001593969688708),(1936,9445872510601273245907),(1937,9445746397715199697049),(1938,11437553318590417379350),(1939,1108007568822427783),(1940,1121530463137497257),(1941,1153058409375342745),(1942,1121517267924000921),(1943,7563957791726800871560),(1944,9445854497302006735029),(1945,9445795942808591663279),(1946,1117020816129425449),(1947,11806353092076257116189),(1948,9445881511201579065520),(1949,106389051208817217095598111),(1950,74357424408490929508958342),(1951,11437553330685045162015),(1952,77380661366800326631866544),(1953,139102986625172),(1954,120960708944025),(1955,1121523865933504665),(1956,1108007568822427798),(1957,1139536614907412668),(1958,7932955736241568268438),(1959,140204712960220),(1960,140204713124024),(1961,9408708772936409096342),(1962,139103322128580),(1963,140204713017569),(1964,968375085223272584),(1965,887310291930628229),(1966,9371954918370355814558),(1967,68727597703255),(1968,1139547611433066680),(1969,8449437548707872800916),(1970,8121024565),(1971,849303638425212766358411141142),(1972,11806479192865823432736),(1973,9003060562145381228692),(1974,9408654726441876037777),(1975,1121522215726538905),(1976,136904768757944),(1977,1040432680737775752),(1978,8523251547150365376678),(1979,9408911461862038323398),(1980,2576175538225075449395465706487852),(1981,711647912471830561),(1982,1396180210076278806),(1983,1139540462862344349),(1984,124825059259460919809728537),(1985,77380587633871626241040558),(1986,106389936675054052161806368),(1987,2535603292888472296341775363342365),(1988,8301827550826086908040),(1989,3457034754752140519342255528597854310325436422),(1990,1139534415212748953),(1991,9002961468658854166676),(1992,455616342612931225477283119236),(1993,12618099919256688451606),(1994,140204712976574),(1995,125358017388679),(1996,1153058408234393753),(1997,314473343452914170719805767712),(1998,9408961009155393257656),(1999,1148554810553204905),(2000,1130538761300140182),(2001,77379554359468630516039833),(2002,1153058410314768537),(2003,1121523862712123545),(2004,14093884498193632993367),(2005,8389599320),(2006,631425590922509368908993396908),(2007,84628054130599149541924872),(2008,4990064567963310287404147288637574),(2009,12986944727638752878617),(2010,66528238903383),(2011,16711999672),(2012,139103322169540),(2013,1139548159779184797),(2014,11806488200064943783967),(2015,8781695141208259084471),(2016,63477777053699592164183603969190912032),(2017,7121271975400382447766),(2018,77380624464302782478155950),(2019,1153060607593250989),(2020,1139538264174731440),(2021,1153045214564720785),(2022,139103322169492),(2023,139101979811997),(2024,1031448023820116116),(2025,77680605182215324253298838),(2026,636359517652707936282487210120),(2027,1035953266741813289),(2028,9334921801040758481065),(2029,13134545706772720951337),(2030,178128199131140),(2031,8265145769249180598430),(2032,92919001399433),(2033,77078356151936474907336882),(2034,103366625961301253300625427),(2035,9371972902526926135401),(2036,1396163716931960851),(2037,8301904129062719357064),(2038,74357498236005666696560806),(2039,1144031963700273247),(2040,725163654659670032),(2041,1121530463003271337),(2042,139104932782264),(2043,139103322169477),(2044,8121024613),(2045,66526963474457),(2046,1112492474403037348),(2047,38387859353256356462649382),(2048,126457663250599),(2049,14020097521899197530172),(2050,1121530463204860088),(2051,9003038049645675249796),(2052,106390158035981836896362576),(2053,945889557857643573877366472783),(2054,948300456955758305506547392534),(2055,314474552378733797443809763353),(2056,6789122479188201316487),(2057,11474329710398611537961),(2058,11363649245956354228265),(2059,11363433064927097757716),(2060,89464348029149190027550728),(2061,143617668984422448746939432964),(2062,1842020078028251140),(2063,8389599336),(2064,96718677692073663508422681),(2065,9335065917328345866399),(2066,30829748429675369062522886),(2067,1819524072808636460),(2068,125908846616709),(2069,9445804952208077619345),(2070,828746454143139973),(2071,114852565098911131977130029),(2072,55617340012335922936791142),(2073,93091014645392451370721300),(2074,9408708772937214402710),(2075,74357498236005667501957255),(2076,106115691372716),(2077,74356059178275094828253334),(2078,11363487112520941248532),(2079,140203236565190),(2080,9334903781686459678748),(2081,7121267459154894831764),(2082,1153061709118496958),(2083,824242854582960260),(2084,9445872502353862099113),(2085,1099008066954502340),(2086,1819489987813892140),(2087,8301863596116719902868),(2088,9003056068993060544676),(2089,1099004218327802025),(2090,77380661420849020725223623),(2091,107598678076772488547999780),(2092,6198808639032118452264),(2093,6789163015433339699345),(2094,84628054391823321830498329),(2095,626464157218668824716580651153),(2096,5192928284428498070106432943407262),(2097,140202699489439),(2098,84930507212178157044424729),(2099,11363649248705133297709),(2100,8523224525001905586323),(2101,9445881522747994382505),(2102,1040432131384615062),(2103,10847144917140509089798),(2104,107603142224867673034735652),(2105,8523251547150365376681),(2106,626455393059973521956687487112),(2107,1013432526336262303),(2108,93091568245876895357747245),(2109,1013416031379972253),(2110,4706083587042414088763262444011574),(2111,628947897897719350262158770324),(2112,716158662817661060),(2113,9335097462319832473769),(2114,9076843046387410395302),(2115,1153045214430232721),(2116,633901772826603069157905178793),(2117,1148540514352070815),(2118,1139548160047980764),(2119,1139536614974103716),(2120,136904298660009),(2121,79169199546393),(2122,1873531533537984534),(2123,139104932921528),(2124,14093884496541143916583),(2125,1148554810553598177),(2126,631425590922495838868389363869),(2127,589388335341406211309560119138526701961222),(2128,11400484171913575448596),(2129,74356280539203979342659716),(2130,123709689569484),(2131,1153045214430601376),(2132,136904298537113),(2133,84628054391829918900232212),(2134,9445854497302007029944),(2135,77378373727307819205763225),(2136,70126220757663846895968406),(2137,123709689569486),(2138,15101280465),(2139,77380587633871626240901277),(2140,53198602834803988945272968),(2141,9445881522749001294014),(2142,136904834859108),(2143,5192923331761572637269983491391647),(2144,1153051262549622895),(2145,9076901597031260020934),(2146,4706091021029657959500051830284441),(2147,684630166153011332),(2148,1265544484197007380),(2149,1139542112867983549),(2150,9445872502352050094257),(2151,69822439780767645679558822),(2152,9335183041708607463521),(2153,5192923330552646993319381700149431),(2154,1148522920018280607),(2155,15638257784),(2156,1153051262549614759),(2157,633899657833734156599254859951),(2158,7748643078046812736959218155028500),(2159,139104127500494),(2160,1148557005885464733),(2161,9445795942808659026095),(2162,53337849484119914431734252904909111316),(2163,38386863053417298511839264),(2164,139104932864184),(2165,9335174033409303806120),(2166,8264843959344669401113),(2167,9335151509363181977757),(2168,15237582629113283747895),(2169,76473819464163364680687788),(2170,6752228994339518447752),(2171,1153058410180567193),(2172,9445746396615688183967),(2173,9187302795410767290504),(2174,11474298200596664696854),(2175,84628054184646193696653319),(2176,7084410015749225414812),(2177,93091568025196665124528169),(2178,314471831225602389870454898708)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728311,get4 s2728311 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728311 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30f25abc3a916ad 0x134c0484c3d8ea6 0x370e4048dc28123 0x244a883c57b0f09) (w 0xc5c83e49138ea6 0x3d9e3eb8f66862f 0x3d8283ec41f2139 0xe9c7a84f618ed6)) (q (w 0x118e23182e2a13b 0x1f3c3e887ad162d 0x1c3a209c413162f 0x90c84751098dc6) (w 0x442e5618936a11f 0x443659e8889057d 0x24841c4855b0ce9 0x1cfc1cf510f915a))) (q (q (w 0x1cec3e951118e66 0x117c6668c04a227 0x19d65a88674980b 0x18046e04ccd8706) (w 0x2dbe5b78856a22b 0x230454a8b2721b9 0xeac71650dd917e 0x43968728480a22f)) (q (w 0x44660f981f91301 0x4242b087231881 0x2ecc69290628ac3 0x1ea44df8ebf19fe) (w 0x33fe6e787f90ed2 0x320e3b084111905 0x17ac08990fd1e7d 0x22fc0c781b09a4b)))) (q (q (q (w 0x7644598a6510e6 0x43f64068dd2831f 0x2afe3aa8769157d 0x2ecc6f182650551) (w 0x3bde3b08ef70822 0x277288dc93913a9 0x3f5e7eb89db0d1a 0x44764ec86911469)) (q (w 0x447e4f186911491 0xe62890c7332109 0x3b1a891c7350e86 0x44963218e6b05a2) (w 0x1fec7ca906b1659 0x27bc34689f0a0d7 0x234c1488c1293df 0x1aec3ae8e6b0ff6))) (q (q (w 0x2ecc69d82b88523 0x1a3451047618ec2 0x22e434c4c13943e 0x34ee15b86dd1ee6) (w 0x8e615783ed0471 0x1d7c4cb880d0f1d 0x3dce4068a22855f 0x23fa893cab71445)) (q (w 0x23fe1188b27122a 0x368253cca790299 0x42841ad4da1a1ba 0x31421adc33d01fe) (w 0x2cc481e50dd9b3a 0x20bc220902715ca 0x176c0fc835b1b42 0x29e2598c051009a))))) (q (q (q (q (w 0x2e526d0c53901fe 0x409c8724b958a82 0x44a64078ab6a07b 0x449e50e880f224d) (w 0x44ae3af90fd1445 0x3d2a896c75f21f9 0x44be34d86bb224a 0x1352898c5270c6d)) (q (w 0x2c82899c5b70b92 0x42ea590c0e10a82 0xeb4874513588ae 0x2ffe47f8bfea26f) (w 0x1c3a759c5cd1d65 0x8c2a651398dba 0x44f62bb8b1ea277 0x29d4546513f93d2))) (q (q (w 0x27a253ac75f0f52 0x127a8a0c7830e9a 0x450e20f8413063e 0x13828a2c08d09a9) (w 0x451e27c8d9d0e3a 0x3a1289ad1352265 0x452621388130d86 0x452e2ff808d039d)) (q (w 0x2aa296c52d0c7d 0x453604681cf0a1a 0xb3e24e82cf0945 0x2634895857b2281) (w 0x450617882b8a257 0x2c7a868d0d10f9d 0x914631514f8af6 0x139c25751518c86)))) (q (q (q (w 0x3acc6c89142a2a7 0x450e22190e49b23 0x2b4a8aac53911d1 0x358e75a8d6b1ac6) (w 0x35ac2af844922a9 0x45560848a631f02 0xfdc1aa82bd090d 0x298c54a8d62a2af)) (q (w 0x1f726b1c5db0212 0x16ba8acc8b512c6 0x14e47c545af8ea6 0x176c222855f0e2e) (w 0x3e0419c838704ae 0x215c5938a6514c6 0x15e450e4f8b90b2 0xe1c01b8b64a2b7))) (q (q (w 0x173485b515d822a 0x15ec51150b78ebe 0x458625484d4a2bf 0x43fa167c21b059d) (w 0x14dc6b450ff820e 0x301c2af8ad30a06 0x2b4e2ed857b16ca 0x2dd6084857916e9)) (q (w 0x35ac8aa80371d69 0xde2ed810914c6 0xb3e20f8817059d 0xa3a62ec5db18b9) (w 0x217c44488c506a6 0x3dfa1a9c14f10ba 0x2eac5ac485da1a2 0x176c21e8f251d3a)))))) (q (q (q (q (q (w 0x173420f885c9d6b 0x372a42ec80d0eaa 0x43462438481086e 0x313a8aad0e10b9d) (w 0x183c1304c4f8212 0x45968998f82a2c7 0x459e26784d10c25 0x2928b4c3db0851)) (q (w 0x45ae2578021003a 0x356411884f01a9 0x2f02427c1ff20bd 0x29da82fc44904a6) (w 0x29de010801d21ea 0x41a61d7811d20d1 0x17ac22181d91f35 0x45b604280a4a1eb))) (q (q (w 0x17ac0898f671c2d 0x355608a8d549c2f 0x18fc30e88e32165 0x45be40985bf1ecf) (w 0x45bc86990cf2189 0x1d7c351826d075e 0x43163bc88130b7e 0x28fa867c221222d)) (q (w 0x431484689df202a 0x2d4c61c8a050f36 0x299454a8b271512 0xfe424088bf1182) (w 0x27244d884430bd6 0x155c58f8a4d142a 0x82411081d30b7e 0x277e895916f042a)))) (q (q (q (w 0x2d4e1188b5d2029 0x23fc49580c51a45 0x2ab41aa4b5d8ebe 0x225c6e34aad9256) (w 0x238681c88e0912f 0x273a4efc9df1439 0x43d44f28311218a 0x87c4b685571c2e)) (q (w 0x8544d082091372 0x45bc599912b22de 0x277c4fb89ed13e6 0x12bc7aa496da256) (w 0x1d7c87e896c9373 0x277e3ae8e6a92db 0x40524f2cacd2029 0x404c54449ed8672))) (q (q (w 0xeac22b8e3c93e7 0x245482b4acd8eea 0x35143cb4b338d62 0x348e069853a9873) (w 0x35161aa833d1ad9 0x5326e3c2591ad5 0x42419c825916de 0x16bc06982be96df)) (q (w 0x22c45938889124a 0x361270bc339115a 0x1f544df46e78dce 0x299453183870cda) (w 0x7b40a6878510ae 0x313c19c874d019e 0x3094784466d86fa 0x1b7c3844d85829a))))) (q (q (q (q (w 0x3d3c35d86a92266 0x26b43468e3aa027 0xcbc73b866d2026 0x45742239024a027) (w 0x3e046b5840307e6 0x215c6c28a6514c6 0x17740ed905d019e 0x313c19c89c7135e)) (q (w 0x404c4cf444786fa 0x111e73b84470cda 0x1d342238b01220d 0x19b63488784888f) (w 0x2a8a223c4471319 0x339426a8b018b6e 0x39de3af86e10dbe 0x117473b90630fe5))) (q (q (w 0x126a223cdbb088e 0x14ca6b2cd651ace 0x1b846b3c70f1e3a 0x1a2c6b28ce50912) (w 0xcbc57f821d1c76 0x39de6dd875f0782 0x186c73b8b151c75 0x2a8c57987f29cef)) (q (w 0x1d7c26a91330c0e 0x2a8e22e8eb91b76 0x111e5058e77088d 0x33943708b47062d) (w 0x1f5c345868d0172 0xd442ab8e3b065e 0x1e643ba91348173 0x38ec348868d13a2)))) (q (q (q (w 0x2e63eb87b70172 0xc5e830864b1601 0x16dc3e48f410c25 0x3a3c70347998fe6) (w 0x1e647a78a8d0a96 0x339432586e10e6e 0xf0457f8d650912 0x2742579c75f065e)) (q (w 0x2e45668af30cda 0x1d3430d875f0aae 0x1dd422b83168173 0x1d7c2ab80b91406) (w 0x282c55184470c36 0x14d46ac8bf08173 0x22cc479855f0e2e 0xd6218bc1131512))) (q (q (w 0x215c5938a631f26 0x7b4067814d10b2 0xd62223c3390212 0x298c2af8a810e2e) (w 0x53442c8857164e 0x1aec34d91248cdb 0x22340699016959b 0xbb436a8935104e)) (q (w 0x1414018871d0fc2 0x258c0da85630abe 0x5c4593887311e6 0x22b445988b502de) (w 0x112c0898a891dca 0x33c336416f8672 0x2bfe0898dc695e7 0x44c4578d831165))))))) (q (q (q (q (q (q (w 0x33c0f68b6e9603 0x2dbe57f89d4968f 0x112c0898be71511 0x176c0ed816e9513) (w 0x71c2ca81ce82df 0x3f8a2cac08b229a 0x29d4322842907b2 0x2f9e2db853f1e9e)) (q (w 0x3d3c68a89ef0f09 0xae422886e10f32 0x106420e840d07de 0x287a3c2c75f0dce) (w 0x1e143d48cb91b02 0x27723ccc5570c36 0x27c451e88bd1e22 0x1ea465c86e70f32))) (q (q (w 0x1d7c2ab861b0f0a 0xcbc1da849a8f0b 0x22f60848c068f33 0x2fc61da823b06e5) (w 0x2fc2331cdfb0cc5 0x1e6485f844f0e7e 0x2fc620c832f076a 0xc404188491b95)) (q (w 0x6d42b181710a0a 0x21cc47983110362 0x341445f88b308fa 0x10ec089825915fe) (w 0x2994531871a8063 0x1b5c1fe8c0a8107 0x6d40b882ed0062 0x24944398d2f0362)))) (q (q (q (w 0x96468288b11166 0x2112018c43b0226 0x209c0da86d30da2 0x14c43989630fc2) (w 0x1c7429c8051009a 0x34946f288b3116a 0x40c225825914b6 0x22601e808885db)) (q (w 0x11d615982b508e9 0x141620e84510c95 0x3f2325c53f0e8d 0x1da428284510d86) (w 0x26dc48989c48e37 0x27ec4f48317138e 0x15343588e07001a 0xbc42e680e90e1a))) (q (q (w 0xfac1eb846d1082 0x1da455b86a70d5a 0x10c43af90fd21ee 0xc218bc2610ba6) (w 0x26fc50f89a703b6 0x4052018c9d51416 0x20c1fc87e1913e 0x271c4d789dd217a)) (q (w 0x1ab419c80311426 0x17344f489fb0d4e 0x174c28683170f9e 0x135427b86df04c2) (w 0x43f487b88e320c2 0x186c3af8557156e 0x36ec3b487a90fae 0xc5e70385528063))))) (q (q (q (q (w 0xd3c214800701c2 0x29d4546874707b2 0x191426a85b70a7e 0x1d7c1e48f610d0e) (w 0x21166dd87690f52 0x1d7c7ca8be720c1 0x2114870884122ca 0x1da4018861b0aae)) (q (w 0x1d1a018c75f0f52 0x29d4322842907b2 0x41842db853f1e9e 0xf663d4875f1f2a) (w 0x1da401886ad0f1d 0x44cc3e740318ebe 0xc63d4875f0062 0x211636182cd0e19))) (q (q (w 0x22b45939015143d 0x212619c89d5126e 0x277485e80830fc1 0xce44248a13138e) (w 0x1c3c4fd86a10d5a 0x4384218846d05e2 0x211421485cd1e9e 0x1da485d83eb07ae)) (q (w 0xc436f82610a1a 0x27e41fc89a28063 0x1f3c85b83d884c3 0x418462685b70dc2) (w 0x21121ecc7a90ebe 0x2cc70244298a1a 0x111c4c240b38682 0x111c4c14341933e)))) (q (q (q (w 0x111c4ca4849933a 0xad42364a8d935e 0x3ae48454aff8566 0x1ea43af8f831d02) (w 0x2f9e3b48ebf1b76 0x16dc26a86df22c5 0x1f825f3cdbb17ce 0x96408489ad1ad6)) (q (w 0x1f8619c8341088e 0x152a605c6c709a9 0x1d7c3e58e911c0e 0x227c5b789be8f97) (w 0x27725b7c339202a 0xa0c4e389af02de 0x359673e87cc9a4b 0x34944ea8b6f143d))) (q (q (w 0x27ec5b7c5571fde 0x1ccc1e28d6507d6 0x1f3459988ac9b03 0xfac49b87530462) (w 0x34945b789d5143e 0x360421889fb0e66 0x1e5c3af90f721fa 0xf14723873718ce)) (q (w 0x1f3437f84a29667 0x339404781c696df 0x61454d800b089e 0x7245b7841d081a) (w 0x2ccc1038ced095e 0x238c63387cb0b92 0x1e5c399873721d6 0x23e3af83c51c8e)))))) (q (q (q (q (q (w 0x264c0c2ce171e7d 0x1f8412c899b1302 0x107c54683411092 0x7262ab8fef07d6) (w 0x16ba3f0c44b1601 0x2474445883d1b52 0x1a3c118891320ae 0x244e12c83390ea6)) (q (w 0x1ac469289d5143e 0x7243e787cd0b9a 0x2a363b587330ebe 0x2c061f58af32081) (w 0x268c82b891b1d31 0x1f3c3e685cd0d62 0x7843a982311602 0x280450189d10206))) (q (q (w 0x1dac54689bb1312 0x11dc3af87330ede 0x1a0a48dc5571fde 0x158c12884b12196) (w 0x2a360898a631ad6 0x290c580c16f1359 0x1a84546889f202a 0x7241a088490cce)) (q (w 0x155c7f783eb083e 0x1f844c241c98672 0x1f864f189b7133e 0x266c4c181851301) (w 0x784176418584b2 0x2d1c4da899d05db 0x264a424c5571fde 0x26020c2c849030a)))) (q (q (q (w 0x5be4cd898302de 0x33c74c8c250b5d 0x42419c89a71093 0x2c044e24a8d937e) (w 0x6140b78a8d1486 0xbb44c9416f8fc2 0x3fbc4898a43138a 0x34425d41858aae)) (q (w 0x215c0a68c450192 0x112c0f084f71f02 0x26543fa84d51512 0x27540c28a49138e) (w 0x3dfc3e786b10f56 0x5bc2e6885d1f9e 0x3fbc3af837d0392 0x1c945df416f8aae))) (q (q (w 0x21245318a80830b 0x269c82e810310ae 0x287c2ab8fef137e 0x30020e4c9d5131a) (w 0x1cfc4fd83ad2072 0x107c7bf87cf0d86 0x5bc0e485cd10ba 0x1e3a0b7c75f1236)) (q (w 0x5bc0e4c6a721d6 0xda0b7c08f0ebe 0x3e0429d82e7020a 0x215c5938a651ad6) (w 0x4246d0814d10b2 0x33c0f6840307e6 0x267c4ed89850682 0xce42ab89e3174e))))) (q (q (q (q (w 0xc540278828806f 0x417c16084451122 0x2f041458fe91aaa 0xa243478e171226) (w 0x8c419c8259187a 0x1a843b582ae809f 0x26044c9804f132a 0x41623b877d1336)) (q (w 0x33c0f690a10b5d 0x532173c9a7055f 0x176c06781ed1f16 0x4241738a43135a) (w 0xde19c8037020a 0x4162e682011b21 0x221a01bc75f006e 0x27ea173c989075a))) (q (q (w 0x31fc0a842ed8ede 0xeb44538cb110be 0x33c1f589fb06aa 0x1cfc600434183da) (w 0xeb422a87911aca 0x8c4333834113f6 0x275417689a70ebe 0xb9e01b82e7143e)) (q (w 0x27ec1d68f611441 0x1d7c082803705ce 0x4163af81c8806f 0x414047803702dd) (w 0x244c5649014806f 0x34643e7408f8672 0xe7c88883370d2e 0x43240a841058ea6)))) (q (q (q (w 0x7261fc80cf02df 0xb9e39987370f95 0x38ac82487ab22c1 0xe1c390867485db) (w 0x3e944c643419882 0xefc61c43f38ed2 0x100c1f9899a8807 0x1da41dc8ce287e7)) (q (w 0x6c40b88dca888b 0x3a6c4398d53031e 0x312442b88b3009a 0x177421d80831896) (w 0x27544d3825919fe 0x4245058555186e 0x37e20b8c3f3088a 0x6c63af818f8d4e))) (q (q (w 0x5c43af90fd1441 0x5c484e89fa82e3 0x1584392834082e3 0x1e4c5ea88108683) (w 0x282c1f9c4190772 0x8848b744458ebe 0x154c25286508977 0x389a27bc73d0d62)) (q (w 0x405439e872320e2 0x24542df875f16ba 0x13dc3e7453b8462 0x31429d83eb1d0a) (w 0x24542df875f11fe 0x16fc2498f6689ef 0x158639e854a8a77 0x2632328cec106a9)))))))) (q (q (q (q (q (q (q (w 0x10a458746758af6 0x10a636f87751c4a 0x343a390c5f31d45 0x2c9c27b47cb8b7e) (w 0x3bc52f44f78ea6 0x1fd63078d1e8fc3 0x20462f581d514f1 0x278c4c280ef120d)) (q (w 0x24745328d969093 0x10ec23e88c7117e 0x27343a583110226 0x28645218fe712fe) (w 0x12941f586b1120e 0x2a140e9821f0412 0x3bc8b78e29128e 0x38c18b485d8b7e))) (q (q (w 0x14fc78d8181000e 0x3d5c88a87cb09aa 0xf344cd8c831b76 0x15543af884910ba) (w 0x36b218bc37d0b7e 0xe9472e8e29004e 0x2c5a3e5c0ef0686 0x44cc176484999ca)) (q (w 0x378c79982b890bb 0x1aec39d87ad2106 0x33c78448878d52 0x31bc8638f909237) (w 0x348481c82651656 0xacc19783a92046 0x238c86f8a8492ff 0x13546dd8a2694bf)))) (q (q (q (w 0x3bc52f4a7991c6 0x3e5c2a94a898b7e 0x440428e819d0992 0x1fcc31d8f8305f6) (w 0x29d42fe87370ee2 0x1ea456e8db70dbe 0x149426785bf0ebe 0x12ba53ac557144e)) (q (w 0xeec714874511f6 0x2a362df8aa501de 0xbec28e80890991 0x44543f9863b044a) (w 0x149426984cf0bfa 0x289c21187610dc6 0xc6c371870f0d46 0x108c29285570ec2))) (q (q (w 0x16fc53a8555151a 0x3a3c4dc4089899e 0xbb2264c5bf0ebe 0x4241a042ed910e) (w 0x319c8b4434184b2 0x2b7429f8f1b154a 0x187228ec75f0b7e 0x2a94880463b8442)) (q (w 0x8542878f1d14e6 0x221e2fe861d0c6a 0x1ba413a84c10d11 0x1ba605a80f884eb) (w 0x7221c6c38d115d 0x1e4a0e4c1eb0462 0x1322457c76f075a 0x3a143e786c10e7a))))) (q (q (q (q (w 0x16fc3af853b1373 0x29d639e8f548a77 0x3dc74287cf1c0e 0x244c4f44a8d86d2) (w 0xc444874ac993aa 0x27c44e38979135e 0x2a143588ac913ba 0x82410f821502be)) (q (w 0x16fc1be83c922de 0x1d7c87e847721d2 0xc44460847c921f 0x25bc27b8907184e) (w 0x57c4e882611376 0x74c104821f042a 0x43a43af916f21ee 0x1bec7ab497988ee))) (q (q (w 0x129448c8fda93bb 0x1c32580c54b114a 0x9541454b178dd6 0x20f475b83572032) (w 0xfac28c891d014e 0x415c006801d0042 0x1bfc70387cf0c6a 0x38a439e85250d62)) (q (w 0x1e3c7668a5f150a 0x1d4c3af85bf05ce 0x95627b88850462 0x247439e8e010c61) (w 0x415c26486350c7e 0x1d7c35886c10dfa 0x13de11887530b7e 0xfac39e8b0106a9)))) (q (q (q (w 0x31427b8e851c4e 0x1e3c4ea823104aa 0x1d7c0a085bf05ce 0x9563af90fd1442) (w 0x29a27bc52521f1 0x18d4112801d0a32 0x13dc37f8e071a7a 0x2a1471485250c3a)) (q (w 0x2a3227bc5bf14be 0x13da318c5bf0ebe 0x1ccc89444f78846 0x16fc3538e2b0dfb) (w 0x1f3c3298a74951b 0x194e2df875f1d0a 0x45846058f211ea9 0x1bf253ac5bf0ebe))) (q (q (w 0x16fc3af87cf0ca6 0x10ec83290aa8ca7 0x27ce19c89f28dfb 0x27ca580c4230ec1) (w 0x442c04749f38876 0x1e165518784811f 0x2a8e75c87f521a9 0x3702599c5771439)) (q (w 0x2c0c50f4b6f8c0e 0xacc1908016974f 0x2ccc78889d497ab 0x302e2d3862a9803) (w 0x407261cc3050909 0x300450f4c41819a 0xd443c28a0a9803 0x312e0468016988b)))))) (q (q (q (q (q (w 0x2d620fbcc4103ed 0x112c0898a7d12a2 0x3ae43fa846292a3 0x44cc5b744638f52) (w 0x26dc6dd846309aa 0x3cea231c9e3139e 0xff470947f583ce 0x2eb25accd6915e2)) (q (w 0x1e1c38c8713050e 0x176c21e8f9b1f6a 0x2dbe2208c38850f 0x27a261cc5770f0d) (w 0xb5400b4c418832 0x106476340178152 0x38ac577873b083a 0x44944f84c838d76))) (q (q (w 0x1c22658c6bb0832 0x433458a84d50db6 0x16dc2e4913d1962 0x1a2c3488a0b1906) (w 0x1aec3af89d51872 0xdb42a94cb19802 0x2c521b6c75f19fa 0x1b8c61c868b21b6)) (q (w 0xdb6580836d22c2 0x1cec39986bb139e 0x2bbc71587ab0e7a 0x1a443c34553a27a) (w 0x1d7c4e7cacd13e2 0x154c2bb913d15de 0x1cec39e87ab06da 0x1aec7158aef0e66)))) (q (q (q (w 0x154e56a8a2686db 0x1fd44e880831211 0x278c23191330852 0x1b8c5d944298b3a) (w 0x3c74341911e88c7 0x2ecc17882ef0a16 0x1e1c34587090e0e 0x1d7c4e784d508c6)) (q (w 0x10a42e485b70d76 0x154c2bb836d227a 0x1f62214c6bb0ebe 0x1e1c389868b2182) (w 0x24241818a951f6a 0x176c2bb8f851596 0x14a4190801688c7 0x26744be8bb30126))) (q (q (w 0x7cc0fd89a12266 0xfac23181d303ce 0x17242e6859d0f6e 0x12c433f8b148127) (w 0x1e1c38b868b17ca 0x15dc55986cf1f6a 0x2f5415c44638bb6 0x198c294808d048e)) (q (w 0x2684899899d12fa 0x74c0f381f303f6 0x1cec39f879b08c6 0x24c65c8df70e66) (w 0x17342e4913d0852 0x1edc658836d0b3a 0x287460086bb0ebe 0xdb60f688f08127))))) (q (q (q (q (w 0xc7410e83ab0941 0x79482089812072 0x107c0d581db03c2 0x33ba18ecce5083a) (w 0x15843e744298246 0x10c485d44638ebe 0x15863af8d928aa7 0x2d745a9873d1b35)) (q (w 0x41fa331c9150ebe 0x1fd607783a50246 0x186c04988151415 0x2b4c0fb8d6891e3) (w 0x136c3149147099a 0x176c2bb81ed0bae 0x23761db88dc83ef 0x8c480a8d451255))) (q (q (w 0x273e028901c92fb 0x31824e8c0511a59 0x14a426a4acd80a2 0x2c0a56ac52f15a7) (w 0x2d4e50f8aef8aee 0x298c54a885b03ed 0x11045ac88bf1186 0x35a41888f9b086e)) (q (w 0x176c2bb85d71576 0x407449e41f783f2 0x1c5c3ec855f0daa 0x2dbc4e88fb50e26) (w 0x231c4308a63152a 0x15dc0fb89111212 0x30e434881f90bb6 0x257c41d84e083ef)))) (q (q (q (w 0x2aec6ce84f909c3 0x1f622ebc5db0aee 0x298c54a855d0a06 0x1c4c38b85d71212) (w 0x7dc2ed85771f6a 0xff4185848683ef 0x1a443898c5107fb 0x231c54a87871f6a)) (q (w 0x7cc26d89111212 0x132e26585db0aee 0x3aea281c6cf0e15 0x15762128d430e7a) (w 0x2f122ebc3210b29 0x12b45b18779074a 0x196c1ae89e913f6 0x289c321913d050e))) (q (q (w 0x1a2c23b8577162a 0x24c3fd88f10ebe 0x27545a986bb0c36 0x7cc4d342879872) (w 0x135236ac8f1050e 0x1c2c212852921de 0xacc19086dd1d8e 0x7ec4df8971109e)) (q (w 0x196c254828703ce 0x17340748b150c86 0x2d4c3af86bb0daa 0xa1e61c868b11e2) (w 0x269c51384cb03ed 0x23c44ea9119131a 0x186c04987fb050e 0x2c542ae912a8127))))))) (q (q (q (q (q (q (w 0x30e45a986bb0126 0x2e45244093850e 0x7de40a84770aee 0xa1e38786dd1091) (w 0xa1a265c323138d 0x18a4312851f0b3a 0x15dc05c4287902a 0x289c05cc81508ee)) (q (w 0xc8c57389ba8abb 0xc760e98477063a 0xc8c18e832d03c9 0x35218ec1d30782) (w 0x2d8c0b3432d8026 0xebc0918eca8dab 0x1f664fd8971137e 0xc72427c8151e19))) (q (q (w 0x20541978b67102a 0x1c24287885c863b 0x27a41498a0a90bb 0x24f6219888c91e3) (w 0x2aee4d383bb1ba1 0x2d6606880c91065 0x158c27c85a11b1d 0x2d76314862509b6)) (q (w 0x2d7443685211815 0x20a4413884300ae 0x2fc202bc00f018e 0x14e406b4521902a) (w 0x158c007802d00ae 0xb60a7814d0abe 0x10647ec88150f31 0x1e122afca0b00af)))) (q (q (q (w 0x27da3c2c5770172 0x1e122aec6670aba 0x1b9e3ff875f0dce 0x26fa3c2d12b1329) (w 0x3be433747ff92a2 0x15dc3fd8c449087 0x304c660898c90db 0x2d7661c86670126)) (q (w 0x14845b3c5db0ffd 0x15dc3af8a0b144e 0x21b44fd8bd58126 0x2fc66098c3897cb) (w 0x422436f850d161d 0x3d3c65c91330e6a 0x30063fd87a9211e 0x302e333809317e2))) (q (q (w 0x2f942bb8843144d 0x27ec89f8c0b16ba 0x23c6478898c9087 0x44fc1a880930c36) (w 0xa1c2188b5a9817 0xcbc3cc85db189e 0x282450184190a42 0x302c5ea89f91b1a)) (q (w 0x15dc3af87b710da 0x44fc61c868b0126 0x2c0c51e42879086 0x21aa436c5770f33) (w 0x12047c283eb0b3a 0x1e625adc8bf1212 0x1e662bb89951982 0x24c3cc8e4316a5))))) (q (q (q (q (w 0x21b23ccc843227e 0xb2436c0931802 0xb653d8a7d10ae 0x29242ed843d1856) (w 0x9fc2bb87b710da 0x21b608483510126 0x10c42e98f8116b5 0x1ea43fd8f951d46)) (q (w 0x358c0164a7d8aee 0xb608485db087a 0xb45778e431485 0x15dc3db886d14fa) (w 0x30e4345809304fe 0x2c0c500402d86a2 0x2bbc7218a0090db 0xa1c3cc802d1406))) (q (q (w 0xb689f80931086 0xa1e509868d1421 0x2e42ae832316cd 0x27a4505898d102a) (w 0x132a05cc0930aee 0x1e1440a85db12a2 0x15dc4f88a1303ee 0x3aca05cc0b90126)) (q (w 0x7de50589a7102a 0x2fc435d80b903da 0x2e64fd802d17ca 0xc8c5138fef0ffd) (w 0x15dc2ab88150dce 0x2e48958a0b0126 0x186c1a888f083db 0x7b604981ed0647)))) (q (q (q (w 0x7b4563831d13f1 0x24c13f83232256 0x28420f6c0b9005a 0x390c57789c50a42) (w 0x7b40a0912b03c2 0xb4049875f0172 0x2d7466089948173 0x30e40498c13227e)) (q (w 0x7b601680b903f2 0x2b5a18ecd151f69 0x1c4c38b84b109c2 0xadc36e8fb50d32) (w 0x26842ed85cd1bae 0x190c841913d13ee 0x1d7c18e82910d76 0x7cc61c868b0126))) (q (q (w 0x7b401680b913f6 0x2aec57789928523 0x7cc0f682911c86 0xb404980b903f2) (w 0x15c89e89ee805b 0xb461c8093050e 0x7b628784d48173 0x213c38488e309d6)) (q (w 0x282c35d832f102a 0x30e404980b90d16 0x1a541978a0a8173 0x1a2c44081270016) (w 0xa461d7906904da 0xc76580831b2271 0xc8e2a080e30a9d 0x155c148855f2255)))))) (q (q (q (q (q (w 0x24c01680b91872 0x378c13282a28173 0x90c42384111766 0x24c5f8913f0746) (w 0xa460168c390d16 0x41d487986f71bcd 0x31b434182a91dee 0x2c09980470072)) (q (w 0x3dd4836906b0ef2 0x2e1413683a30686 0x44fc44c83a30ebe 0x2e423b8c390d16) (w 0xb6049802d0522 0x2872049cd150f01 0x3fe450f40b9805a 0xc5a265cfd70523))) (q (q (w 0x11dc409877d21ce 0xc5c7fc8a00862f 0x186428c830104a2 0x11bc1f586ed0dfe) (w 0x251c54289070a7e 0x5040778aa50412 0x11dc2e981d30aae 0xc062df88131602)) (q (w 0xb488e8b330f0d 0x11be33a8786862f 0x2c54270cf6513d1 0x1484552846e8a43) (w 0x16fc713873d162a 0x1d7c26586bb062e 0x132e1888970862f 0x308a290c1091e49)))) (q (q (q (w 0x17ac4a8455d8a7e 0x4f61fc813c8abf 0x226409808914f1 0x3682148cc130521) (w 0x12dc2b146198192 0x14e47f24699820e 0x16fc176908c8a73 0x221c28e84d485db)) (q (w 0x16fc3af8add0ffa 0x14767ab86c90d8e 0x2e4176c81305d9 0xa4614883170dcf) (w 0x22211cc33b0471 0x282a044c0b90fae 0x16fc552873d160a 0x329218bc0b90126))) (q (q (w 0x18d400285110602 0x2a2471385251c0e 0xa443af881322de 0x1cdc0778e290f96) (w 0x16fc55287410e7a 0xc0618b80b90126 0xc5e4c681eb134d 0x2c02180c30108dd)) (q (w 0xd9c152446f856e 0x14943418d3b1172 0x2c0418e8de30dba 0x305c351875f0f9e) (w 0x204c2df842308de 0x1cec8428760863b 0x305c351831d0e66 0x204c2df842308de))))) (q (q (q (q (w 0x2e41488557063b 0x18d2049c3010126 0x1b6c292867f0a22 0x3af452f87370e82) (w 0x4392180c8130b7e 0x289c2f584431672 0xc040628a0b0112 0x74c10a8209137e)) (q (w 0x34544f484bb22de 0x1a2c05c82912256 0x155c18e80932236 0x24c88d80b90522) (w 0x24e05880d48113 0xc063e9865906f1 0xa4418ec75f225d 0x1d821b3c5bf0112))) (q (q (w 0x1b2400584d504ea 0x1eac07180f70d8e 0x2c142b087d10e66 0xd9c50588170832) (w 0x16fc14880890c86 0x14744b643678172 0x224148802d2256 0x2c13a8bb2805b)) (q (w 0x1aec86c912084eb 0x204c321908d0d36 0x11dc0168f4b1766 0x16fc044829106ce) (w 0x16fc18e402d8172 0xc7604480b90522 0x458425682750601 0x1d142a0853f1c52)))) (q (q (q (w 0x2a9407787370e7a 0x1d7c0168675063a 0x16fc14880890c86 0x1b9c044402d8172) (w 0x3cac505402d805a 0x205450a40899446 0xb404480b9901a 0xfe40f98b908113)) (q (w 0x28845648a1e84eb 0xc060168a228523 0x27a4513843d011d 0xc765108a1f13aa) (w 0xc0455f8ab70e66 0xb47b980890ebe 0xd9e5fc89fa8113 0x282a044c0890602))) (q (q (w 0x7da237c7691c8e 0x289c148804f0d62 0x11bc5108a1f13aa 0x13e4f480890d5e) (w 0x20343af90f713f5 0x224357804f03ef 0x29e42a9808e809f 0x288450f89d513d2)) (q (w 0x1d7c3eb87a90ed2 0x11be04486af101a 0xce421e85db1cd9 0x27a4513831d04b2) (w 0x11bc5108a1d13aa 0x224357880d0ebe 0x1d7c87b89fb009e 0x13e04486af101a))))))))) (q (q (q (q (q (q (q (q (w 0x15e45a38eb3134d 0x282c148898d0d62 0x13c4ea8a21143a 0x2264f4802d0172) (w 0xdc148c71b1c79 0x26341d6876f0af2 0x288c50e8a0b13f6 0xb405c804f0ebe)) (q (w 0x3d4201bc9e90112 0xc0423b837d0792 0x19ba044c037009e 0x2634513831d0f36) (w 0x1d7c0448a21143a 0xb47b9804f006e 0xf6458c80fc8113 0x1da42ab8be70062))) (q (q (w 0x221459386628063 0x216448a81b28173 0x1a3c1a9814f0616 0x94405c828a8367) (w 0x11940d980fb020a 0x24c4572802b137e 0x3240688833105e 0x8c4320875f0f6e)) (q (w 0x17340fc87530d1e 0x2ffc16e81c9134e 0x7244d385cd0826 0x2e60fc868f0ebe) (w 0x28c09681331c15 0x11940ff808b0b2a 0xc84572802b137e 0x20bc2e6841305ba)))) (q (q (q (w 0x1d7c06780c9134e 0x40f2082ca27143a 0xc14185882f15ca 0x3adc0828b3106b6) (w 0x155c05c804b00a2 0x288c3b787530462 0x26340fc8579005a 0x2e650e8a270bb6)) (q (w 0x41c02684b714b9 0x289c2ed80b9020b 0xb451184770062 0x28744c681f90af2) (w 0x2754510808913f6 0x203401b804f143e 0xc64f4802d1446 0x243c4bc82551319))) (q (q (w 0x43a4347853b1416 0x288450f89d5101e 0x27a4018802d1446 0xde3eb81708063) (w 0x4243378e9d1c6d 0x27ea027c5db0af2 0xdc513804f15f2 0x26342bc875f088a)) (q (w 0x28740168a230806 0x288c4068a210062 0x13dc8944037805a 0x100c1f9863105ce) (w 0x1d7c2aa830121d2 0xc601b85bf0062 0xdc018880f1445 0x44b41804031805a))))) (q (q (q (q (w 0x15e44c640318062 0x22341f68356806f 0x98c474887f046e 0xe1408a90670ea6) (w 0x22d441e8bc11a6e 0x2f8415c40898672 0x1ebc3d88dcd0cfe 0x1b647188ead0e76)) (q (w 0x2fba05cc4571012 0xeb45a4412d87f6 0x5c680083948267 0x3f20d9c0f719a9) (w 0x9561f28ccf0df6 0x33a216ec53d0ad5 0x1cbc2b5431d8db6 0xf6610d8e8c86a7))) (q (q (w 0x4b2222c75b15f1 0x2ee2096c1df0886 0x24cc015446f880e 0x13de50b8c1f1396) (w 0x406a28ec3bf13d1 0x1e845e0855384a6 0x237c2d180d48ac3 0x20644d540d59052)) (q (w 0x208c08783888b2b 0x1adc447892d0aa6 0x386c3de84e50322 0x299406580d30ac2) (w 0x8ac118813d117e 0xce43a881d91722 0x76419c875117be 0x43e09e88c114d6)))) (q (q (q (w 0x154a2b0c8191471 0x2e44451888f0456 0x6440ca8193117e 0x64606980cb0672) (w 0x22d441e83d50cc9 0x2e644ab818b04ae 0x32c0c88bd31bea 0x62e3ce87510672)) (q (w 0x13940c6888f15e1 0x2f4c70d85830a0e 0x2a544ab8ed90fb6 0x227c41e83050616) (w 0x62c5ef8359220a 0x20644008a3b0f3a 0x24cc2ca85610ea2 0x27620c5c51d0672))) (q (q (w 0x62e1e3818b1032 0x6362fa85b10c6d 0x24120c8c5ff2261 0x62e0c5843d1002) (w 0xecc0c5881913fd 0x26ec0158c688317 0x10ec08741939266 0x16a46fa89cd13c6)) (q (w 0x26d2087c75103e6 0x13dc087899d0056 0xf1c1e281931002 0x62c28e89330766) (w 0x15c430584c6821f 0x12413c418b8ade 0x32ca0c9c6810cfe 0x338212bc7330e72)))))) (q (q (q (q (q (w 0xf5667d8c95198e 0x2caa27bcee1098d 0x1241cf45618752 0x18c640b88e28b2b) (w 0x198e361841d0fa1 0x2122332c1031021 0x16fc40b805712fe 0x1964231466f8ebe)) (q (w 0x205c6c584191d0a 0x44dc51144198b7e 0x16fc6944463805a 0x3a1220cc3a10832) (w 0x40ec20e8fb91c0e 0x1c40b877b0262 0x3f0c424441d8696 0x52c14580fb04a2))) (q (q (w 0x7a447f8859110a 0x26a40f4c693019e 0x44dc02982cf145a 0x25cc51480550b7e) (w 0x10744f5898f13ae 0x348420c8463102e 0x3e475e441d8ebe 0x7a2361c53d1fee)) (q (w 0x28b44d4805500a6 0x263c4eb89731452 0x44dc16786c313d6 0x348420e875f0b7e) (w 0x15620c8463102e 0x1540f4c8170a75 0x17dc2918f1e80ab 0x1dec29e8ff714ea)))) (q (q (q (w 0x15440b86311436 0xb3e337805588c6 0x17dc244856509a9 0xd2c09885230732) (w 0x15c6498ae70d86 0x205c167877b1f72 0x15602a83a90c62 0x15e34a80670551)) (q (w 0x2cfa167c5130e19 0x433c02a441980a6 0x107628584d480ab 0xd4a231c729153d) (w 0x1409d43538e52 0x1efc38987c08a77 0x15762dc855c8c63 0x19be37284bd1eed))) (q (q (w 0x53234ac4071235 0x3df2361c14f001e 0x10f44c3848115c2 0x190c34e867e8d8f) (w 0x46c52a46c98ed6 0x59472c89bf12e2 0x12446946e782d6 0x16f42a546eda07e)) (q (w 0x1bee3b184d522c2 0x440a38bc3ab20f5 0x1d147674761880a 0x330c63147858e62) (w 0xc246b447998492 0x100457183748613 0x22fa3dfc35107d6 0xfe401547cb9bba))))) (q (q (q (q (w 0x204634e86608fff 0xfba411c3fb0055 0x317c25088338692 0x220640d88ae9087) (w 0x3532443c1f50c21 0xce41c648b98ba6 0x23a601489d6871b 0x42b2478c8191ba5)) (q (w 0x1aec4ef49058d4e 0x16b627285ac920f 0x15c20aac1550bdd 0x1dec09586b91c9e) (w 0x3b3c25745ef8a7a 0x246e3688154921f 0x1cf436f84c70ae9 0x24b63b987f10fe6))) (q (q (w 0x2292498c50b098d 0x254619c889f221a 0x18e24b6c5c10a99 0x67431f44e989d2) (w 0x16c431c45658aca 0x2d524bcc5f112e7 0x15aa4bfc4d30be2 0x49459d49958eda)) (q (w 0xce41fd8ed49343 0x278e3b1855093bf 0x27ae24e8b250945 0x2bc24cac5f91329) (w 0x27be2d2859f0bb2 0x2462ff82090121 0x3b824f8c5f71dc1 0x88455c49f78be2)))) (q (q (q (w 0x284e0f18b2e9403 0x238a325c7af0c95 0x14c473a47fd8ffa 0x4046034a17903e) (w 0x47c5c3800a9473 0x1cb439a856f1dc2 0x3bc7314a558e82 0x297e4018eec94bb)) (q (w 0x29e64608a6b0c61 0xdc47678bb11c45 0x2fcc80a4a7d8eb6 0x1842544cb2714d6) (w 0x29ac1f4461183f6 0x10cc4f743e9964e 0x1204315862905c2 0x1a3c28049ef890e))) (q (q (w 0x8c41ad45018c82 0x243c65e4a9f8192 0x12f418e490f8eb2 0x2aee7b585509573) (w 0x241255fc0272275 0x24163b783ad1036 0x1a9c563c6bd0cb5 0x2b763028f489593)) (q (w 0x2b9e3a883fb1721 0x388a1b6c57906d9 0x8e29e80270046 0x1072577cbcb2075) (w 0x18e431e85b10b7a 0x1624288916095f3 0x1ddc29e8d4b0ae2 0x19fc28b856a960b))))))) (q (q (q (q (q (q (w 0x16e426a4b198eee 0x1ddc25e8c76965f 0x2ce6320864e9663 0x9bc2b880390551) (w 0x9be3bb86a30986 0x252259dc5bd214d 0x101c1aa4b3f8c86 0x86431b4b47819e)) (q (w 0xeac5a04b558b82 0x2ce61188b389683 0x18d25adc5f11e91 0x20425aec5251032) (w 0x4582408c7570c86 0x16e42a74b678c0a 0x25b6074896c970f 0x1b22191c7670645))) (q (q (w 0xa0e321828313ce 0xce40f580cf17bd 0x3b6428387da93cf 0x32c0198a9501aa) (w 0x3b542d588bf0026 0x37d42408ae717be 0x279c3ce83391146 0x3562008751087a)) (q (w 0x5ac2a7801d1a21 0x8542e0896d1cb2 0x2f2e4038d869763 0x17425eac11f0ae1) (w 0x23525f2c4cf09a6 0x2b8c2a748d58bb6 0x3b7a5f3c59d0b52 0x149470e4bf18952)))) (q (q (q (w 0x29fc31e8bf38c72 0x20641048bff9676 0x34245db8ed89803 0x22ae35588aa976f) (w 0x23c2605cbab1e7d 0xbfc04c4c178eb2 0x1da44018ab68133 0x308e221898685ff)) (q (w 0x284a61cc21f210d 0x1dbc60d4a138622 0x314653d8626988b 0x15e47c089091f65) (w 0x4be0978d4a98c3 0x37ba634c00501f1 0x248c1e84c6d8dd2 0xc4414643d1916a))) (q (q (w 0x18fc2f890b4851b 0x1cb470c49238c72 0x19dc4ca4c779ba6 0x426a33bc73d1e0a) (w 0x2cec70e49958d4e 0x3a1a491c9231936 0x32fc7344c938986 0x34748574cb18ed2)) (q (w 0x1a9c3c74cbf8426 0xf444af4cc19036 0x328a1e8c7db12c6 0x1b746014ca39036) (w 0xe7220dcc810836 0x176c0848ccfa01a 0x33a63ab8e7a99ab 0x19fc3408049052d))))) (q (q (q (q (w 0x1d1c2cc87b4852f 0x3394866459983a2 0x120c1ce4ce5863e 0x33be1a680c28907) (w 0x2dc2b785930e8d 0x2ec3a340b7816a 0x153c2a8858d160a 0x1ddc3b1853d016e)) (q (w 0x1ddc55c40b78c86 0x458435e904a8177 0x2ae600380b68b1b 0x2c160208f27098d) (w 0x38e204cc51b0131 0x1bb4262451b8ef6 0x1ddc16e4cfda07e 0x34264048ea299ff))) (q (q (w 0x298258ec5e11639 0x143e287850b14e6 0x3d22530c43d0fb5 0xb72539c76d024a) (w 0x294c5784d158eda 0x34662be878294a7 0x3d72672c81519c9 0x1dcc6b94d1d899e)) (q (w 0x2ea68fc6df0c12 0x1648b640bb8d36 0x190c34f886280b3 0x34863b98dda90c7) (w 0xe6a692c4c31d61 0x34a63bd834b0262 0x34b6199881f2055 0x2b2675c0ed19d5)))) (q (q (q (w 0x2cda056c21d0666 0x2e7c7624b3781d2 0x1aa43854b9f9dc6 0x350e2de84d49a77) (w 0x2cea6a2c2e91129 0x16e46104d55903e 0x31a60048c689843 0x400a0bec5b902f9)) (q (w 0x20246cc4d658e92 0x458435e84f49ae7 0x360e3fd8dba9b03 0x1fc47c182fd161d) (w 0x2e7c5854d8b8f52 0x362a5cfc53d1d22 0x3b5a6c6c75f0ff6 0x1d442374d8f887a))) (q (q (w 0x1212237c79d0b52 0x139445d4485887a 0x1eec3de85e9204e 0x255c3d18d4d0fb6) (w 0x1e7444f883d152a 0x1e8e0928aa08bd3 0x18a454a8a631f81 0xb348a04d918bb6)) (q (w 0x38841cf4d9387ae 0x1a8c1368a710d06 0x33c4d44d978ef2 0x7cc7c34d99931e) (w 0x36a600884a69b37 0x1ce255807309e9 0x10d621f84351059 0x20d221fc547172d)))))) (q (q (q (q (q (w 0x13d61a183750722 0x9cc64482fd073d 0x4c426245478ef2 0x2524340839f0a26) (w 0x15043a383e30012 0x1d943bc86430686 0x20d407184f4906b 0x15043a381d107ba)) (q (w 0x1d941a186430ef2 0x9cc73282b883a3 0x9ce0e887650c86 0xe6c15c836b20a1) (w 0x1d941a180b50a8e 0x1de4321827303a2 0x197416b837887bb 0xf747f68765048e))) (q (q (w 0x190c3bc81d104e6 0x1d9473241d18686 0x458456384d484e7 0xe7c1f187470a7e) (w 0xd0c33e84c5008e 0x373413982b90eca 0xf7636d87790c86 0x2a1f1cc630015)) (q (w 0x9dc1f1c3e30492 0x7441ee868509eb 0x1a021eec7790c86 0x1de40e8864309ea) (w 0x7441f143dd87ba 0x130c81b41d18c86 0xf740e883e38ef2 0x150c5e841d18c86)))) (q (q (q (w 0x74634d81d087bb 0x28b427ac6751435 0xb450d4547a2be 0x20d60ef899c8cfb) (w 0x192e372864b09a9 0xd0c6148b0d1789 0x25d40f189c29293 0x1d8c8b0865a958f)) (q (w 0x152c2e58c68972f 0x2e925e2c7450f0a 0x141c2c182e509ca 0x1f6c23f8bd31c36) (w 0x2a5446089570fba 0x1d2444f8b27107a 0x2c923eec3fb0f3a 0x2b143fa4b258692))) (q (q (w 0x137457847f58ece 0x121c24087c105c2 0x3eba3e0cd7b1ac2 0x43fc4144ac5819e) (w 0x1a741414bd193a2 0x32263b18e888507 0xe1a683c7731a0d 0x35321c2c38520de)) (q (w 0x2f4a6b0c39d05d6 0x10f4200847f0ace 0x5ee0bd81cc8acf 0x43da6bdc69f22a1) (w 0x2ccc5114dbb8eb2 0x371e3b688369667 0x31da141c6670505 0xee46394c779002))))) (q (q (q (q (w 0x2bee3b38afa98e7 0x29ca6bac5fb1ae9 0x114c2b04a738c0a 0x151e0a085468ac3) (w 0x452a3f0c7670fc1 0x203c3294dcd841a 0x1e6607b87988ca7 0x27da18ec69b0639)) (q (w 0x1d5c66045438a86 0x2b263ab8ac893ef 0x278a5eac54517a9 0x182428749e38a7a) (w 0x308629f8c208a1f 0x21221f9c75507e5 0x1fe412a4849902a 0x2e63ba80b884ab))) (q (q (w 0x2c623b0c7510ec1 0x49c5a04b19897a 0x22f62bc88bc9683 0x301215fc339057d) (w 0x1e241734c0583fe 0x1e263be912685cf 0xa42641c8151905 0x207c1ea42918eaa)) (q (w 0x243e077890e87ab 0xfa2660c3ab1fa9 0x1a3c59c43e98ea2 0xd6e064835a9673) (w 0x2a22630c5dd18c1 0x9453b4a898e9e 0x29de2bc8d62804b 0x25f2096c7510259)))) (q (q (q (w 0xc24187497d964e 0x40e41d490728613 0xcbc1d482a2861f 0x1a0417781929ac7) (w 0x1ebc3904dd18e16 0x2cb467a4721900e 0x2d3c5f44cf58eea 0x2fb41778680969f)) (q (w 0x27a25f4c7710e76 0xacc6694dd783a2 0x377640d8f3099a7 0x378e3cf85830f79) (w 0x379e6798adb1e15 0xe5a6fbc819210d 0x25c21d0c3a12072 0x5b4042819703e2))) (q (q (w 0x15ca0b6c1cb039e 0xc720cbc751080e 0x190c56484d50982 0x170452f431d8ed6) (w 0x44007864e8ae7 0x30f45dd828b12a2 0x8c4320833904b2 0x22ac47d890e801f)) (q (w 0x1d6c3c987390e6e 0x206420189e9077e 0x17e477048ab93d2 0x204c74248fb8ee6) (w 0x10f40a28a6094bf 0x3847894dfb83d6 0x38063538ee681c3 0x3ca25ebc3ad17ad)))))))) (q (q (q (q (q (q (q (w 0x13a464c4e05877a 0x14c455444e98bf6 0x135427585649553 0x3ee45cf8b0b0bee) (w 0x159640788e30b8e 0x171e22187cb1f79 0x1982705c3eb0b9d 0x1d8c12284ad11b2)) (q (w 0x387682982b89c27 0x3d32595d1231656 0xd2470e4e258272 0x205442e4e1d8e86) (w 0x304c34586bb109e 0x25ca427cb15065e 0x3164453485d8bea 0x3166287863c92e7))) (q (q (w 0x2f7a27bc4f706a5 0x1ab47734e378672 0x14c0fa81469c73 0x16bc06882be9c7b) (w 0x249444488ad164e 0x391e1c38e439162 0x36424f1c4ad13c5 0x393e42b88611222)) (q (w 0x397619783c10941 0x32c640086d91961 0x398e3d786070fe1 0x323667587451919) (w 0x2a926c3c8091b0d 0x3332732c53f0b62 0x9643c087190e2a 0x33ac00d8f8e8e2b)))) (q (q (q (w 0x2322077c76701de 0x1cbc7c747198e56 0x2d861a18b609193 0x2a3e08f8545151d) (w 0x273e0a689cf02a1 0xffc35a8a79090d 0x176c6b04a798616 0x15e42ed900e999b)) (q (w 0xfc419f8ed49ac3 0x12ae255854c9cdb 0x36f262fccd718bd 0x1d5c7004cd78656) (w 0x13de39784f69b7b 0x134c63b84c70081 0x79c2f08bc28083 0x39d63ab8ff29c03))) (q (q (w 0x37e2700c4431c01 0x231c6c74e778d5a 0x402c6ca4e7b92c6 0x298c54a8b6f205e) (w 0x242c48488c714d6 0x39f63ce874f1222 0x13e46ce88ef177d 0x40ba477c5db0c52)) (q (w 0x1d3c1ff830b18ca 0x2dbc56d8ccc98cb 0x23144868d90999b 0x1d5c0c74d91917e) (w 0x367673d8ef2831f 0x362273dc43d1e6d 0x1d8c7354b7796ee 0x2a0e03a8a829d03))))) (q (q (q (q (w 0x3a5270ec7311c39 0x1afc69d4e878b52 0x188c26e87b89a77 0x38741cc44dd8b4a) (w 0xec13e46238ac2 0x3876273854c8f73 0x1282021c5150085 0x127640d849d198e)) (q (w 0x325a28ac79d1739 0xedc7294b9d8bfa 0x101c7844c9793d2 0x12844198c42998f) (w 0x17cc50048338756 0x310e1af89e89403 0x8b4186806d0591 0x1b648a86b50586))) (q (q (w 0x8b62a189f109a9 0x9ca161c0150e4d 0x3722164c6430d36 0x22c0ff81cd0336) (w 0x7364098b448337 0x58c0b280650795 0x1c9e2dc8c6a861b 0x37124f8cd111bdd)) (q (w 0x2d161ce87db0a0e 0x12aa635c67d1445 0x4a46924d118b7a 0x2c4e58989e89d13) (w 0x55e3b381571919 0x32361a183a51b59 0x269a746c81b1b75 0x10c41098bc11c2e)))) (q (q (q (w 0x3c1f5849b0946 0x96414487530606 0x100c4f44e9593aa 0x328c5108e950807) (w 0x1a9c50f86ad0d16 0x328e1e2881b0f2e 0x27ec65187591555 0x328e1e2881b1d1a)) (q (w 0x125c764815306f5 0xf142228343091e 0x1d6c440437b8ede 0x8a40628376878b) (w 0x3adc0ee828b0296 0x35543668d2d12e2 0x222442f8a1d0d9e 0x22c44598deb191e))) (q (q (w 0x296c12c8a250c82 0x17ac4ea83f3143e 0x1ce434586ad0d4e 0x4043c9879715ee) (w 0x27ec5108a27137e 0x1d6c733877d131a 0x127422784311ca6 0xf141dc881b19f6)) (q (w 0xc521e2cca313d2 0x1e745c9405380a6 0x313477e80fc862b 0x391a07ec71b0a0a) (w 0x206c07e450584b2 0xf3c02940fd8ed2 0x3c14582c120be 0x244c1448c3d1c86)))))) (q (q (q (q (q (w 0x96419c82310d1e 0xb064258a3880a7 0xf3e19c8e43126d 0x289a38dc60d1d05) (w 0x115422b89bf1c7e 0x269c6738a251086 0x32a472b8e2d1cce 0xd441d6876f17ae)) (q (w 0x1afc7e248439036 0x1166245844f08b2 0x4246b588571179 0x30c450d484b8bb6) (w 0x377c4b8884b15ef 0x26fc4ea881b1727 0x1a9c42189fb1bd6 0x1d8426e8dc497af))) (q (q (w 0x242425985370f76 0x2fdc5fa894d113e 0x286c2ed81091ad6 0x1e743a883391862) (w 0x11645eb44dd84b2 0x1a9c26e83eb192a 0x14c6f58a1f137e 0x206c23b8a2104b2)) (q (w 0x1d443ac884313f6 0x11663eb89d5078a 0x32045eb84310a11 0x269c73c86cf0dba) (w 0x27ec19c879d16e2 0x176c57b44dd9086 0x26fa284c339175a 0x14242188deb1726)))) (q (q (q (w 0x106a284c81b0f3a 0x1374284841b8922 0x2dc44d389d50f6e 0x210c4fd83390f3a) (w 0x1df486b881b1cce 0x137666a8a1a8923 0x29dc57b45099862 0xccc4b88c0710ae)) (q (w 0x1424218837f093e 0x1edc40d86470836 0xce43ce8b71134e 0xb2a1bfc77d21ae) (w 0x10c428442cb8de6 0x1b7464082cb093e 0xdfc50f8e790c86 0x116473390d70922))) (q (q (w 0x1df43ce8b71134e 0x27ec19c881b06a2 0x27541e287591086 0xa0e36c828286ff) (w 0x201478e87af09a9 0x1c3c5c686bf08a2 0x1da440d8cd90e12 0xdb457b441b8d4e)) (q (w 0x33c0cb88a710be 0xdb619c8c81134e 0x11660cb8c251589 0x269c65982c1137d) (w 0x3adc5f6874308b2 0xca41f782cb12e2 0xce41a8849f0666 0x6a2160c6e113aa))))) (q (q (q (q (w 0x31403a852f165e 0x65c0a68eb7134e 0x1c44593885f1892 0x22b445981e10202) (w 0x114449b89bf0d7e 0xb04218848b08ba 0x106c37086df06da 0x1a9c1418a2104b2)) (q (w 0xce440d8a1f0d0e 0x27543ac884313f6 0x356c1e742c1944e 0x1b643708a211902) (w 0x1ec2e981b486db 0x78408080a311ca 0xf3c4df80751442 0xccc218845d08a2))) (q (q (w 0x40544a88a2080f7 0x127c39d83eb1c32 0x12c028807b100a 0x206c199836d0672) (w 0x229412c8dfc80f7 0x386480a868b1442 0x127c39d83eb20fa 0x191c19c881b100a)) (q (w 0x78469f40a38462 0x1ec051845d137e 0x1ee40d833306da 0x26fc50d8d9f1b85) (w 0x28e5138a39117a 0x35f42188c35137d 0x3240688553093e 0x16bc3b083f507d6)))) (q (q (q (w 0x21c45938ba9202a 0x25c4199807b10de 0x1d4419c881b0146 0x1ee1188a270ed2) (w 0x355c2868fdf05b1 0x361c47287091862 0x435c36c8e311f5a 0xfac0628cdd1442)) (q (w 0x40542d7876107ea 0x216442b8b27167a 0x186c40d877d00f6 0x289c3a887b70672) (w 0x24b203dc2310c8e 0x367c22e816d11ca 0x40442a8a1b137e 0xabc45380fb0212))) (q (q (w 0x33c20385a9032e 0x289c160807b134e 0xce440d89d506fe 0x328c3ac884313f6) (w 0x1db426e407b878a 0x12843c88a270862 0xf0c19786ad1f3e 0x210c4fd881b00f6)) (q (w 0x111a03dc3c50eb2 0x107c50d89a70bb6 0x2334251876d07d6 0x289c40d83c3065e) (w 0x7b438840a381fa 0x1aec2db85c90e12 0xc43538c8319ca 0x206c618416d9036))))))) (q (q (q (q (w 0x28c0f0c16d1436 0x210c4fd807b144a 0x14a0f6c3c50eb2 0x1a9c5108a1f0ea6) (w 0x27540f682af8d42 0x289407e8a270146 0x1d6442189fb00f6 0x2ff203dc3c508ee)) (q (w 0x289c6cf80fb1da6 0x390c1578db3070e 0x275450f833904b2 0x1ab435389fb1442) (w 0x1d6461888811ba6 0x206c1e284771436 0x263403d85790147 0xf0c848407b9946))) (q (q (w 0x2754084850481fb 0x39dc0518a21143e 0x289c478876913ee 0x1d6419c898d143a) (w 0x7b665183c500f6 0x1d64513813313f5 0x7744df413383da 0x1bec062814b0bea)) (q (w 0x18742a789711d6e 0x269c2e083d9142e 0x287c593885f032e 0xe1c02988ad1166) (w 0x288451282590ea2 0x2adc478816d0e6e 0xce440d81090eb2 0x287407e89d5055e)))) (q (q (q (w 0x328c03d898d0266 0x26340518477078a 0x8c45a340539946 0xeb4622407b93aa) (w 0x14e40d805313f6 0x206c1e186ad0f2d 0x2aac15789fa8147 0x28c4ea8477115e)) (q (w 0x3f63ac881b0f2e 0x286c38d8d9f1f41 0xe1c4df80fb0212 0x289c12c8e431b66) (w 0x1a9c1578a21143e 0x275423b878b0d42 0xeb44fd83390146 0xe1c0848af68267))) (q (w 0x287c19c82591c86 0x26fc6f48edc83bb 0xce428a89a70402 0x1ec5618edc83db) (w 0x86c10789a7137e 0x31dc51381ed143a 0x287c11881dd1442 0x1ee05189d51036)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,220453289377796),(7,2576153253188748146221171624812585),(11,515044718533180521813973803150),(17,136903627415685),(18,4462669914206844764081978162167941),(20,8412530502476195242009),(21,4685909879624235917343),(22,16979533911),(23,1121530463137489065),(24,139103523110999),(26,71939646596753318401589398),(27,83569393999959),(31,62266801009150399167463567),(32,1148554808875737222),(33,15436669071),(39,38387195238940657437827097),(41,16711688352),(42,139103321989303),(43,574459795310133834047684739206),(44,62870046294220767264604295),(54,69288544868722721246115820953237954577),(57,8707854109071897665669),(61,5050894464403387238404996783841305),(62,5801001898111737049873366395265028),(64,5801001902343641559859117187842065),(65,124825169939925362268364831),(68,71946534327728328561881216470743367720),(71,42540427933790799723709891247849513001),(72,8301967165713808564359),(73,1033125767164584837124),(74,1112492474403037332),(75,1121500773102297223),(76,131402243891334),(81,16711688361),(86,7674714813513627435144),(89,28412155085388391460806675),(91,8523427206779433541764),(92,1148545463832027319),(93,127008962699471),(95,100067639189659),(96,1121523314164293729),(106,38388006751547119590703133),(107,1918587496001439842308),(112,134155183825043),(114,5903665252851260727429),(115,6789217066326187810969),(119,828761847507263621),(126,1121502422435799065),(130,255044061096568073097423560711),(135,636377351706632984446465417281),(140,51509329277412593564895366843241381892),(150,314474553411841525468658655257),(151,1040453574142976132),(153,9187527993535821684761),(158,11806208975238309601309),(162,1724914395572043808),(163,2109588490735310590562870363340808),(170,29017724957496355706208286),(171,6789217054780443140229),(182,9335174031757620346967),(183,217895582757038166813528195080),(184,69520835582720337681768598),(189,67102393593621030745907342),(190,8080394567646874599564),(194,103367843486943064869093427),(197,74357424376962979915284614),(198,1013430326641557663),(199,17114800357),(200,8302025738897511932049),(201,609138438975003871658447847592),(202,11806335077677747380245),(203,11363757328498918924313),(205,549708248595942827329437540497),(216,140204713124069),(217,1031425481885761669),(219,14020088505352482988085),(221,67405731727066671241920652),(223,37782510941183411803652118),(228,250090486701993780275893706760),(230,1139534415682732237),(232,127008962437301),(240,9335174031760237797544),(242,711654512695975969),(244,1139536065151377593),(251,139104932274230),(278,9076811512392852275335),(281,9445602261634590695569),(284,6247269390239372531636359359774726),(298,9408979025199143248053),(299,9113547359708362563741),(301,89464348038143194538647559),(302,11437445232199360462895),(304,7084369465202650300469),(311,69823399128553618576580743),(313,1044961022799421613),(314,287231407963689860433635999773),(320,8782570580117619737042018246213673),(321,1148554809681158270),(322,9445872513900344737965),(323,8486529200182671515712),(324,38387195256937462955900969),(326,89464347867006408832720904),(328,9408979025203304079544),(329,1008912431551160473),(330,117655865139289),(331,609138438975003871658649239729),(333,38388006895667805359087654),(343,616564564178873184387695190041),(344,220455974060076),(351,886454532439467932373360123908),(353,405366852517666837),(355,123709488013469),(356,127008962420909),(357,604186981049308247016756093096),(359,9445795929614452318384),(366,135254830145734),(369,9445872513896452366510),(371,9335174033409237024953),(374,139103590686889),(377,77380661420849018577494191),(383,140204444549345),(384,16980574295),(388,27203819665191654117556273),(390,5030513005693466192156705556693137),(391,8523265057399156080809),(394,38388006981259840396443708),(395,85772108046369),(398,9187519006129992007815),(401,14765432979),(403,106115355779217),(406,1365185175439622160390),(416,257522661258232982507327135769),(425,134705074331846),(426,1387141674136010772),(429,287228688692211925017509961747),(430,10268876852),(431,106115557138606),(435,136904768167990),(440,846777897163456660),(445,9187347844052901175449),(448,5111771392894879038909064716451988),(450,767611684168060962188527058950),(454,287228385538451353318900047892),(458,855785096552431766),(462,1720444885033271358),(464,74356059173770395689255078),(488,314473646274736963220564008998),(489,124825870961233410323308582),(490,8301904129064598503583),(494,76473634987712128990503090),(495,255035295425001063863829135382),(496,14020097521897922011165),(497,8560329705974398378119),(498,1153058409375260853),(499,7674552683927042113669),(500,15385147558008749203492),(503,12953534641),(505,9445872513347166314664),(506,11363757363134139375652),(510,11806208965891655467037),(513,1153058405080047668),(521,9445872510600199127197),(524,84628054184645643940839441),(526,119860794851527),(529,1153060607593193645),(532,7121271975399778410649),(538,1751935993403244575),(543,74357940935341589365407891),(546,140754199961781),(551,106115691282591),(552,140200686117036),(556,309511608144956658305802051592),(559,105015642783903),(561,1153060609405583580),(565,9408965504507206557855),(567,314474552489441284032781615133),(569,1148554810553540792),(570,1144019320927789214),(577,314474552378630200908149293088),(578,11806488200064608370720),(590,9187347847901393363104),(597,120960037585029),(604,609133602644441514852582883474),(605,139103321989273),(607,999917328669073543),(612,1139536065151516876),(613,79169199677481),(614,224306412503116),(621,12986944728738331992096),(624,12080586856),(625,703177750449056501326776868884),(628,9445746393866707402911),(629,140754468610253),(634,117657945710681),(635,9076901592632542290126),(638,1022632168259496368033604354070),(640,7261974179028521453763783190454304),(641,1062977069368344687),(642,255046175499114172394724597782),(647,1153061706769506511),(653,999917328870596761),(654,136901614051380),(656,93696436884977388666396697),(657,122060220588179),(662,9445746396615486472337),(668,12617996333166656430099),(669,6715326495144419672197),(673,1108009218089869447),(675,136353803870233),(678,14765555860),(682,140754468380829),(686,140202430685341),(687,572005537026596895),(688,869295345141883030),(690,1139547610023649437),(691,314474553190408538990240464925),(694,122060220711062),(697,1148554809277931677),(707,126035128804232467466305562),(710,9003051565392896573645),(714,74356280566225577106915463),(715,9408947493956987871391),(716,628949711360505988119847649435),(726,4021822604766240948252),(727,11363649242107862130708),(729,139103322218702),(730,123709890871453),(739,38387896201692564555038751),(743,1153060606586618013),(747,42207532655818064186526380050776989832),(751,14093884496543895789647),(756,6267579042081556650615579479605292),(759,1035946124077375622),(776,11806353092076122742801),(779,7084252354570109820981),(780,28413003779743065273737235),(782,1153045214430617760),(785,609135717452879030319060426902),(792,1711436585126035516),(797,9445746396615620960409),(805,631423777976537835182761803954),(807,257522057164172478927826354196),(808,1607818055877165076),(809,1139547610292166844),(815,1062977070777794724),(817,1153060607593291949),(818,314463369556620892705504043028),(822,1906764406486521671394827677384724),(823,9408884439714182652111),(824,1121496924677243037),(825,13208422760010325221414),(826,83571004612695),(827,631425289318279795305770369239),(828,576945045818252768327840891033),(829,136904768676024),(830,16980295801),(833,1071984270166769830),(835,140204444524728),(842,93091900341310668878880793),(843,1153060608667254963),(844,103366958029716727928135687),(860,122060220588185),(865,10330573015638421454853),(867,314474552304843223513463783446),(868,1121527164602982598),(874,6789226061979496546436),(883,6789122479188066156560),(884,6641530511650326749316),(886,140203236565127),(893,1031448024357421262),(894,232759326963709246562770296852),(906,36573843430019112808931369),(907,1013416031312650393),(908,1130504673687797908),(912,140203236532443),(915,8080520668986331078804),(962,13758783636),(964,1139547611433074784),(966,11437553318590417354790),(971,140754200363192),(972,1044961019980849285),(977,7932969247588931018888),(979,8191322755906690662532),(988,1035927981531652233),(991,604170356437490926630367404093),(992,517282369375246291453433196700075773362208),(993,136905708339384),(997,1445725307562344510),(1000,1153060608667254972),(1002,12618009843414641926169),(1004,6235688629024300711952),(1006,765085332285368784425711026229),(1008,869298094323679385),(1009,1013428127618293917),(1017,1153061708313116862),(1018,1107986125795090585),(1022,140204712927451),(1023,4685909879623765975069),(1032,1121523316177797284),(1041,4686035998006323879967),(1042,11437553313091718209561),(1043,216055242866692),(1044,218254266122244),(1045,1860020734655873062),(1046,213858904293420),(1047,222652312633348),(1048,3318039),(1049,5192905994554511962463921920802969),(1050,5829873724570430832665),(1051,1121531562716209305),(1052,2576121064631553076641315351355433),(1053,3449175),(1054,3547445),(1055,240188780625143531241661005846),(1056,864795044384989340),(1058,9445872507300859060397),(1059,1031427681043259561),(1060,1139544860908855470),(1061,2576106206630961520325820693028881),(1062,3547409),(1063,1139537162514931817),(1064,127008492937366),(1065,869295893689606294),(1066,3514653),(1069,3449113),(1070,1153045214363123871),(1071,3514649),(1072,3547417),(1073,1040457422433755271),(1074,3219739),(1076,3416349),(1077,1153060609606779068),(1078,1026920778719494198),(1081,3514655),(1082,3547423),(1083,3568538478916780639625292796439160483553099782),(1084,1031424932129742981),(1085,19647258425752038611853334),(1086,3186983),(1091,11806208974137992618001),(1092,3481897),(1093,3547433),(1094,216057927548972),(1095,124826092160020613624643610),(1096,217707194990636),(1097,126035017979635242799349786),(1098,222105241501740),(1099,4095636594410358423596),(1100,100617462030469),(1104,86867257270295),(1105,38385793119740276106379296),(1108,2140029502323630850052),(1109,136904298405940),(1114,3547447),(1115,216060075294796),(1116,1720497661725876334),(1117,222657145061452),(1118,84628386433217748785111057),(1123,3547457),(1124,950360688592978068),(1127,3318085),(1129,140203236565158),(1130,2576175539736011340464121482543136),(1131,1098998169940377748),(1132,124809335308436),(1133,3252569),(1134,869298094323531929),(1135,217709342736460),(1136,8523265057949247438998),(1137,17181941979),(1138,1148554809681100897),(1139,633902378211985201893505482950),(1140,68916667739741308687400985),(1141,73753035317191154129739940),(1143,7139722654131183038780347779768352),(1144,136905574113505),(1145,3514711),(1149,1148541614467727495),(1150,9076870068535266394247),(1151,8458398706495535807934369781587988),(1152,74356870835014338048475289),(1153,9371954918371362455710),(1154,136904567169207),(1155,139103724937380),(1158,3514721),(1159,9187505484883266052228),(1161,3984960646211910934569),(1162,3416421),(1163,3449189),(1164,3481957),(1165,2576140873485865556092630396928030),(1167,31133566412661804285370376),(1169,140752589611168),(1170,3481959),(1172,828750302635253896),(1173,126034354072493372836585513),(1174,633902377621617324592161013894),(1176,126457864577158),(1177,1134992872366907445),(1179,11437445230550093045801),(1180,125352446599209),(1182,14499433610549794291756),(1183,828750302635278469),(1184,7121289988698641997972),(1185,6247269378149671555078905619709958),(1186,11437373174605322534943),(1187,1153060607928795284),(1188,609140250887782074883392061588),(1189,115464222261428487545389103),(1191,15790975927630359339028),(1192,93393320049403090404974596),(1196,3137845),(1197,4686035992508094652447),(1206,123708212748441),(1209,11400231966485950660616),(1212,1153045214363574432),(1214,1032473428561901739074327486470),(1215,9076834035889151336582),(1219,314474553190408538990710325280),(1226,1148554810553573601),(1232,1013428126947205273),(1244,77380587606841232719577276),(1255,1012719580189832881592311422996),(1256,84628054184646193965113349),(1262,1148557008838598839),(1263,37781330218940160975044630),(1265,125908510998661),(1266,250083535267882063511752671273),(1267,287221736446443472858439196697),(1269,77378373745327715944538272),(1270,11363649245956488470569),(1271,3925366737142203519918128264212097813761589280),(1272,1099003663337177220),(1273,250090184470570409514183761951),(1274,828746454008922145),(1275,136905708314817),(1280,9408852908469007163545),(1289,38388006850631808145678353),(1291,123709823656081),(1303,42208120924935010239861917906332008598),(1320,11806208974138932191261),(1321,465523393725906136170621633382547324256300),(1322,1031449124137525401),(1323,11437274089915827929119),(1324,9445804950009323200717),(1325,93695551328666361425813529),(1326,846777897163571353),(1327,139104060448956),(1328,14093884496544365289527),(1329,3383639),(1330,3383607),(1331,1265545583842869270),(1332,14093884498192760234015),(1333,3416445),(1334,2535588435190149223542019976560672),(1335,309521885785522518650746675232),(1336,1071984270166614182),(1337,1121516718168203417),(1338,9445872502354197823694),(1339,1022608598670229528097451335705),(1340,37782658519626953905217568),(1341,13023973324872827199510),(1342,75264229399608302966841492),(1343,123710025072799),(1344,12617996333166656643094),(1345,7674624745370176069774),(1346,1153060608667254932),(1347,1396149973036736534),(1348,126035128835757662777286697),(1349,1148557009912430812),(1350,1153060609539743969),(1351,1148541614467260563),(1352,140202162249881),(1353,6789122481387425824901),(1354,3383679),(1355,2576175539736011340463570250334263),(1356,314474553190408551085338230815),(1357,87421443301508),(1358,134702322122872),(1359,2353009604511107419697400464482323),(1360,7121271962204766388360),(1361,1153061706232332447),(1362,120960373399705),(1363,9150310206077084893214),(1364,8301823051074750234764),(1365,1153058410180575358),(1366,8458527442281703817503829112725540),(1367,1148557009576755388),(1368,240188780772721991280060792854),(1369,314473646274705433077383626784),(1370,139104932921559),(1371,140754200477928),(1372,1040457422702567571),(1373,1099006416277250196),(1374,9445881510652762488991),(1375,14765301893),(1376,189671796228172),(1377,2548021),(1379,8264852992934283845665),(1380,1121522216464916676),(1381,240188780772721979183956623392),(1382,84628054238694337497210885),(1383,1139547610023649464),(1384,9076811512392851906713),(1385,119860794851473),(1386,14631444625),(1387,14093884496543291547703),(1388,11437526309637506654246),(1389,3137857),(1390,1108005919286091926),(1391,869283249036443676),(1392,2629943),(1393,84122639171612),(1394,1819489987679658030),(1395,37781330218939061262123040),(1396,9187541525778134745284),(1397,134154848600212),(1398,1116976830227611700),(1399,74356059178275094559817878),(1400,3320765255823988736044),(1401,1906764406486521671394827945844758),(1402,1153058410180829368),(1403,140754200363094),(1404,1153045214564769952),(1405,103366442524819),(1406,9187586568371679191221),(1407,864796144030818462),(1408,1153060607593193646),(1409,8121000024),(1410,77078097834466849771413710),(1411,9445872513898734166197),(1412,77380661164109754017243289),(1413,136903963369620),(1414,9408668240540568223894),(1415,9445881522749001547998),(1416,855784545856987271),(1417,77078282130749906077515828),(1418,126455112474729),(1419,633902075611559374769184178350),(1420,8560329705974398599375),(1421,140754200223928),(1422,314474552489432272435614580767),(1423,8120893493),(1424,16979828883),(1425,14832746653),(1426,860288146155643045),(1427,3416373),(1428,1153060607593390268),(1429,604183957185039030378697138326),(1430,140200551833772),(1432,1040455223410835663),(1433,136354474958935),(1434,1153060607592603709),(1435,1013396238090027144),(1436,31133566403653505653219348),(1437,140752589529248),(1438,3383655),(1439,8560329707622524969126),(1440,7932969247039242313863),(1441,1139534415481462938),(1442,63473212974271282773984560858452705324),(1444,1148554810553278648),(1445,9371806280889343991966),(1446,1144045712428294318),(1447,77380550686333686760734917),(1448,2941239),(1449,125352446533719),(1450,1013431975908974737),(1451,1148524020133863584),(1452,1842001386330562566),(1453,1108009218089869462),(1454,1121520017173348559),(1455,703187724824897537175839735820),(1456,7932928714644005372054),(1457,100615582834820),(1458,103367622126017478889357334),(1459,8449613206687204286623),(1460,127007486173270),(1461,3121461),(1462,37781330218940160975093792),(1463,11806488200064071442464),(1465,125908846542981),(1466,945889557857517472536567668761),(1467,115154464449364470780436548),(1468,11400650854583918886972),(1469,309521886338902304169849552916),(1470,10000318516),(1471,314466088827936701284025155613),(1472,17249017980),(1473,10268876934),(1474,101167217844371),(1475,1098998719695790228),(1476,1121498015665127448),(1477,1121531562716307609),(1478,1153052362061488304),(1479,113260906135695),(1480,287221736446443471758726299680),(1482,6567757048903082606739),(1483,8707908163813708087502),(1484,2576175539735826751410799137669158),(1485,309521886338902304169849667620),(1486,1153061707440578720),(1487,136904097628375),(1488,134154512015381),(1489,711652310518341665),(1490,4095636601008770613294),(1491,15301812312),(1493,3137847),(1494,38387896201690914952200230),(1495,31133160660864922755940356),(1496,9003024519052026650772),(1497,139100905971886),(1498,100615985537171),(1499,3651220004337564696208417439096887),(1500,2535603292888472296343975930331168),(1501,11363716799950899028004),(1502,107598936367221066481573924),(1503,103367843486943064869191750),(1504,1396149973036736550),(1505,314473645795076575262272897056),(1506,73752039044367095598088327),(1507,139644487065687),(1508,2810167),(1509,9408884439714115485872),(1510,11437553318590417379366),(1511,77378373754333815486283921),(1512,8052809885671290920916848430227474),(1513,14020097521899197399100),(1514,1108003719121936531),(1516,240188780772721979184090939424),(1517,37783433390982034291671069),(1518,309521885637935051961304080413),(1519,287221736446443471758726266900),(1520,77380034150470326601253037),(1521,1153052362061512877),(1522,1135030266232430748),(1523,73752223318122806643499060),(1524,77078282337941882249027756),(1525,7674633752569565028488),(1527,309521886338974364513270726688),(1528,125909182554260),(1529,9445746397715266896032),(1532,136904768413849),(1533,1153058410180968679),(1534,1121522765952377038),(1535,140752589160607),(1536,136904298455193),(1537,77380550686333686760472748),(1538,67102135271649454511538321),(1539,84628386437713650757320721),(1540,74357940935341591244529842),(1541,14130777965446639697951),(1542,9224480056518695641235),(1543,1616826354777866278),(1544,74355948497810652302508182),(1545,126459139006569),(1546,9002857885867559002276),(1547,16711999713),(1548,114861087508177387602452557),(1549,140754200477880),(1550,103915996954781),(1551,141303955308668),(1552,1126021967331451037),(1553,314474553190408538990575878175),(1554,2531609),(1555,1144014365272825887),(1556,9002839869819446468756),(1557,15237582613718174720022),(1558,9445602261634589638672),(1559,1108009218089869510),(1560,140754200363223),(1561,77380587552798587014054061),(1563,864776896871931929),(1564,1153045214430175377),(1565,38385793119740276307787798),(1567,106390084249006641569308697),(1568,139101174472756),(1569,106115557081140),(1571,2629913),(1572,217896187293743957622208512008),(1573,4219253766397522424581977686638737),(1575,819741999438700567),(1576,2576106208444534829790038247866390),(1577,134154512211989),(1578,126035128903311657187844116),(1579,139103053660364),(1580,77380661308245835431665824),(1581,314474552304843223513463832608),(1582,124524045330201274516955168),(1583,609138741132487128346504085672),(1584,29319845718411576177057817),(1585,1044961022799282309),(1586,37783433323410446352719904),(1587,139102315061401),(1588,810733705035423879),(1589,16980574422),(1590,604183655691426852676777992324),(1591,963857191877664901),(1592,1121531562716111001),(1593,1121520016703365301),(1594,13171538285660035973180),(1595,17114800359),(1596,118210789040275),(1597,118209782145156),(1598,77077322904563873509220500),(1599,79167588868105),(1600,106115557081245),(1602,9076694401758298259591),(1603,7748194942240954539450896461865004),(1604,9224480049372071608498),(1605,11437373174605322559519),(1606,100617461989529),(1608,9445602264933327036576),(1609,127008022913159),(1611,1148524018590228532),(1612,9445746393866908729503),(1613,1153045214095073440),(1614,13154549853),(1615,1121531562514907305),(1616,136904701681848),(1617,16711688345),(1618,609136625549358428175966994566),(1619,9002857885867424759941),(1620,9445602263833815474336),(1621,8523251547150365376687),(1622,68727597760600),(1623,9076843046386135253078),(1624,9408961001457939103841),(1626,846777897163235461),(1627,126451958226985),(1628,1153060609606852796),(1629,9076843046387410083975),(1630,115461875736729),(1631,77380661164109754017226905),(1632,77680605177702377904586888),(1633,1022418282630906004),(1634,118210654806169),(1635,93091900341310668878880788),(1636,8523224525002509566087),(1637,1153027619761332384),(1638,314474552489409746190603722784),(1639,314474552378733797443608436758),(1640,314474553190408551085539557407),(1641,1135012671898640540),(1642,314474552489414261885865746457),(1643,12483698833),(1645,9076626847213997645974),(1646,886396201694690895436865437737),(1647,963870386419851397),(1648,77379554359465331444252831),(1649,9408979023550479794357),(1651,1135011022027219100),(1652,1153058409308528824),(1653,1098993768068096133),(1654,1112490273768939653),(1655,7748474768760792842387),(1656,1720444885033402430),(1657,14093884498192089227295),(1658,1153061707239055532),(1659,9298194926832661831741),(1660,138548934615101),(1662,1148544913942167758),(1663,127008492937414),(1664,7896021713497137275014),(1665,14093884498192089202719),(1666,11437373174605322436639),(1667,140202833797270),(1668,1148555359436914881),(1669,138553766912117),(1670,1153045214564942031),(1671,140202833838287),(1672,123708816654469),(1673,100066161860671),(1674,136904097587398),(1675,287228385649131817761157406740),(1676,66528238903321),(1677,1153060608666992797),(1678,1144037465621373086),(1679,140204712845519),(1680,1148539965200146604),(1681,11363649242107862032389),(1682,1040449725516660871),(1683,9445881522749001416894),(1684,968375087236694163),(1685,11437260579116945760281),(1687,13208364209366676987945),(1688,9408654724793481027741),(1689,7932901679850289528979),(1690,968373436358566035),(1691,1396163717401862163),(1692,1396149973036507155),(1693,8781681617761436278953),(1694,108313439338637),(1696,1098999269451800733),(1697,123709890969806),(1698,1819515276245696551),(1699,108202698242201285109932073),(1700,108202698242202934377373737),(1701,1040453574142902404),(1702,1720444885033402462),(1703,120960373399685),(1704,122609976574111),(1705,1823973793681547270),(1706,123708817023136),(1708,134155184259093),(1710,8117513251718782230676),(1711,968387732626989206),(1712,38388006895679900658098201),(1713,8560158545545971155108),(1714,14020097521899533074492),(1715,5192928279894509737709811478691984),(1716,405368501919383568),(1718,342311506240749574),(1719,1139516820879220889),(1720,8301904129062719258757),(1721,1148544913472233662),(1722,123709488029855),(1723,1148539963723669685),(1724,1396146124343336982),(1725,127008962322565),(1727,66527433596953),(1728,69219120722229034256801932),(1729,17114833101),(1730,2454389457624683023001919437324308),(1732,107598678076773038438522948),(1733,77380661434359821083853020),(1734,1148557009710989532),(1735,96718751479049957876768785),(1736,97020982933966261701959712),(1737,12819341489),(1738,7748194933777994114737284432904236),(1739,8781690633207967834281),(1740,7895909108658213396501),(1741,309521886338924840862033125405),(1742,314474552489409746191140593681),(1743,122609975935006),(1744,28413003779731519931842579),(1745,108312969494662),(1746,11806479192865621934111),(1747,9335119979764321132676),(1748,178125984538633),(1749,14942047361034562379782),(1750,828761849185206425),(1751,10367538570177045381128),(1752,1441187618040832017),(1753,11437229051169768464409),(1754,76171329655755785660235924),(1755,1148557009711014095),(1756,9408974512256620175567),(1757,140754199961753),(1758,136904567431383),(1759,7637744768021773295756),(1760,9408979010358152175775),(1762,4021840617514677665836),(1763,1121523864993964185),(1764,7674633752569565028492),(1765,1819489987478298665),(1766,8301967182756440096913),(1767,140204712566957),(1768,4990062093292194452270971035762856),(1769,140754200461543),(1770,828750302635163781),(1771,127008962437172),(1772,19647184611749197334495236),(1773,1148553159809441964),(1774,1121531562716307637),(1776,13208332683068297371689),(1777,14020088509750731038780),(1778,314463368375831114154378469384),(1779,38388006850631809420746777),(1781,38388006895662306659917849),(1782,140204444549335),(1783,1099003667498041476),(1784,15302303891),(1785,828761849185288349),(1786,314474553190408538990576066592),(1787,1121520017038639249),(1788,140204444647656),(1789,314473646274561299195126587417),(1791,7895918079571503816727),(1792,38387896215218208723443743),(1793,136345952133145),(1794,1121530463137472681),(1795,130307430326404),(1796,13208337187768711651407),(1797,1153060606586363965),(1798,92918531629193),(1799,8412530541509596594201),(1800,7674638256168252850309),(1801,8560320695473521459333),(1802,9076667382909313130665),(1803,93997782959210404992327709),(1804,140204444541154),(1805,14020088513050138124341),(1806,120960306487444),(1807,15101305038),(1808,14966907031),(1809,136903292125332),(1810,7932955736241568268423),(1811,9335178535360133865692),(1812,139103322013844),(1813,1153060609606852828),(1814,1139516820946346144),(1815,7932969247039242313876),(1817,1044961022799061125),(1818,74355727132375417971966087),(1819,287221736446443472858439221268),(1820,1121530462735098025),(1821,66527433523253),(1822,2109588495873503591856173706559505),(1823,38388006895680449608409117),(1824,38388006895683748747452445),(1826,6789217058628868120709),(1828,689131017068421252),(1829,1121531563521925304),(1830,139104933036216),(1831,84931724737819969954897952),(1832,9076834030390988685446),(1833,1148524020201070752),(1834,547198817283647986721762836502),(1835,1153058410180567209),(1836,828750302635262087),(1837,20771540433842114880613154476613959702),(1838,9445602264932320280729),(1839,604183654732200676539210301572),(1840,62870636653085369849487496),(1841,9445881518898898518175),(1842,123709756448921),(1843,1153058410180960440),(1844,9187550532977523703905),(1845,1099008066954502308),(1846,37781330218942360132517910),(1847,1121526065091354820),(1848,100615985488004),(1849,135254360244374),(1850,136904567087273),(1852,1121527164602982497),(1853,96718751479049958212427805),(1854,32245796141091119198123658984402544200280803975200),(1855,134155184300228),(1856,129757876101284),(1858,1153060608667295932),(1859,106390084249003342497554457),(1860,1040449725516685447),(1861,9224493560170953719986),(1863,134155184259205),(1864,136903963328645),(1865,314474552489265612859512143894),(1867,73751743860435318383739014),(1869,84628386437726844896854036),(1871,1153061707239112879),(1872,240188176162233725023968010262),(1873,1153061709118496990),(1874,5903647236803349586053),(1875,9445881514501254799550),(1876,1153061707440578750),(1877,114852638899398225093468189),(1879,7121271962204766388372),(1882,314466089676631050460145819670),(1883,83572547723273),(1884,1153061706232479903),(1885,1139548160517439645),(1886,139103322128532),(1889,1108003719927685270),(1890,136904097587350),(1891,604186074354943536044875022504),(1895,134154513129620),(1896,1148544913002610895),(1897,1148554808607236246),(1898,19647332235249081641074710),(1900,14093884498192558989367),(1901,140754200355045),(1902,11437553313092724842521),(1904,1108007568553951367),(1905,136904097587335),(1907,1121530463204942039),(1908,1139538264443338916),(1909,1108003719927357575),(1911,1153045214430625887),(1912,139104127328388),(1913,115457101809195093984813111),(1914,11363757332347545362452),(1917,139102650605721),(1919,8560158537849188327559),(1920,1153061707239252158),(1921,122060220211335),(1923,11806208975238779346969),(1925,11806488200064943775769),(1927,968373436022988947),(1928,66527232196649),(1930,633895424932924320242417828000),(1931,9445804952206936891567),(1932,11806488200064943972400),(1934,1153061706366836926),(1935,9076798001593969688708),(1937,9445746397715199697049),(1938,11437553318590417379350),(1939,1108007568822427783),(1942,1121517267924000921),(1943,7563957791726800871560),(1946,1117020816129425449),(1947,11806353092076257116189),(1948,9445881511201579065520),(1950,74357424408490929508958342),(1951,11437553330685045162015),(1953,139102986625172),(1954,120960708944025),(1955,1121523865933504665),(1957,1139536614907412668),(1958,7932955736241568268438),(1961,9408708772936409096342),(1964,968375085223272584),(1965,887310291930628229),(1967,68727597703255),(1969,8449437548707872800916),(1970,8121024565),(1972,11806479192865823432736),(1974,9408654726441876037777),(1975,1121522215726538905),(1976,136904768757944),(1978,8523251547150365376678),(1979,9408911461862038323398),(1980,2576175538225075449395465706487852),(1981,711647912471830561),(1982,1396180210076278806),(1988,8301827550826086908040),(1990,1139534415212748953),(1991,9002961468658854166676),(1992,455616342612931225477283119236),(1996,1153058408234393753),(1998,9408961009155393257656),(2001,77379554359468630516039833),(2002,1153058410314768537),(2003,1121523862712123545),(2004,14093884498193632993367),(2005,8389599320),(2008,4990064567963310287404147288637574),(2010,66528238903383),(2011,16711999672),(2012,139103322169540),(2013,1139548159779184797),(2015,8781695141208259084471),(2019,1153060607593250989),(2020,1139538264174731440),(2021,1153045214564720785),(2022,139103322169492),(2024,1031448023820116116),(2025,77680605182215324253298838),(2029,13134545706772720951337),(2030,178128199131140),(2031,8265145769249180598430),(2032,92919001399433),(2036,1396163716931960851),(2037,8301904129062719357064),(2039,1144031963700273247),(2040,725163654659670032),(2042,139104932782264),(2043,139103322169477),(2044,8121024613),(2045,66526963474457),(2046,1112492474403037348),(2047,38387859353256356462649382),(2048,126457663250599),(2050,1121530463204860088),(2051,9003038049645675249796),(2052,106390158035981836896362576),(2055,314474552378733797443809763353),(2056,6789122479188201316487),(2058,11363649245956354228265),(2062,1842020078028251140),(2063,8389599336),(2064,96718677692073663508422681),(2066,30829748429675369062522886),(2067,1819524072808636460),(2068,125908846616709),(2070,828746454143139973),(2072,55617340012335922936791142),(2073,93091014645392451370721300),(2074,9408708772937214402710),(2076,106115691372716),(2081,7121267459154894831764),(2082,1153061709118496958),(2083,824242854582960260),(2085,1099008066954502340),(2086,1819489987813892140),(2087,8301863596116719902868),(2090,77380661420849020725223623),(2091,107598678076772488547999780),(2092,6198808639032118452264),(2093,6789163015433339699345),(2094,84628054391823321830498329),(2097,140202699489439),(2099,11363649248705133297709),(2100,1040432130579177619),(2107,1013432526336262303),(2108,93091568245876895357747245),(2111,628947897897719350262158770324),(2112,716158662817661060),(2114,9076843046387410395302),(2120,136904298660009),(2121,79169199546393),(2122,1873531533537984534),(2123,139104932921528),(2124,14093884496541143916583),(2125,1148554810553598177),(2127,589388335341406211309560119138526701961222),(2129,74356280539203979342659716),(2130,123709689569484),(2132,136904298537113),(2136,70126220757663846895968406),(2137,123709689569486),(2138,15101280465),(2140,53198602834803988945272968),(2141,9445881522749001294014),(2145,9076901597031260020934),(2149,1139542112867983549),(2152,122113314269277611589181472),(2158,520009945263176616334979436204861916807200),(2159,139104127500494),(2160,1148557005885464733),(2161,9445795942808659026095),(2162,2576153250165031468994611160285204),(2163,38386863053417298511839264),(2164,139104932864184),(2166,8264843959344669401113),(2168,15237582629113283747895),(2171,1153058410180567193),(2173,9187302795410767290504),(2175,84628054391816724827807751),(2180,9445777915215942647983),(2183,8437739917780722073242583626604582),(2184,1130507972356915350),(2185,9335151509363719110844),(2188,702645111263600673),(2189,125355600846953),(2193,1022421581367271574),(2197,1139537711398584407),(2198,16980582631),(2201,16980353230),(2206,66526963753013),(2209,2576153250165031459983562205552660),(2210,981896879624298639),(2212,139103321825437),(2215,66526292385817),(2217,125358352932996),(2218,9445881522746249633949),(2219,96725429056282854917668884),(2220,1400689311288639550),(2221,123151275712537),(2224,125908712800453),(2227,1008928926440464542),(2229,68916446482411162749247630),(2230,62870046294216368882516103),(2231,16980385952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728311 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33c0cb810112e5 0x88c4d389bf1d6e 0xce40e9821b041e 0x7b66fc8a2683bb) (w 0x65c44f8a651dba 0x22f457b41978672 0x288412c8db28583 0x299476e8a270506)) (q (w 0x85c4b882c110ae 0xce440d8197134e 0x1db450d41978eae 0x3adc22c85790f1e) (w 0x80410589a712e2 0x77450e8197137e 0xce4099807b0eae 0x206c07e83ad13f6))) (q (q (w 0x328c02980a313aa 0x3f63aa81e080f7 0xabc0998291144d 0x5b450d876d01fa) (w 0x1d5405189d508ee 0x286a07ec07b144a 0xeb44828b1b0062 0x1ec51280fd13f6)) (q (w 0x328c4c6881b0146 0x2ac438e8bc280f7 0x212c50e40a38bb6 0x3f64df8c2d041e) (w 0x379450e82231d6d 0x3f60e980fd1bd6 0x1f414580130295 0x1b4444885f10e6)))) (q (q (q (w 0x3cfc88788b11166 0x25c475b85eb0896 0x83c11189a7137e 0x3f42bc8a1d0436) (w 0x96451286410e9e 0x4244ea83f3143e 0x27ec34586ad0d4e 0x74c4c684450f2e)) (q (w 0x206c3ad8e671442 0xee440d8aab0772 0x14c03d89e90eb6 0x2c6c50d40539946) (w 0x27a402983b91036 0xce4282405380f6 0x86c2e0863880f7 0x1d9c74b8aea80fb))) (q (q (w 0x1c4c8ac8f7c81fb 0x40468c844b0bc2 0x72c28c81c68267 0x65e27986cc82db) (w 0x77601d80390729 0x114c1f786c5162d 0x786267844d2072 0x2892100cd7713d1)) (q (w 0x19d402a820b9f56 0x3554141c221042f 0xa0c50d42919436 0x85e10b8a1a8507) (w 0x1cd46768ec7200d 0xc1c05042af8e52 0x1744ea894300fe 0x12c06280dd0016))))) (q (q (q (q (w 0x44449f81692086 0x147c0eb808101f6 0x213461c863f12e2 0x16742d58875107a) (w 0x17ac1ce8a9912c6 0x115c15d89bf144e 0x1d24218903908aa 0x332c4f48055144a)) (q (w 0x32a41f58717134e 0x3a3a03fc81f0756 0x2bbc5b18e212186 0x1c0c29f82af1066) (w 0x18e426a86f90e0a 0x32a4673863b0c7e 0x397466580550e2e 0x207c1d584a10652))) (q (q (w 0x2c547df89388103 0x145c28887810d16 0x20470f85250c7a 0x85c03f8e5d13aa) (w 0x207c50d82910506 0x1fe02a8a250e92 0xc3c040d11b0f01 0x1d8c2cd8181056a)) (q (w 0x2c747872b0e62 0x13544bf85f10a46 0x15451287491c3e 0x14f43bd822d1aea) (w 0x44658a87808143 0x1a2c7b241818e92 0xcbc44c870f13d2 0xb7400585130302)))) (q (q (q (w 0x14942fb8b310a46 0x154512822d0142 0x248c10d853d0ef6 0x385427040a1903e) (w 0xea40f08c130936 0x9b402b41e1865e 0xcbc0f0826f0d46 0x17e4040877b0752)) (q (w 0x14ac2de86fb0c6a 0x88c05084cf09a2 0x1fc29e89230442 0x1545128749103e) (w 0x1fe717829480af 0x28608e80dd2085 0xa5403f8b411705 0x28747168a251f56))) (q (q (w 0x28920f0c3ab00ae 0x10c42448e41050a 0x33241ca873f0e62 0x2d8c00588e104ee) (w 0x178410989a70756 0x59a10bc207137e 0x31ac29e812b19d6 0x2baa116c0ed0ebe)) (q (w 0x4ac1cc8f5b0e62 0x38fc72082950862 0x1784076822d144a 0x85c13b8fd2845b) (w 0xeac1168b630016 0x269c10389bf0ef2 0x19e414a42178426 0x1a2c71d873d0e7e)))))) (q (q (q (q (q (w 0x1b6405c8d970fde 0x289c22b88091ae6 0x2e63bc83ab042e 0x1f841af84891955) (w 0x289210bc3ab0686 0x10c46358fef1c82 0x40d41cc8f59144e 0xd2c08e906900d2)) (q (w 0x27a405c80070012 0x84c10e89a7042e 0x14c3bc81e1040e 0x2e61d58057143a) (w 0x14f40958a2f0d71 0x1d7c63588490ef6 0x289c2f08e41144a 0x2874218845708a6))) (q (q (w 0x84c4d38207137e 0x2c588811083c3 0x8b45b183990696 0x269c10389bf0756) (w 0x2892088c74d0426 0x1dec63582951c7e 0x269c10389bf0222 0x3ec31141118426)) (q (w 0x1c7458a8c131d42 0xa542ee8bdd1c76 0x3d4a10bc5a91436 0x14f409585ef1dd6) (w 0x85c512422d8eea 0x289c3ba822d18d6 0xeac50e81e10222 0x84c4d38207137e)))) (q (q (q (w 0x21e43578c028223 0xd0c1cc8c5f16c6 0x1dec14a8cac83c3 0x125c244849503c2) (w 0x1f8458a8c29144a 0xd0c14987671ade 0x287408889e906ba 0x2c5465641118756)) (q (w 0x27a41ae829300fe 0xeac7168a25143a 0x38b40c08a2483c3 0x15c1d580530222) (w 0x2d8c59541818172 0x269c074840b1c26 0x1d8c1d5859d0b52 0x2b40768078842f))) (q (q (w 0x7c401f87d900ca 0xf6c4d3816d038e 0x158459589bf1902 0x34ec07d81ad0d7a) (w 0x19a428f8b650e16 0x3ea41ce90090d9e 0x25545318a95121a 0x85c3de88d5129a)) (q (w 0x32b43458c130ec6 0x17bc50d82950bb6 0xdf424c8b1107d6 0x1e7419787491442) (w 0x38b45128b57144e 0xe4c429403f8756 0x1a2c609823f1ac6 0x269c074807f0efe))))) (q (q (q (q (w 0x11544df85e11c82 0x289c01f84312072 0x1d240f0818116ae 0x2e40888e2d144a) (w 0x15c50e80530756 0x1e617189e8807f 0x27a450f81d1109d 0x15f458f87871606)) (q (w 0x263203fca1d131a 0x2e650e80ad9ff6 0x10146b282c506a9 0x5b62be8faa8223) (w 0x6b650e8181931a 0x287403f816d1449 0xfe01f898d00ae 0x1fe1918abf0015))) (q (q (w 0x28aa0b6c5771959 0x3147a141c7805a 0x85e2d28f7883c3 0x20f441d818506ad) (w 0x1d447d4896312be 0x2dbc57290d0830b 0x9be21f84d4845b 0x3ea44c788b9025d)) (q (w 0x260c1fd83e912ba 0x17a41aa42779046 0x153c1f180c5131e 0x2e5c5da853f1b46) (w 0x9dc2ce85a91302 0x1d444cd88231306 0x8a40e889e907f6 0x9de321865d004e)))) (q (q (q (w 0x1eec31484f91b89 0x167c2d28a6b121a 0x61446a895d12c2 0x1d442bc8fa90bb6) (w 0x164c3da42838f3a 0xd2c2a28e8b0ade 0x286c1f18c7b1b46 0x9dc0fc8a270506)) (q (w 0x8a401382b50576 0x1bbc574865d1d8e 0xfec73a8f471db6 0x1dac70c86db144a) (w 0x7444f487570c8e 0x1a743218e690d9e 0x241450589fb225a 0xe442b841d193f6))) (q (q (w 0xa0e40788e284ef 0xa163d9858b1d15 0x7443ab88f11439 0xa4629c8bd083a3) (w 0x2ab209ac1351a49 0x2a22157c231164e 0x2c2a160c2af0b3a 0xa44f442c58b9a)) (q (w 0xb8e3ff89a685b3 0x2ada0f8c1f108dd 0xc3e35083079032 0x2872194c1df2285) (w 0x1a843b58307860e 0xdb673e88ee86bf 0xd7c3b580c104ed 0x44ac50d40c193f6))))))) (q (q (q (q (q (q (w 0x257486e4277944a 0x12d4417437f9216 0xd5444a8af101a2 0x167c1bf8b2707ea) (w 0x2ee46328ccd14de 0x1d441fd81f9153e 0x27a411885db0f3a 0x225c392836c8723)) (q (w 0xdfc59383f5202a 0xe440c28c6514de 0x2ee42cf8ccd0462 0x1d443ce83fb03f2) (w 0x374a1b6c5db13d2 0x2c8c747437f8eb2 0x1b6c25e86828723 0xdfc40d8a0a8753))) (q (q (w 0x2c37a8072875b 0xd2c53889710b3a 0x255c7a6888717a6 0x2c9c41e84311182) (w 0x1b14062835521ca 0x3b1426a88d70ba6 0x26fc09b90b115ba 0x32bc41183fb0462)) (q (w 0x30464989e913aa 0x1d6433d83a70762 0x286c0fc874f0a7a 0x7443b5898d143e) (w 0xdfc4fd835f0d42 0xecc7db4073875a 0x28944fd80730183 0xdfa039c37f101a)))) (q (q (q (w 0xbc4fd43c59702 0x27ec060898c805f 0xbc1b689d48183 0x287c06085790eb2) (w 0xd7c0e8866706a2 0xbe1e28073075a 0x27a43ad8afd13f5 0xbe350876b005e)) (q (w 0x1ce8108adb0739 0xdfc400802f144d 0x3063ad8afc805f 0x7463b586a11bb9) (w 0xde21b6c75b1c09 0x193a1bfc34701c6 0x39221d6c3390462 0x235a1e7c16301ca))) (q (q (w 0x1d6473f43d99662 0x135459184aa87b7 0xfd62198e6c87e7 0x11fc16fc2df0111) (w 0x1a043678a608817 0x2e644a68251152a 0x20ba20dc79d17a6 0x419c82681150026)) (q (w 0xe1c7f4835706b2 0xce445a883d1782 0x1dac638898c822b 0x29ac0db44338d4a) (w 0x106e2ce841a836f 0x264221fc81d156d 0x1dac350843f1716 0x111e60b8990887f))))) (q (q (q (q (w 0x289c21e8c17141d 0x1b94753444d805e 0x10fc63b844c88ab 0xa0619c8280889b) (w 0xab418289e50d6d 0x141c45d8ba5125e 0x3b643ed858309ca 0x255c4b18bd30f76)) (q (w 0xce43a882ad8502 0x1dac333883713d2 0x10cc4ec844d088e 0x10fc507879d005e) (w 0x11363508c77144e 0xfec22cc83713d1 0x111c3b586a1089a 0x10fe1e2843f141e))) (q (q (w 0xfec19c879d0559 0x161444742ad8ea2 0x111e2838897174a 0x10fa226cc77144d) (w 0x3f44f4443f982e 0x11760928d5e81fb 0x178422581db1785 0x122e0298a0a88df)) (q (w 0x124625e860b1a29 0x3eda24bc53f170d 0x1d444f48499877e 0x81402c449f931a) (w 0x12ae21e82ac80b3 0x1bdc16583bf19d1 0x3ec465d80850156 0x1d5c321869d1cf2)))) (q (q (q (w 0x10cc017837d0ed6 0x263450f8205087e 0xefe6ce844c8597 0x1dac32e86ef156d) (w 0x39e434e86430eae 0x2a5477944b5887e 0xfec1ab8a27113e 0xd3c4f4864b0672)) (q (w 0xdf43b582b5048e 0x190c3ab848b005e 0x8a4004843f1cf2 0xd3e41b824a856b) (w 0x10cc3b584b5056a 0x1dac1a742b58d3a 0x2e5a1a7c69d0866 0x1a74321834f0d96))) (q (q (w 0x20421a7c4d1099e 0x3ec415a834f11d6 0x10cc017837d0ed6 0x1a743218757131a) (w 0x3ec215ac43f1cf2 0x1a7473c82b5000a 0xbc1be876b0c86 0x25da1a7c43f0866)) (q (w 0xb2c1a789db077e 0xbc2458433093e 0x181c47242cb887e 0x197401382b4869f) (w 0x190c3ab86f11cde 0x287c21f8e790d3a 0x20da15ac49f0596 0xb2e34e898d0ed6)))))) (q (q (q (q (q (w 0x27a441182ad136d 0x3864513843d0596 0x10cc01786670c86 0xad450f848b087e) (w 0xad41658a28856b 0x38642558a268597 0xb2c4f4802f0cce 0xad44eb8a290c86)) (q (w 0x380215ac48b0866 0x8c457342cb8f3a 0x12644f48339077f 0x263421f843b03ce) (w 0x122c21989d7056a 0x143426a4499805e 0xd3c36c8b8d0e1e 0x289c181880111ca))) (q (q (w 0x10fc33382ad13ca 0x270421989d7056a 0xbc19c86a10932 0x289a1a7c48b07f6) (w 0xbc218843d1962 0x1266350848b087e 0x1a8424c834f08b1 0x386a1a7c98d0ed6)) (q (w 0x277a24fc74f177a 0x231c20544b583ce 0x3bcc14d82ad12c6 0xbc333844d07f6) (w 0xd3c15a848b087e 0x1dac35084590932 0x371c4c642b5931a 0x106a1a7c2b50d42)))) (q (q (q (w 0x36469981a30e86 0x164054800b0386 0x39429780771a96 0xea4539812509aa) (w 0x26144db896b133e 0x199c14d82ad04a2 0x1d3c35082b50ed6 0x79c0e98f370672)) (q (w 0x11fc181848103f6 0xd3c4f483fb087e 0xbc219848b0932 0x135c17484468153) (w 0x13541ce87db20ce 0xea45398a95164e 0x26144db88bf1182 0xa6c15680a904a2))) (q (q (w 0x31dc513879d0056 0xd3c4f4833907f6 0x10fc01784330cce 0x126435082b50916) (w 0x29cc3778b968057 0xea43218e791db6 0xab412889db136e 0x371c4f488230536)) (q (w 0x10fc01784330cce 0x126435082b50916 0xae226898d0056 0x14fc64483650fa5) (w 0xf12054c7ab0b6e 0x1fe46c5402b8056 0x68e0848dfe81cb 0x31720e1d05913c1))))) (q (q (q (q (w 0x39a2156c57914ee 0x13142898a1d0d42 0x2c6a787410a7a 0x1a8465242b58646) (w 0xdf43b58d4f0e82 0x2c15a836d005e 0x1f9468e42b58646 0x1d1472f42e9895e)) (q (w 0x3584512434f9bde 0x23a4018844d1416 0x1e541dc836d005e 0x2874015876b0eb6) (w 0x1a0a1b2c6a10063 0x3bac09a83db05d2 0x1dac1b2853d1a2a 0x1a845fd82b5000a))) (q (q (w 0x1bbc32e41358eb6 0x1e545fd854f06d6 0xba6321876b0eb6 0xc7636d91610639) (w 0xdae2a6836b1021 0x1b24174853f0639 0x4d615a86a1026a 0xc4650916106d5)) (q (w 0xad426184c10a7e 0xd92018c6a1026a 0xc7615a81350986 0x190c34e82e90d01) (w 0x4d40248031063a 0x23c2018c76b056a 0x27a401880498eb6 0x3dc55f8f8e8063)))) (q (q (q (w 0x70c4e941359a9e 0x1d6c3b58e4a8387 0xd8414242b593d2 0x1bbc7358b970572) (w 0x190c350875b0dba 0x100462d42858592 0x283c512825103d6 0xa1473c86811356)) (q (w 0xac017876b0c86 0x289c5f286a10b3a 0x1d3c6fa42e99002 0x28940f58401063b) (w 0xbc51989ab141e 0x70c18e43618056 0xa44e989db13c2 0xba41b08c37055a))) (q (q (w 0x44b46e98801144e 0x16743ad82b50d42 0xac01881d10092 0xa601789e906da) (w 0xac0fc82ad1c1d 0x1a841b68a0b005e 0x1d6c6e98801144e 0x23f4708800a8387)) (q (w 0x45ac2a88741052e 0x270c4ba8529011a 0xdf40e981df03ea 0x374214bc6db141e) (w 0x64c28582b3032e 0x388a0c9c6db0cfe 0x1d041bc8def004e 0x37d41f581930e86)))))))) (q (q (q (q (q (q (q (w 0x289426a874f052e 0x37c40e18a33141e 0xac0e880490b3a 0x1e54017837d06da) (w 0x2004513876b0d42 0xa120c9c75b1ba6 0x64c50e8e790db6 0x1dac3508dd30f2a)) (q (w 0x16e42e580490eb6 0xc401485cd01ea 0x864296402993d2 0x1265d58a608063) (w 0x9ba0c9c3f913cd 0x12479241c3869a 0x124409d40498f3a 0x1c00283911d86))) (q (q (w 0x504017837d0ed6 0x74629e87590056 0x13545cb84f307b5 0x2c6400580b722c2) (w 0x1a74321853d1af6 0xf2465040b790c6 0xd440a0837d016e 0x2de015802f0052)) (q (w 0x20f448c8957093d 0xfec3a88357114a 0xbc21e844c84df 0x36d40208a26850b) (w 0x167400281d11bea 0x2f7c0628b0b1bde 0x2dc3ac853d050a 0xce450581f907f6)))) (q (q (q (w 0x186c896802b005e 0x14c01483c50ea2 0x10ec4ef402986be 0xa60148a1a8083) (w 0xf140148d610915 0x1eea014c02f0056 0xae3a8840520f2 0x1dac014830f1439)) (q (w 0x200455b4029944e 0x1dac01486a1005f 0x1fc433b87f28053 0x2de2fc88030ed2) (w 0x1cac1a9905509ed 0xa1635682fe83a3 0x28a214bc3bd13d1 0xb9a156c9c50bf6))) (q (q (w 0x3b6451285bf05da 0x27a479288b512c6 0x286c4fd83bd0212 0x2adc6188e572122) (w 0x206435685d30eb2 0x42a44c68285144e 0xe3215ac0531416 0x286c2e087371ab2)) (q (w 0x206471c89a70f1e 0xfec3a881930d5a 0x10f41de89e90eb2 0xec44fd83c31416) (w 0x42920c9c285144e 0x16fc471863509d6 0xad40c98a25101e 0x42a44c64193a122))))) (q (q (q (q (w 0x170407041938326 0xad621e89de850b 0xba619c843d17bd 0x37da176c76d185d) (w 0x171401842ff8432 0xc3e66b8e108063 0x27a218ec41713d1 0x45842a5434d8772)) (q (w 0xd7e57c8d1486a7 0x27a21b0c1251d5d 0x17f470f4365994e 0x18e21b5c63d0c7e) (w 0x149470f84d50be6 0x1a521b5cb3b06d6 0x1f021b6cd2b1586 0x2e0c2a743919bc6))) (q (q (w 0xb1e16389e88753 0x2d7207ac0f513d1 0x14ac0e643b98bee 0x1aec8b0904a839b) (w 0x3c5c3f743bd8ec6 0x1d4462a43c38dc2 0xcec1708a52878b 0x167c81084870e4a)) (q (w 0x298c462835922ae 0x215c42f8b27078a 0x7e43a883fb10b2 0x16941e242e18af2) (w 0x3a92205c85905c2 0x398c26a4205840a 0x134c3018b04882f 0xd1e1a389e88837)))) (q (q (q (w 0xb860fc82e102a1 0x2ee2219c3b31c69 0x3ae221fc79f0b3e 0x1d8c2c644479002) (w 0x12462348e62889b 0x27a224cc8150cc5 0x23744f443b7876e 0x108621089e8893f)) (q (w 0x27a211dc23b13d1 0xddc4f4437386e6 0xdd61ba89e886ef 0x27a21d3c3a713d1) (w 0x10544f444098812 0xde61bc89e8882b 0x3e21b8c37113d1 0x3c44f440f986a2))) (q (q (w 0x37e06f89e881e3 0x27a206dc0db13d1 0x3ac4f440e381c6 0xda61b489e881d7) (w 0x27a207bc0f713d1 0x1d944f444c18ece 0xed61da89e889a3 0x27a21ddc3bb13d1)) (q (w 0xe8c4f442418482 0xe961d289e88747 0x10ba1a1c34313d1 0xd8c4f4442f86a2) (w 0xd161a289e886c7 0x27a2207c40f13d1 0x90c4f444118822 0x91e12389e88487)))))) (q (q (q (q (q (w 0xf22124c24913d1 0xd441e543c986a2 0x92e1a8824a8797 0x10aa127c351049d) (w 0xdbc4f4442b86a2 0x109621289e886df 0x27a226ecaa513d1 0x30544f444e1953a)) (q (w 0x13e660e89e889e7 0x27a205fc351017d 0x32d44f443e587ca 0x141e65e89e88a0b) (w 0x27a2284ccc513d1 0xe044f445159852 0x145e5d989e88703 0x27a2296ccdb13d1))) (q (q (w 0x330c4f44539979e 0x154e1a88ce68a8b 0x27a22b0cd3513d1 0x373c4f445839a02) (w 0x162e6f889e88b0b 0x27a22c6cdf313d1 0x8cc4f4459399c6 0x25e04b89e88467)) (q (w 0x27a22cdce5313d1 0x2c1c4f445b99d2e 0x172678789e88b7b 0x27a22f4cf9913d1) (w 0x36b44f445eb9f1a 0x17d67b189e88be7 0x27a2311cf4513d1 0x3db44f446298ce2)))) (q (q (q (w 0x108e21189e88c73 0x27a231ecfa713d1 0x39144f442938526 0x15562aa89e88c97) (w 0x27a2327cb8513d1 0xd4442046639ffa 0x19c67dd89e88cd3 0x27a233bcc7d13d1)) (q (w 0x37044f44679a0fe 0x1a0e1a88f908cff 0x27a234acd3113d1 0x2544f4469d908e) (w 0x39e07389e8812b 0x27a2350c7e113d1 0x1efc4f446a59602 0x1b263cc89e88d6f))) (q (q (w 0x27a21eac3d513d1 0x11144f4425584aa 0x1b2e1a886e8888b 0x27a236ec94113d1) (w 0x243c4f446e594ba 0xc8e19189e88dd3 0x27a2377c351176d 0x31cc4f446f194fa)) (q (w 0x1bde57d89e88de7 0x2f1237cc35118d9 0x25244f4470386a2 0x1c5e3fa89e88e0b) (w 0x31a2139c27313d1 0x6cc4f4471b86a2 0x1c7673289e88367 0x27a21d0c3a113d1))))) (q (q (q (q (w 0x1c644f4474196c2 0x1d6e46489e88e33 0x27a2077c0ef13d1 0xdec4f44761991a) (w 0x30606089e886f7 0xc3224ec49d13d1 0xdfc4f4430d86a2 0x55e0ab89e886ff)) (q (w 0x9da03fc07f13d1 0xb244f4427786a2 0xd467d289e88593 0x27a2054c0a913d1) (w 0x4d44f4434f869e 0x1d966a089e8826b 0x407a020c1130081 0x139c32f47678d22))) (q (q (w 0x1e5a3b5c6bd0e22 0x1e2e3aa878f05ce 0x1e4612c8c0f1a5d 0x103e1a2840f06f1) (w 0xd4a0c1c58f0305 0x3c7a1a9c53d0ec6 0x14f47fb8ebd016a 0x2d668385f90ee6)) (q (w 0x2dca2c7c25918b5 0x216c148479981da 0xa4645f88c314c6 0xa4479b83fd204d) (w 0x176c0f988bb11be 0xa462d385a10af2 0x43fc4148d531b41 0x274421b90271122)))) (q (q (q (w 0x393c79b83fd16de 0x176c0f982911b22 0x31c6d042918af2 0x2fbc3248ae687fb) (w 0x1e743a7843d0672 0x209c47c45a187f6 0x1eae2d1891a8b4f 0x2cf41c187231a8d)) (q (w 0x1fb424787f68707 0x1c8e10e8c96891f 0x1dcc3d786030fd9 0x3fdc7788fb88f5f) (w 0x2d6c8b047bf94be 0x1f4e29e8fb91d86 0xdda10fc21f0c95 0x31623ecc7290e72))) (q (q (w 0xfdc81247db8bf2 0x8e641e8239213e 0x1f8619c83f91da9 0x126a3f2c2590535) (w 0x265218fc809063e 0x1f641a847f58eae 0x447ed47f78a3a 0x2b8452b40118516)) (q (w 0x1cdc55d428b94a2 0x5415f47f78fee 0xafe19c85af1fb6 0x2e522d7c80106a1) (w 0x83c1ea47f9868e 0x101c2d483c487ab 0x20462008df4900b 0x68e62781a313f9))))))) (q (q (q (q (q (q (w 0x165229fc53f09a9 0x438c28b4047808e 0x36bc0a545958f8e 0x2d6240ec10904b2) (w 0x952414c9cf21fe 0x2cec26a4255874e 0x13de39484f69067 0x1f8241bc8071d51)) (q (w 0x51241dc43b0226 0x3920a2ccf30886 0x1dbc06040e58ed2 0x1bc07881a88183) (w 0x6a615e8bba81e3 0x1db41768543098d 0x2a1a15ec02909a6 0xe42176cbc10066))) (q (q (w 0x121a1c8c4fb07f6 0x2ca204ec09d013e 0x1c29d409f8b86 0x36143368a2c89f7) (w 0xfac24990e90a8e 0x83c1be81a303a6 0x174c2fb8f4b0a77 0x150e40b85bf0c3a)) (q (w 0x3432336c6cb0ad9 0x31440b85bf0a86 0x14ec2928eee8a87 0x132439e853d0f9e) (w 0x1d7c26780c50a86 0x14ee40b85bf0c3a 0x28b44d88665154d 0x150e0e98d85149a)))) (q (q (q (w 0x33c6cc802d1361 0x42ec87485470a86 0x68c1f584890926 0x1cf429a853d0f9e) (w 0x83c29d854f0e6e 0x186c1be861d0436 0x16fc31d875f08ee 0x124c32941a3902e)) (q (w 0x205c87481e90c3a 0x142c33641e98b7e 0x14f403e86350a9e 0xb44c785f71fee) (w 0x18ec0d181e9132e 0x1f640b85bf0ebe 0xf720d1c3c113a9 0x288a05fcb43017e))) (q (q (w 0x432c35741e980a6 0x18fc24a8fc90e1a 0x205c36087d10a56 0x355426a43c18b86) (w 0x1a0a1eec81712f2 0xae4033870d05f2 0x13241e091531c0e 0x107c24984950e36)) (q (w 0x238c53a8a17081a 0x14f43df83dd1d7a 0x12ec50d8fb91fee 0x1df42df802d0932) (w 0x1f603e881703d2 0x3a143608f4b0991 0x16fc2de873d1882 0x1f320f4c81700fa))))) (q (q (q (q (w 0x45ba17cccb91b4e 0x10e449e43c18412 0x2c41c28a8710fe 0x26e2000c3390002) (w 0x20ea058c75f0b7e 0x1c4c878438583b2 0x42645e043dd917e 0x10362248a65152a)) (q (w 0x8b6566882f0459 0x3d3220fce0d13a9 0x9c609c827108ca 0x1ef200cc01915d5) (w 0x1a744ea444998a6 0x124e2ce8cd08913 0x5ba0c9c19313a9 0x8b2028c0d100a2))) (q (q (w 0x231c430888b04b6 0x33ac7f58a1c82df 0xd7426083b71bde 0x172224aca1b0a7a) (w 0x2c18e84090306 0x142431184c10b72 0x60e1ae83b706c2 0x162404a8c410ba1)) (q (w 0x88401e8f031ce6 0x4a472c816710a6 0x1424276835d076e 0x12b424a44998c46) (w 0x286c28484990306 0xaae15589d4892b 0x12ee3af8c4106e9 0x275229dc7190fdd)))) (q (q (q (w 0x1d141ba42438486 0x29a44df45438e5e 0x36c1a383768b73 0x60c25680808b7b) (w 0x286c3a485090932 0x36c1a384ba8103 0x126407e40db876e 0x289462083b706ba)) (q (w 0xa4a040ca1b0102 0x288c24a80810c36 0x60e4ae8a688103 0x17a21c5cb510715) (w 0x20650d80811036 0x15c224ac21d2021 0x4a40b3803d0a86 0x18e473086948933))) (q (q (w 0x81c24f44bb97d6 0x1cac39f83748a87 0xae4179849a8b87 0xedc5a442f388a2) (w 0xe2c69745c98e62 0x1b3c36c8a4504b2 0x14347ef84dc8717 0x27541c5848f0e1a)) (q (w 0xb4c11d8431147e 0x44c179849b048e 0x281464b880907de 0x2042ab85431392) (w 0x19dc1db85c3012a 0xd143a283370dba 0x14ca1c5c6a10686 0x123c38691670a1a)))))) (q (q (q (q (q (w 0x1a842e4838a8a87 0x27fc3c88a348717 0x18767af8a328b93 0x275430e85771e21) (w 0x202417982470476 0x164c51285c3068a 0xe2c35083b7012a 0x172404086dd0cee)) (q (w 0x10c419b86cf0db2 0x275430e83ef0936 0x202417982470476 0x164c51285c3068a) (w 0x1a841a183b7012a 0x20436e86770716 0x81c17982d30a86 0x325c391880907de))) (q (q (w 0x170c04a80810aae 0xd1436e8677076e 0x327c4ea40958d42 0x26fc0898cce848f) (w 0x157c4ff42f393f6 0x14cc281438b9386 0x2aec26986591566 0x36d42a8878517ce)) (q (w 0x1e743db87450e62 0x74c2ab838b1fde 0x127c10e82070426 0xfbc1a180811666) (w 0x1b7404a8a27068a 0x155c66f8def0a07 0x1cc4040849f040e 0x11ba2a1c3430e8a)))) (q (q (q (w 0x28144e489b10b52 0x150c0b3446f8f3a 0x44c0514543876e 0xb45028a371392) (w 0x1f3c24d859d0862 0x150c5128815144e 0x1cc41a2834307de 0x81c0e983b70b86)) (q (w 0x2045998095093e 0xd3a04ac3b70dca 0x28e1db84c10526 0xedc268850306e9) (w 0x25436e801b0146 0x20547f082f88147 0x28c512875f01b6 0x170c36e80950036))) (q (q (w 0x28ea04ac053076e 0x1a82051c0810716 0x88440f89eb068a 0x2561db86dd012a) (w 0x3b3c8b08527002d 0x17cc1b7824d0aa2 0x14e417d821f0e3a 0x160c05e8c43064e)) (q (w 0xc740408557027e 0x396404a8409082a 0x5e11083b702ca 0x3f2c19981c50941) (w 0x8841db8165002e 0x3bc72c8068802f 0x5c11083b71fd6 0x193c09f4017903e))))) (q (q (q (q (w 0x155c14c8ce1017b 0x3c5462140db882a 0x155c1db80bc827f 0xa74250844f0102) (w 0x5ac0b280db027e 0x10541db80811cb2 0x25400b881f0442 0x1b845c68d66802f)) (q (w 0x105462184510e46 0x10241f78017012a 0x164426e40bd812a 0x36e78e8fdf0c26) (w 0x1b3432a87d90a75 0x3a7c8b380db0e1a 0x155c62184510dc2 0x25462084150102))) (q (q (w 0xedc58480bd002e 0x2f604a840907de 0x270c4d581d712e9 0x2ccc05140db83ca) (w 0x20414984030147 0x1942018b32827f 0xedc82d41c582d6 0x3eac52641d7843a)) (q (w 0x7140eb840305e6 0x14e409f84311fde 0x2042ab83b70466 0x5c04a8c41144a) (w 0x324209fc21d017a 0xedc1038c43089e 0x28720e2c095082a 0x3104512808102da)))) (q (q (q (w 0x289a0b6c095002e 0x1ac450e8fef062a 0xbf40b6868b0e12 0x310c1f784a10862) (w 0x71420483eb076e 0x2042ab80bd002e 0x2546208a250e92 0x2b7c2af89a282db)) (q (w 0xc741f588d50b52 0x15dc6208a250e92 0x44c72d41d78102 0x28244da89cd0b52) (w 0x155c7f7857703ae 0x1d2418e83eb0102 0x5b40518c41144a 0x4fc0e280db017a))) (q (q (w 0x20404a831d002e 0x2934599846e8147 0xc7404080a3146e 0x5c04a8c41144a) (w 0x28e02981c5017a 0x2546208f5f1449 0x206c05140818102 0x5c50e80811446)) (q (w 0xedc1bd849c802f 0xfe01f80168103 0x25420a90390101 0xfc5114017802e) (w 0x275200bc35d002e 0x112477a403f80ba 0x1763a88b2714d6 0x27ea040c0e91761))))))))) (q (q (q (q (q (q (q (q (w 0x4a43b98eeb1ea6 0x1afc38640958016 0x40e4229848d169a 0x5a44fd8cc1072a) (w 0x240c299854b095e 0x3bac7398ec31a3a 0x88424a80951dc2 0x3d64005812902d2)) (q (w 0x1dec4fd40958f46 0x428c4fd4095812a 0x25439487311ce6 0x3d6400581291d12) (w 0x28e7b28016812b 0x288a05ec2a713a9 0x3bfc58a40db9946 0x36c74480a30d16))) (q (q (w 0xf845b58cc6827f 0x213c5128a27134e 0x4fc77587730146 0x214c7448095002e) (w 0x36c0948167018a 0x5a41108a1c812b 0x342204ac0950252 0x1354304866f0e76)) (q (w 0x22d416f8bc08147 0x4fe6c184d481b7 0x42020b6cd1f0c06 0x7160e781cb010a) (w 0x6ea049c0130125 0x11ca0ddc60f1646 0x2d8a0e5c4c1074e 0x7644c141cf82ae)))) (q (q (q (w 0x20d44c041d783d6 0x77c4c841d783ae 0x26720f2cba31386 0x264210ec1f303ce) (w 0x25a210fd11921da 0x267400581ef00be 0x2c02f89668467 0x47411981d903c6)) (q (w 0x74c0b28e5902d6 0x413a02fc3a506ba 0x17e1d2805f06ba 0xe94119c1d302c9) (w 0xe940e7805f01d2 0x17c07481d302d6 0x3dec563405f874a 0x474005864b039f))) (q (q (w 0xe940e98123024e 0x17c50e429380be 0x8cc0f98ae280bf 0x17e1d2829300be) (w 0xec8b64233931a 0x25940fc89748527 0x7d40fd89908533 0xa9e0ef89be853b)) (q (w 0x8ca16fc8191835 0x17c18b42f3a126 0x301421080f080bf 0xa4c00542f9838a) (w 0x1dc6e484f901e2 0x37342da82f914fe 0xa4e2988343073e 0x36fc0e085b5034d))))) (q (q (q (q (w 0x13e403a832b1506 0x1d6298846508be 0x95c03b8dc90571 0x2141498a7f1506) (w 0x3c40058e71038a 0x29fa078c0750a62 0x66c0458aa900ee 0xc3a0cdc53109f2)) (q (w 0x37340468e7102f6 0x14c42e285b514fe 0x5e406f81a4811b 0x1d40cd808d01e2) (w 0x287417981d300be 0x8ca02fc23303f2 0x27a02fc05f054e 0x217423a40759026))) (q (q (w 0x2362d882211402 0x388c2a585cd01f1 0x5c4c6409f8ebe 0x3c60a084f481bf) (w 0x12fa07cc4c106fd 0x1dd424841798c16 0x66e14e829882f7 0xfca0d2c02917f9)) (q (w 0x56c0ab41a781e6 0x56e267844c82af 0x106a0e0c4c10ec9 0x8340c841c58ee6) (w 0x4d626081348323 0xc7a072c75501c9 0xd0c1d0423388b6 0xa4e3b7843284af)))) (q (q (q (w 0x2f9a14cc3fb0d6d 0x1cc4381429d8982 0xbce3a886ee854f 0x74217cc57919a9) (w 0x3cc0dd41d18e52 0x1e00380248377 0x3a012c79d0259 0x1d4c08a400f8d1e)) (q (w 0x4b63ce894a822b 0x1b217dc211079d 0x1d7c054406d8e9e 0xbf63e485948153) (w 0x1e5c187c3c713a9 0xc7635689d4862f 0x275218fc32513a9 0x8ec4ea423d847a))) (q (q (w 0xc9619789d48477 0x2752193c6ab13a9 0x1a7c4ea432b8d52 0xcce35189d4865f) (w 0x27521a7c3b113a9 0xcc44ea436f876a 0xc6e18d89d48663 0x275218cc31913a9)) (q (w 0x18c4ea406580ca 0x18603089d480c7 0x275202dc05b13a9 0xebc4ea42418482) (w 0xdfe1d189d486f7 0x275214fc29f13a9 0x99c4ea426584ca 0x9a613489d484cf)))))) (q (q (q (q (q (w 0x2752136c26d13a9 0x9144ea423f847e 0x9ae13589d4848b 0x27521c5c3bb13a9) (w 0xa8c4ea4297852e 0xa8615089d48547 0x2752154c2a913a9 0x9fc13c42a5854a)) (q (w 0x9ee13f827a84f3 0x92a126c27f0499 0x9fc19a424b84fe 0xe7e13f83cc866b) (w 0xf22034c27f00d1 0x9fc1e543a184fe 0xe8e1fd840a84ff 0xebe26882430cc1))) (q (q (w 0x198432d82d30495 0xec63ba8a2685a7 0x5760ae815f0555 0x10ba1dac1a3197d) (w 0xbd413c43b787ae 0xbd619583ae84f3 0xebe187831d1ee1 0x3e721ddc7690b5d)) (q (w 0x1da401743c78ed2 0x216487f822c805f 0x6e409d422d9182 0x18c694800a8277) (w 0xdec48043c986f6 0x13041bc43cb8ef6 0xfbe135800a879b 0x1dbc8918395181a)))) (q (q (q (w 0x126a1f9c759069e 0xc6c15c440386de 0x1fec8aa4409863e 0xd7e40c835e8817) (w 0x106e35e84a90cbd 0x5a2210c0631ae1 0x2632219c929208e 0xb44cc44499142)) (q (w 0x10cc01f800a889b 0x25601f809488a3 0x14f47398ec302e1 0x15f450e41718ef6) (w 0x116e3498ff888a7 0x33ba237cac313d9 0x1024385417f82fe 0x3a24005833302fe))) (q (q (w 0x10ec71b417f8db2 0x1cc43f3879288e7 0x131c8008c85072a 0x4ac28d83b30ae2) (w 0xafa246c7690052 0x2c9c48a8889124a 0x1232248c8ad1162 0x156c6a344959d86)) (q (w 0x9645328b3d070e 0x172c254854c870f 0x27b41c3889e8937 0xe1e34786410672) (w 0x5c21d4d1330751 0xa4c00541718256 0xc5a24ec7450a82 0x18c816449f9002))))) (q (q (q (q (w 0x127e18e849e8943 0x318a254c3310555 0x12fe1978643048a 0x133c767871b098d) (w 0x1ee084807a89eb 0x1429e81a30129 0xaa41a48408812b 0x14221e5c37b0796)) (q (w 0x9fc07544f9895a 0x10ca13fc16302d2 0x1fdc3cb44339baa 0xd4628e835106ba) (w 0xc5e406831d062d 0xdc2281c5112001 0x2aea075c0eb0482 0x1d641ae8761093a))) (q (q (w 0xe8418e449d8182 0x9c2288cab51fea 0x1c6c30a84130d2e 0x3b0c25784ed09de) (w 0x4e4771809f1bde 0x14f43b68009000a 0x238c55a86a70eb2 0x3cc0054009901a)) (q (w 0x394204fc2c51642 0xf473942718a7a 0xa429e818b007b 0x7400c418b8eda) (w 0xf601c803c8033 0x19e2162c26d0791 0xdda28dc4c1074a 0xe2c2c583470486)))) (q (q (q (w 0x2c9415445338982 0xae229cc3950736 0xd241ca853b84ca 0x17d22a1cb0d165a) (w 0x166406145518486 0x1940b040c38a82 0x97406d88768a83 0xa04176847f1a6e)) (q (w 0x22d446384390672 0xccc15440db907a 0xcbc59f425d84da 0x14e405e428184da) (w 0xf1e18e83c688ff 0x156e1cb8d930545 0x1932254c0610951 0x15c63a886b5046a))) (q (q (w 0x1d4420286b518ea 0x15e42ed8698880b 0xb3e28582ce8b07 0x1054621826504ad) (w 0xae411d82aa84af 0x93a01dc2670076 0x143c387424f85a2 0x8ec15142d18dbe)) (q (w 0x105411d83728a17 0x123c69081d10e7e 0x166c3b986df0c12 0x154c119448f86de) (w 0x31e428185228467 0xfc03183c90016 0x99c01e82a08793 0x1cfc1a2800b00f2))))))) (q (q (q (q (q (q (w 0x198c1b8837301ee 0x1d7c620836f01f2 0x9a484240f9864a 0x17dc68642698666) (w 0x211419a870c8a07 0x1544fd43358dd6 0x33d2287c1e900ab 0x3cd420445239f8e)) (q (w 0x92a2a9c7070e1a 0x1646619824b804e 0xcac35f831f0e21 0xcac121865e8b27) (w 0x17e447d8f3c8b2b 0x65c16745998ee6 0x11b457582f1095a 0x1ae40a9800b15fe))) (q (q (w 0x343c29e88fb151e 0x1f6c68388370372 0xb7428987ed0f62 0xd520a9c5f90ee6) (w 0x248441e892b1742 0x2962178c231124e 0x2f8c5f4446d8d36 0x16622cdc6d91796)) (q (w 0x14f416e87f30a26 0x88425145af8bf2 0x68c7d144a38346 0x16d65ce84d48b63) (w 0x2cec1eb842f011a 0x88465f84a30b62 0x23619280170346 0xa8a033c26700cd)))) (q (q (q (w 0x1b14386403b8076 0x2cec5f942678a56 0x13521ebc2211e46 0x83c274885d1936) (w 0xeac2108450841f 0x41da050c2210142 0x2d2c2d843ab90ba 0x68c25180a10546)) (q (w 0x2cec1d58333064a 0x3a02217c22107ae 0x1972228c23f0d7e 0x18c00545c3847e) (w 0xfba2e4c03f0b8b 0x172211ec539047a 0x9041bb43ef8696 0x9ac02d82a08a73))) (q (q (w 0x9ac09c874080b7 0x171415545f586fe 0x39c207831b0076 0x13442de832b01d2) (w 0x105a01dc2430716 0x3ce2073c807106e 0x90c3b584d50a4a 0x224a18dc8070656)) (q (w 0x22340ba87a1067e 0x5d6189889d10ca 0x148a19fc2131525 0x438426a86030b76) (w 0x102e3fd8d1f0816 0xe4e1c98d930541 0x1a0434284c30131 0xb1423f4099971e))))) (q (q (q (q (w 0xf8c136812b06f6 0x97220bc32f0c86 0x47423085c90812 0x29c41bd80351eea) (w 0xd636c833304da 0x1cec2cd866f2165 0x1c8440385f91d46 0x5ac08d85c884bb)) (q (w 0x20243d780a28237 0x1dc447340a38db2 0x9a439d846a8987 0x2e34051446b8ee2) (w 0xc9440486d90666 0x130c2048be08147 0x1dc43008597157a 0x201c39083330db2))) (q (q (w 0x2cb4204850a8987 0xdfc1368f7508c2 0x3022285c3330686 0x1bb413c4523868a) (w 0x102c4d6427991a6 0xfec5cd440b9482 0x1c8423684d48b77 0x3f2236c6d9100e)) (q (w 0x188c1ae87c70932 0x17161bd81708933 0x3632307cb7d0e09 0x1dcc6c18d1f18ae) (w 0x67c00c816a8c27 0x13b42e880fd0016 0xe2c0e28ee10a66 0x1dcc284862306ba)))) (q (q (q (w 0x2892276c4c10a7a 0x1142ba45d18c26 0x3eac2e84575a002 0xe2c24c8b0e8c2b) (w 0x28742be898d09da 0x15ac77084c70a26 0x2632263c7730a7a 0x3ec25a44ed8afa)) (q (w 0x282c4df8d13144a 0x14f43b9856f13f6 0x131c30a44b58c26 0x5aa30acf650ad7) (w 0x125c03184a9044e 0x14cc26a800b1b46 0xd741c58ed11d9e 0x130429e8e890a12))) (q (q (w 0x32b2254c0a30666 0x12a43098a2509da 0x187650e8f650c2a 0x342c54884ed0efd) (w 0x1dcc2cb82b90592 0x1874309846b0db2 0x11ae50e8f650c2a 0x2b22cbc4b51439)) (q (w 0x1afc11f865d14aa 0x28743458c130ec6 0x11ac2cb87731bb6 0x11ac2638faa88d7) (w 0x2e2235c613144a 0x11ae2b5846b1522 0x287423580a30969 0x12d454880ac896b)))))) (q (q (q (q (q (w 0x114c7d540ad943a 0x12a625481ac896b 0x28942548a910359 0x2b6309846b015a) (w 0x2e20d6c6bf0b85 0x183a05cc0ad0d72 0x3dc29c446b8982 0x17d423581310016)) (q (w 0x804260834306fe 0x2b63b980ad0172 0x2bfc25184fb0df1 0xb3c195819705ae) (w 0x17043d8840905a2 0x1b7c68781b90fda 0x14f42cc81d10b5e 0x1dcc16e8d070c26))) (q (q (w 0x97205cc8071246 0x18405341318666 0x164c11286f900e2 0x11a422b86b90812) (w 0x341c05c8461165a 0x201c2d781d11246 0xb7447d89310086 0x166468785c10ee6)) (q (w 0x29a038c53d0262 0xb4414f84af0042 0x2c4c57582250636 0x1ec45be81530812) (w 0x1704038848f0372 0x133c36f8d0f0fda 0x7442d780431262 0x248c098859912fe)))) (q (q (q (w 0x201c68388fb05ba 0x14f43b98613015a 0x2b649c878080e3 0x47c00580ed13c6) (w 0x1dcc4c6856f1dc2 0x2e6038874d0a7a 0x2e605c8453163d 0x47c00584f90159)) (q (w 0x14f43b9856f1dc2 0x2e40c080710e92 0xa344b840b98ba2 0x2e605c8a1c8263) (w 0x1c4345825d196d 0x407c51240718172 0x1c603880b9016a 0x2e5a05ac0350bdd))) (q (q (w 0x13541f18c130d7a 0x1a2c03886090c06 0x11842048b8c8173 0x1d0c71287eb0fce) (w 0x180c26a868b0172 0x2e613580710c12 0x130429e835d1d9d 0x13546c18a2482a7)) (q (w 0x60603886090c06 0x13bc39583c31901 0x84c2a68ecf1aba 0x3a470e880901d2) (w 0x3bec51241978b96 0x5fc2b48f768373 0x153439684e709de 0x172c0d380e91d9e))))) (q (q (q (q (w 0x182430184d50a7a 0x27ea0bfc6d90666 0x374239800b0172 0x106c7678245018a) (w 0xfec3a6853d0ec6 0x13547b2868b1416 0x2e603886090c06 0x2b9c4608649036d)) (q (w 0x269c19c8f690b52 0xd40bf89fb1a26 0x282c3068c13143e 0x367a0bfc0711eca) (w 0x1c43eb817f0172 0x13546c18a25131a 0x2e603886090c06 0x1724154868b0f01))) (q (q (w 0x2d4138827d023e 0x2540d183b50466 0x20243db874d0ee6 0x6044c680a3064a) (w 0x116c50f40a38172 0x32dc0ad8938816b 0x182430184d51eca 0xfec30b40b980e2)) (q (w 0x28e05c80a282b7 0x8744d281db1379 0x367c0f38a0a8173 0x76c0cb89a682ff) (w 0x14f43b987d71b3e 0x1c4304860309aa 0x1f5c051817f131a 0x54c4c640a380e2)))) (q (q (q (w 0x182430184d50146 0x360c10540a380e2 0x114c304860309aa 0x287405180710bf2) (w 0x1722038c0710bf2 0xccc13683cb1a52 0x3cbc8a280aa8147 0xcc47978ad303fe)) (q (w 0x5fe0388a268157 0x1d7435d91131dd1 0x6063458c13144a 0xe5415d83490a75) (w 0x7fc05541978732 0x69e5338e9a8157 0x5b63b9816d1b19 0x1d7c406831d0f1d))) (q (q (w 0x74651181b78eda 0x2a2c072860321bd 0x1c6c13840e59a3e 0xf7417441db8d96) (w 0x1972100c3f91cf6 0xd3c3cb4233865e 0xc746f68a2684bb 0xba44fd428d9446)) (q (w 0x19ec1a780c503f2 0x1744ae429f863a 0x2624167cad70577 0x174c1a7830f053e) (w 0x2e7c58587590cf6 0x1d441fd831d0a7a 0x65c813429f8f3a 0xa7c14641978862)))))))) (q (q (q (q (q (q (q (w 0x3042146ca230b3a 0xa34512429f88be 0x19447ed41d183a2 0xb4650f828d8462) (w 0x289c0e2860922c2 0xa41fd88231442 0x2c2c06289bf094a 0x321a16bcb9f07b6)) (q (w 0x1904160840512ba 0x289c50f879d0d1e 0x182c30291611442 0x2e7c1ed85d30c1a) (w 0x444218dc02907f6 0x1fc4496873d0aea 0xa42348137088e 0xb5a1cac8010eda))) (q (q (w 0x16942cf8a230636 0x2d9a16bc59d03a2 0xa4510431b8c16 0x293a1e1ca23076b) (w 0x173c3a38f4d0fd2 0xa3459c83eb066e 0xf2c2058a428797 0x4e47758645095e)) (q (w 0x3a400586a70742 0x30c458d84a5018a 0x2c2c748875901c2 0x307c29e8b9f07b6) (w 0x3860c4876d0052 0x1cec774824b0cb5 0x2428841399c56 0x2404f424b813e)))) (q (q (q (w 0x186c1258a24813f 0x288c1e180e10fae 0x167423b81d105ae 0x92e3538ab481c3) (w 0x288c2ce8f2d01c1 0x2c2c74881da81c3 0x76e3b680290a7a 0x290c19c825916fd)) (q (w 0x43dc35389fb135a 0x1d54072880d156a 0x19ec0878c308797 0x2e7c1ed86a70636) (w 0x43e0ed83cb1482 0xa321e5c59d03b5 0x129406283ad04c2 0x190434783db1616))) (q (q (w 0x11dc3aa880d21ee 0x1294062828c84c3 0x98449983db1616 0x1674070810f0796) (w 0xf0c51182d703a2 0x1a9c35d813881c3 0xe52087c80d0eaa 0x6743df41398c1a)) (q (w 0x7465198fcd1246 0x12bc0628e0b0519 0xf6c5858e91094a 0x104c159810f0a7a) (w 0x43c0e88755101a 0x20343aa84130566 0x74418e8c3083a3 0x16740148a21101a))))) (q (q (q (q (w 0xc6c4e141d181c2 0xfec4c88a330652 0x264a130c5d30ea2 0x9846de82ad0652) (w 0x174c3a883fb0aae 0x28ec0c78a3284c3 0x36f42fc8a42855b 0x2882130c261055a)) (q (w 0x12940628261051a 0xa45cf83db1616 0xaf4859426187f6 0x27fc3ce82ce8567) (w 0x174c773834f1476 0x2e7c3ac867b1bda 0x98418e83fb0a7a 0xa3452142619e5a))) (q (q (w 0x7441308a24859f 0xa920e8c0e10b3a 0x1f2c2404245848a 0x1bac66b826684c3) (w 0x19a419a87ad0572 0x1b0429580751c4e 0x1d5401483b909aa 0x1d6141880f01ca)) (q (w 0x17e431a8b5d0565 0x7441e540e59006 0x1d623b807484cf 0x10f42218dbb1375) (w 0x174c2fd81d304c2 0x135429586350c7e 0x1e741dc8819057a 0x287403a8a251266)))) (q (q (q (w 0x3148b082ce80eb 0x2c2c2fb85f1094a 0x29241fc8b9f07b6 0x3940148075136a) (w 0x99c50e83af143a 0x1d6070859d03a2 0x1efc409819d1245 0x1d451140e19f9a)) (q (w 0x39654a8cf080eb 0x1352034ccbb00d1 0x204c0e688e30a06 0x1d603a848a833b) (w 0x1d4c4898b35001d 0x1d603a8a22839b 0x7462f885f706a5 0x282a133c81f1245))) (q (q (w 0x2de477a42839946 0x44cc0b642a58ea2 0x1d446fa416d9a3e 0xe4431542b387f6) (w 0x29ac46289110c4a 0x1d4442c885f10c2 0xb5e3048f00859f 0xd4e2df81d10339)) (q (w 0xd8406ec0dd0b91 0x278a1b0c1251542 0x236c448439181da 0x32c0698118872b) (w 0xdec05140d38672 0x59406c85c88147 0x10ec5b640d982d2 0x1784628411984b2)))))) (q (q (q (q (q (w 0x5e60bc800a875b 0xee61ed85cb09e9 0x4252171c2e3137d 0x10f4152805d0286) (w 0xfec19c879d0566 0x17dc6a181d08287 0xace22583ac854b 0x14f40958ed30919)) (q (w 0x2c0948ec2875b 0x3264274841c8797 0x1ae21edc2091342 0xfe473d42a5854a) (w 0x4660f3811887bb 0x288a1f1c7a119b9 0x1ee415544098916 0x347c09f440b8546))) (q (q (w 0xb5c1c78ed2827f 0x27ea16bc8011636 0xd3c5138a250286 0x14f40a1c67b036e) (w 0x6de4c687570d4e 0xc6c02382a709a9 0x39cc1388add1d86 0x261c09b84311d8a)) (q (w 0x208c3a883fb137e 0xa40fc8a27144a 0xe8455a853d0eda 0x11dc0db86a70cf6) (w 0x354418d83b8808f 0x270c09b8ec51ce6 0x1ef44ab88c71e16 0x28943ce875107f6)))) (q (q (q (w 0x2ad41d080471476 0x1db4014853d0cf6 0x1d5c3538dbd08ee 0x50a023c98d036e) (w 0x263418e853d0eb2 0x9c409b82e28287 0xa42888009013e 0x288c30d84770eda)) (q (w 0x96c41740098812 0x3440649027110a 0x1e745bd898707d2 0x1d4c3478a7907f6) (w 0x288450f8a250462 0x50c02380290012 0x10240fc80751446 0x16fc0ed4009944e))) (q (q (w 0xfec611409f81c2 0x35d44df809f144a 0xb7c3a981d30742 0x287450f88191246) (w 0x50c02384770eda 0x2420480751446 0x3b0c46b4009944e 0x26004898c808f)) (q (w 0x189c4ab8e090f81 0x2304485883d0f3e 0x2a24178835516f6 0x8c43a9864107f6) (w 0x28745108a1f144a 0x235c2e981e5018a 0x4e416b81a50b32 0x1a2c18e83a1027e))))) (q (q (q (q (w 0x37b458d818f038a 0x11dc014853d0eb2 0x1d420480091002 0x6f40b840099446) (w 0x401a04fc3b321f6 0x3b0c0028d1d1206 0x14f43ac85ef0d72 0x4e6095876d0052)) (q (w 0x1db4187831d0f85 0x19a405283348287 0x57c2a587d109e2 0x393489986c109d6) (w 0x3a46518029101a 0x802052c7591d9e 0x293c50389b303e6 0x14bc035805882e3))) (q (q (w 0x268c4b781f30332 0x1641798a2680b3 0x253c46088550c22 0x27c4998171078a) (w 0x3b3c06280e9014a 0x3b0c2e9804309aa 0x3b1473982710316 0x1db4014853d0eb2)) (q (w 0x29cc09281430506 0x1662558a468087 0x1ae4e387ff135d 0xfe44928cdd1359) (w 0x228c45883f707da 0xce421e8259126e 0x26ec3ff89a2813f 0x1ae10e806b013e)))) (q (q (q (w 0x26d412c8e1714ad 0x292450489cd1486 0x2ad46dd86a700d6 0x14f4014880d18ce) (w 0x29602c8a0280d7 0x281a0b8c7e51449 0x2940b889bb1046 0x4e67b78138814b)) (q (w 0x293c50481191399 0x1ac09c80a51492 0x50c141861b0052 0x57c02340438086) (w 0x206449182df02b2 0x1d6429e876d057a 0x10e0218a1d008f 0xce421d81e7077d))) (q (q (w 0x280c52389c7147a 0x29042488a5680d7 0xf8a052c2591396 0x244c17885bb0d6a) (w 0xfec08c89c50462 0x27ec19c80a50ea2 0x1a2c18e828300d6 0x1d641d68ded027e)) (q (w 0x7140c7853d1522 0x1252035c0290086 0x1db409590f70e5e 0xfec2378936814b) (w 0xab450789ff0876 0x11c4e18a25146a 0x1f5c6518a91027e 0x29424f8029038a))))))) (q (q (q (q (w 0x24021806b1002 0x8ca004c0751446 0x532021c6430ec6 0xfe457940478746) (w 0x1a02035c1f90af2 0x1d6321826d065e 0x2aba023c1f9008d 0xb3c0a840a5a1c2)) (q (w 0x4660fc80cf0b52 0x1c9c3d982d50855 0x5d209ccc2102fa 0x2c9c53580c90056) (w 0x124456838d05ca 0x424290843d1876 0x1e741fd87510672 0x2f4c2d687ba8057))) (q (q (w 0x10dc6ec413f8f3a 0x27426f8d688287 0x24344608b5f1d0e 0x4644a783c510aa) (w 0x15e42ea85d90b52 0x3f6a04ec0cf07f2 0x24742c184db1ada 0x1a3c0b788f51222)) (q (w 0x7e42bc80c90462 0x221c6238c068233 0x5be2e4816082a3 0x2a544178d450fbd) (w 0x8d406580330f4a 0x1f8413088bf046e 0xf7413a820121ce 0x10f419c81f307f2)))) (w 0xfbc23f40cb8ea6 0x1de4199826d0736 0x17186f6 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6287799536547105998300531650633747),(1,220453289377796),(3,544759511011577729990475849861),(4,14429388853),(7,314471832627739589806016340009),(8,59156649663194098976360092661241380869),(11,12953264180),(12,134154848116869),(17,136903627415685),(18,38388006945207401125765145),(20,2040039),(21,1416267476245734721883900855765768859650564112),(22,16979533911),(23,17114800360),(24,1153045213423575185),(26,1148544910854660136),(27,83569393999959),(29,1031410636598706216),(30,135254359744647),(31,84121834545192),(32,37782141889190203077427231),(33,1062976521021718568),(35,20771276762515453835597178996013580308),(36,38388006954214600514904086),(39,38387195238940657437827097),(40,217895582757060687011158106117),(41,2040001),(42,139103321989174),(43,123708011634809),(44,623991297720391897348741439529),(45,55617340003327623834951720),(46,1032515744987199169631195947061),(47,100609676443681),(48,79723788017704),(49,84121834528808),(50,84122371432488),(51,52896666505286962776145960),(52,609136625549358398486132850729),(53,240188780588150949056281255958),(54,8458074321168365905515481684746257),(56,17114521721),(57,314474552489441271389002047513),(58,9076870067985376010280),(60,9445872513896452309044),(61,31133566489222998286213145),(62,1139534413735321653),(63,120957353115700),(64,1099002016485843097),(65,124825169939925362268364831),(68,71946534327728328561881216470743367720),(70,633902378433287562539098644520),(71,42540427933790799723709891247849513001),(72,8301967165713808564359),(73,1365185175439756402694),(74,968380033025499176),(75,1121500773101920308),(76,609136625549358437523426361487),(78,2535541389539278408846120187043865),(79,4624775665312032990113618190475296),(80,1013416031312617512),(81,1040449723704746024),(82,9408979022452780097693),(84,626472017524212379006811807796),(85,8043496574799511093288),(86,125352446689321),(88,1153060608130425020),(89,28412155085388391460806675),(90,15301812265),(91,9408961002007292469438),(92,864778000343506977),(93,127008962699471),(94,8560118003803140194344),(95,5132058769976014962597928430387253),(96,136904768413748),(97,5152356035465265054660197879021715),(101,314467298934523583613484048413),(105,51509329277412593675575834034680537094),(106,38388006751547119590703133),(107,1918587496001439842308),(108,6789122481387425939496),(109,1072091136079934378098989375535),(110,84122639867944),(111,12952436760),(112,139103322169501),(113,10000425012),(114,1860056473481887806),(115,9408947486808954355871),(117,6936804518167793008680),(119,828746453270700084),(120,117655865073689),(122,10537312308),(123,10000310324),(124,77380587476217597977329704),(126,7932946729590055813172),(130,255044061096568073097423560711),(135,76473745600619275146928169),(136,940927521831035346569444827156),(138,1072086602608110823239584227366),(140,172880558255046028980664800858968827306005),(141,55616491376532992619085864),(150,115464222261430136812830767),(151,1040453574142976132),(152,89465823782185885405331464),(153,4686017983607143129113),(154,120958628175924),(156,5111716931693436549965376409206837),(157,57732923226604486394003590),(158,11806208975238309601309),(159,7707630123940825187667089677582364),(161,314456417347565779758807564292),(162,38388006850631809420754975),(163,2109588490735310590562870363340808),(168,240186966387742263273823846417),(169,118211258556468),(170,29017724957496355706208286),(171,689133765310586932),(173,864776898751209525),(174,70124191530241297738801192),(182,17114833111),(183,55616491349509745386078248),(184,1040432129505411112),(188,968387730009636996),(189,1153061707037728927),(190,8080394567646874599564),(191,14429438073),(192,69521352042000507969937513),(193,15348263095205009743903),(194,21104030006662124282079054351051431972),(198,1013430326641557663),(199,17114800357),(200,1013430876330254481),(201,16711950376),(202,11806335077677747380245),(203,8194702601991943144583627077574696),(205,1008889889078911009),(206,1139534415682830551),(209,106115288473640),(211,1967611628648458470773001598189588),(212,93091568025197764837515309),(214,9003056068993060544552),(216,140204713124069),(217,1031425481684066356),(220,118208037331068),(221,77077248964448146896814213),(223,37782510941183411803652118),(224,120960373202996),(225,74357940935334443680751763),(227,1139537163924217958),(228,250090486701993780275893706760),(229,1148554809278128180),(230,5192923322690312046675212768813097),(231,1008893187613794337),(232,1031448024693047511),(235,711654513232584737),(238,855785096552194183),(240,139102986625045),(242,1008893188150665249),(244,139103321989175),(246,136905574121598),(248,314474552489441284032781590545),(251,139104932274230),(258,5866753748655930482821),(261,16912425048),(263,1153045214094958751),(267,314474553005990655443782287404),(271,1008892088639037473),(278,69122431864739032602260797906915368978),(284,39553181642340897372229779220854316444263009894406),(285,95118829191208),(286,40878466845031459475914359228731555880),(287,125905692565544),(288,90718635196456),(289,125905154768936),(290,70126146939159054117806120),(291,1121531562514907176),(292,125905155432500),(293,139104932896983),(294,1026915284114505769),(295,1026924629963341877),(298,1148557009911996468),(299,9076667382909312073768),(302,1153058409375260712),(304,38387896201692564689485856),(306,100617059360808),(307,123709488111776),(308,1108012517094187048),(309,100616522227752),(310,127005875298344),(311,309517654655852330344134361124),(312,1108011966599970950),(313,1044961022799355956),(315,1040449171868319797),(316,9408879935012694573097),(317,1035923583015108649),(319,5030513005692728290866909575946281),(320,1040457421293019176),(321,16711360576),(322,134155519369363),(323,8486529200182671515712),(324,38387195256937462955900969),(325,19647258425753688349073437),(326,31133566403657354145243156),(328,2576106208142118839890548996939801),(329,9187302805305969246343),(330,117655865139289),(331,136901613223976),(332,73751264200036359472685117),(333,38388006895667805359087654),(334,7748321630426986422324),(335,74355727132373220223869078),(336,6789194543930004275240),(337,8560118009300832780328),(338,8449622215536330334361),(340,8560118009300832550952),(341,8560118009300698333224),(343,126038633730647414276530217),(344,220455974060076),(345,314466089824173472353328816150),(346,38388006751547119590703126),(349,948335822315793310938055499829),(350,136904298946775),(351,7261984144513478249273217291558953),(352,126035128849273409461723177),(353,405366852517666837),(354,69823399006939383589814312),(355,123709487816756),(356,127008962355252),(357,38388006895682650980753439),(360,68912572053590810693017620),(361,604184865318429929678664278057),(364,8412152194057900466201),(366,135254830145734),(367,136905708282040),(368,170158299238526597821617972763553752580104),(371,9335174033409237024953),(372,314471831225602389870454767636),(374,1396149973036736519),(378,1031448572635545640),(380,38388006895679900456771609),(381,5792966772361092284561),(382,76473118375285377283366964),(383,1121520017038614673),(384,16980574295),(387,136905708339296),(388,27203819665191654117556273),(390,5030513005692728290866910381350965),(391,136901614051368),(394,38388006981259840396443708),(395,139104932274216),(396,97318524297256),(398,16712015912),(399,11879686184),(401,14765154356),(402,12953460776),(403,136904835899432),(404,2576153250165031459983562138394644),(405,15638241320),(406,1365185175439622160390),(407,128108608659496),(408,11879456808),(409,15638257704),(415,7121271961105254645893),(416,257522661258232982507327135769),(417,12282388532),(418,12550823988),(419,12013690932),(422,136902151184436),(423,136901614297128),(424,1153058410180321332),(425,139103590686935),(426,1387141674136010772),(429,287228688692211925017509961747),(430,10268876852),(431,1121520017173307552),(432,7932969247588931018792),(433,101716839276596),(434,9002857885867223064628),(435,136904768167990),(436,103916265185332),(437,140754602959008),(438,309521582115032403515944443929),(439,106115287646248),(440,846777896022474804),(441,9002857885867223318580),(442,9002857885867223187508),(443,9002839868169239298100),(444,9002857882567748780084),(445,101717107744808),(447,101717106917416),(448,5111771392894879038907413972549684),(449,8377402720568368475406257415856166),(450,3210026233041367851037),(451,255046176753645897292802596905),(453,101715093651496),(456,125908511039621),(457,472950223541218124266982146088),(458,189669648482348),(462,1720444885033271358),(463,9150449853405433364521),(464,7084382990301290471465),(465,5699666614769359649473808560234516),(466,101717107744820),(467,136901614297140),(468,9335151495068658114694),(469,9445746398264686805151),(471,136904298405928),(472,16577388670),(474,2039910),(475,9298019304593834606645),(477,140204443902004),(478,1139537714687459534),(480,139103321710745),(481,983142),(483,1148554810553204776),(484,8486470648441861120040),(485,74356870952121120821756036),(486,846774597487591476),(487,48362825751357528080531601),(488,314473646274736963220564008998),(489,124825870961233410323308582),(490,1013416031379775540),(491,1153045214564720793),(492,73752998405684210825838740),(493,9445746395516645925017),(494,96718751479049957876867101),(495,255035295425001063863829135382),(496,14020097521897922011165),(498,1153058409375260724),(499,7674552683927042113669),(505,75567051060247575357587496),(506,4611978784842451255318),(510,28413003779731520200318995),(513,77378373754336014173110312),(514,37783433336941040000999469),(516,983104),(517,574473698252265859756737200168),(518,15237582629110666403887),(519,9002853371271070253108),(520,139100906020916),(522,106115557072948),(523,74357461333504272507281448),(524,84628054184645643940839441),(525,127558718431396),(527,80274080735272),(528,8301904129062719234088),(529,1153060607593127988),(530,139100905775156),(532,7121271975399778410649),(535,633902075427069407784795840552),(537,828762947488784520),(538,1751935993403244575),(543,309520072249205631669158510624),(546,140754199961652),(547,1148554808070226079),(548,86871619854359),(550,684615321202122776),(551,106115691282591),(552,127008962355240),(553,123153423212569),(554,9445881510652964102334),(556,1121531562715979828),(557,8120999977),(558,968387732626989209),(561,1153060609405583580),(566,1148544913942257870),(570,1144019320927789214),(575,609136623815170812868958421032),(577,314474552378630200908149293088),(578,11806488200064608370720),(580,1031427681042202664),(581,2039872),(585,547207885371119329798991085599),(587,134155116716180),(588,77682819070744939690401844),(589,125907839983764),(590,1121496922797932596),(591,140204443901992),(592,828746454143115304),(593,77379554359467530467352616),(597,38388006918185803495940137),(602,123153691910169),(604,609133602644441514852582883474),(605,631412290081838163164841181236),(607,127008962027560),(608,2007092),(609,1148544913673281576),(612,1139536065151516876),(613,79169199677481),(614,224306412503116),(616,16443547700),(622,120960373170228),(624,134698496884788),(625,703177750449056501326776868884),(630,83571004678233),(633,9002857885867558862900),(635,1103508367442895054),(636,1031442522436575284),(638,1022632168259496368033604354070),(640,7261974179028521453763783190454304),(642,846777894210412596),(643,115461875507252),(644,118210654576692),(645,1148544910853832744),(647,16980385985),(650,9002839868169843277876),(651,139100905914420),(653,76775866167856072209104948),(654,136901614051380),(656,93696436884977388666396697),(657,74357940935341591244529716),(662,9076626847213594787892),(665,689132116713570344),(671,14161658060),(672,55616491349509745386070056),(673,9408668240540165390376),(674,1022418281489924148),(675,136353803870233),(678,14765555860),(680,8449437548705657290792),(681,633900262296643962814129111226),(682,140754468184116),(685,4990047223805073543605530114949160),(686,140202430685341),(687,572005537026596895),(688,968361341596360756),(690,1139547610023649437),(691,314474553190408538990240464925),(694,122060220711062),(696,107599010100150317097590829),(697,1148554809277931677),(706,140204712501300),(707,126035128804232467466305562),(709,15302025268),(710,828760199649271860),(711,2576175535806817837663254319800352),(712,42540427889220429376047691204699529257),(713,1153047412648288296),(714,1062975419294580776),(717,77380661425344924375326928),(720,314474552784620701765276704800),(723,189666963800068),(728,77379554359468629978980392),(729,139103322218702),(730,9445881507353959432352),(732,14094024110882599739447),(733,309521886338902306918628737060),(734,9002839860471919697972),(738,8486470652292165214248),(739,38387896201692564555038751),(740,84122438541352),(747,42207532655818064186526380050776989832),(751,14093884496543895789647),(756,1153058408234164276),(757,1139534415212519476),(759,1035946124077375622),(761,828760198978150452),(762,968374534258720808),(780,28413003779743065273737235),(785,120960708714548),(788,1121496923536334900),(792,1711436585126035516),(796,9408636702147627589684),(798,1121523861571182644),(817,1112492474402897972),(824,1139548159778988084),(825,13208422760010325221414),(826,83571004612695),(828,628947897897719350260078379060),(830,16980295801),(831,9408979010358151995444),(835,140204444524728),(844,103366958029716727928135687),(850,1153060607593136180),(860,122060220588185),(865,10330573015638421454853),(867,314474552304843223513463783446),(868,1044961019980455988),(874,6789226061979496546436),(883,6789122479188066156560),(884,9187505484881386831924),(888,75264229399608302966571060),(889,1121520016703365172),(891,103366442246196),(893,1031448024357421262),(894,232759326963709246562770296852),(898,609140250887782074881311670324),(906,36573843430019112808931369),(907,1107986124318646324),(910,123709756219444),(912,140203236532443),(941,950360687451996212),(944,100616321048628),(947,68727597752361),(964,1139547611433074784),(965,9445872513349783945436),(966,11437553318590417354790),(971,140754200363192),(972,125908846583941),(979,8191322755906690662532),(981,172884213834873389421061598962583697866781),(991,139103322169532),(1001,9335160512714548895894),(1002,12618009843414641926169),(1004,1112490274037334068),(1006,765085332285368784425711026229),(1008,19647332212729982784610326),(1009,1013428127618293917),(1010,314474552710815711071929016361),(1018,140204444524769),(1020,5866771763054439981108),(1022,140204712927451),(1023,4685909879623765975069),(1026,15385147560757058314260),(1032,314474553190408538990240333853),(1038,17282053248811273806551123588829839368),(1041,4686035998006323879967),(1042,11437553313091718209561),(1043,216055242866692),(1044,1012719580189832888189985226777),(1045,1860020734655873062),(1046,213858904293420),(1047,222652312633348),(1048,3318039),(1049,1153045214296391840),(1051,140202833731774),(1052,2576121064631553076641315351355433),(1054,3547445),(1055,240188780625143531241661005846),(1060,1139544860908855470),(1063,1139537162514931817),(1064,127008492937366),(1070,1153045214363123871),(1071,3514649),(1072,3547417),(1076,3416349),(1077,1153060609606779068),(1078,1026920778719494198),(1082,3547423),(1085,19647258425752038611853334),(1086,3186983),(1091,11806208974137992618001),(1092,3481897),(1098,222105241501740),(1105,38385793119740276106379296),(1108,2140029502323630850052),(1109,136904298405940),(1114,3547447),(1115,216060075294796),(1117,222657145061452),(1123,3547457),(1127,3318085),(1130,2576175539736011340464121482543136),(1131,1098998169940377748),(1132,124809335308436),(1137,17181941979),(1145,3514711),(1149,1148541614467727495),(1150,9076870068535266394247),(1151,8458398706495535807934369781587988),(1153,9371954918371362455710),(1155,139103724937380),(1161,3984960646211910934569),(1162,3416421),(1163,3449189),(1164,3481957),(1167,31133566412661804285370376),(1169,140752589611168),(1170,3481959),(1173,126034354072493372836585513),(1179,11437445230550093045801),(1180,125352446599209),(1186,11437373174605322534943),(1187,1153060607928795284),(1192,93393320049403090404974596),(1196,3137845),(1197,4686035992508094652447),(1206,123708212748441),(1214,1032473428561901739074327486470),(1255,1012719580189832881592311422996),(1262,1148557008838598839),(1265,125908510998661),(1270,11363649245956488470569),(1271,3925366737142203519918128264212097813761589280),(1272,1099003663337177220),(1273,250090184470570409514183761951),(1274,828746454008922145),(1275,136905708314817),(1289,38388006850631808145678353),(1325,93695551328666361425813529),(1328,14093884496544365289527),(1330,3383607),(1332,14093884498192760234015),(1333,3416445),(1334,2535588435190149223542019976560672),(1341,13023973324872827199510),(1344,12617996333166656643094),(1346,1153060608667254932),(1348,126035128835757662777286697),(1350,1153060609539743969),(1354,3383679),(1355,2576175539736011340463570250334263),(1357,87421443301508),(1361,1153061706232332447),(1365,1153058410180575358),(1371,140754200477928),(1372,1040457422702567571),(1376,189671796228172),(1377,2548021),(1380,1121522216464916676),(1381,240188780772721979183956623392),(1383,1139547610023649464),(1384,9076811512392851906713),(1385,119860794851473),(1386,14631444625),(1388,11437526309637506654246),(1392,2629943),(1397,134154848600212),(1398,1116976830227611700),(1400,3320765255823988736044),(1402,1153058410180829368),(1417,77078282130749906077515828),(1420,8560329705974398599375),(1422,314474552489432272435614580767),(1423,8120893493),(1425,14832746653),(1427,3416373),(1430,140200551833772),(1432,1040455223410835663),(1433,136354474958935),(1435,1013396238090027144),(1437,140752589529248),(1442,63473212974271282773984560858452705324),(1447,77380550686333686760734917),(1449,125352446533719),(1450,1013431975908974737),(1452,1842001386330562566),(1453,1108009218089869462),(1457,100615582834820),(1460,127007486173270),(1463,11806488200064071442464),(1466,945889557857517472536567668761),(1467,115154464449364470780436548),(1469,309521886338902304169849552916),(1470,10000318516),(1472,17249017980),(1473,10268876934),(1476,1121498015665127448),(1480,287221736446443471758726299680),(1483,8707908163813708087502),(1486,1153061707440578720),(1491,15301812312),(1494,38387896201690914952200230),(1495,31133160660864922755940356),(1498,100615985537171),(1501,11363716799950899028004),(1503,103367843486943064869191750),(1507,139644487065687),(1508,2810167),(1510,11437553318590417379366),(1513,14020097521899197399100),(1514,1108003719121936531),(1516,240188780772721979184090939424),(1517,37783433390982034291671069),(1521,1153052362061512877),(1527,309521886338974364513270726688),(1528,125909182554260),(1532,136904768413849),(1535,140752589160607),(1536,136904298455193),(1537,77380550686333686760472748),(1541,14130777965446639697951),(1542,9224480056518695641235),(1543,1616826354777866278),(1545,126459139006569),(1548,114861087508177387602452557),(1549,140754200477880),(1553,314474553190408538990575878175),(1554,2531609),(1555,1144014365272825887),(1557,15237582613718174720022),(1567,106390084249006641569308697),(1568,139101174472756),(1572,217896187293743957622208512008),(1573,4219253766397522424581977686638737),(1584,29319845718411576177057817),(1585,1044961022799282309),(1587,139102315061401),(1591,963857191877664901),(1597,118209782145156),(1599,79167588868105),(1602,9076694401758298259591),(1605,11437373174605322559519),(1614,13154549853),(1617,16711688345),(1627,126451958226985),(1628,1153060609606852796),(1629,9076843046387410083975),(1639,314474552378733797443608436758),(1640,314474553190408551085539557407),(1641,1135012671898640540),(1643,12483698833),(1656,1720444885033402430),(1657,14093884498192089227295),(1659,9298194926832661831741),(1660,138548934615101),(1662,1148544913942167758),(1663,127008492937414),(1665,14093884498192089202719),(1666,11437373174605322436639),(1667,140202833797270),(1669,138553766912117),(1671,140202833838287),(1672,123708816654469),(1673,100066161860671),(1675,287228385649131817761157406740),(1677,1153060608666992797),(1678,1144037465621373086),(1681,11363649242107862032389),(1682,1040449725516660871),(1683,9445881522749001416894),(1687,13208364209366676987945),(1692,1396149973036507155),(1694,108313439338637),(1700,108202698242202934377373737),(1702,1720444885033402462),(1704,122609976574111),(1705,1823973793681547270),(1706,123708817023136),(1712,38388006895679900658098201),(1714,14020097521899533074492),(1716,405368501919383568),(1722,123709488029855),(1724,1396146124343336982),(1727,66527433596953),(1728,69219120722229034256801932),(1729,17114833101),(1732,107598678076773038438522948),(1735,96718751479049957876768785),(1737,12819341489),(1738,7748194933777994114737284432904236),(1741,309521886338924840862033125405),(1742,314474552489409746191140593681),(1745,108312969494662),(1746,11806479192865621934111),(1748,178125984538633),(1749,14942047361034562379782),(1752,1441187618040832017),(1755,1148557009711014095),(1756,9408974512256620175567),(1757,140754199961753),(1758,136904567431383),(1765,1819489987478298665),(1771,127008962437172),(1776,13208332683068297371689),(1779,38388006850631809420746777),(1781,38388006895662306659917849),(1783,1099003667498041476),(1786,314474553190408538990576066592),(1788,140204444647656),(1789,314473646274561299195126587417),(1793,136345952133145),(1795,130307430326404),(1805,14020088513050138124341),(1807,15101305038),(1812,139103322013844),(1813,1153060609606852828),(1817,1044961022799061125),(1822,2109588495873503591856173706559505),(1823,38388006895680449608409117),(1834,547198817283647986721762836502),(1836,828750302635262087),(1837,20771540433842114880613154476613959702),(1848,100615985488004),(1849,135254360244374),(1853,96718751479049958212427805),(1855,134155184300228),(1860,1040449725516685447),(1865,314474552489265612859512143894),(1871,1153061707239112879),(1873,1153061709118496990),(1877,114852638899398225093468189),(1882,314466089676631050460145819670),(1885,1139548160517439645),(1886,139103322128532),(1889,1108003719927685270),(1898,19647332235249081641074710),(1900,14093884498192558989367),(1904,1108007568553951367),(1908,1139538264443338916),(1913,115457101809195093984813111),(1917,139102650605721),(1923,11806208975238779346969),(1925,11806488200064943775769),(1932,11806488200064943972400),(1939,1108007568822427783),(1943,7563957791726800871560),(1946,1117020816129425449),(1951,11437553330685045162015),(1965,887310291930628229),(1967,68727597703255),(1970,8121024565),(1978,8523251547150365376678),(1988,8301827550826086908040),(2004,14093884498193632993367),(2005,8389599320),(2010,66528238903383),(2012,139103322169540),(2020,1139538264174731440),(2022,139103322169492),(2024,1031448023820116116),(2029,13134545706772720951337),(2030,178128199131140),(2037,8301904129062719357064),(2040,725163654659670032),(2043,139103322169477),(2044,8121024613),(2045,66526963474457),(2047,38387859353256356462649382),(2050,1121530463204860088),(2055,314474552378733797443809763353),(2058,11363649245956354228265),(2062,1842020078028251140),(2063,8389599336),(2067,1819524072808636460),(2068,125908846616709),(2072,55617340012335922936791142),(2073,93091014645392451370721300),(2082,1153061709118496958),(2085,1099008066954502340),(2086,1819489987813892140),(2087,8301863596116719902868),(2091,107598678076772488547999780),(2094,84628054391823321830498329),(2097,140202699489439),(2121,79169199546393),(2123,139104932921528),(2125,1148554810553598177),(2138,15101280465),(2140,53198602834803988945272968),(2163,38386863053417298511839264),(2164,139104932864184),(2180,9445777915215942647983),(2193,1022421581367271574),(2201,16980353230),(2206,66526963753013),(2212,139103321825437),(2215,66526292385817),(2221,123151275712537),(2224,125908712800453),(2229,68916446482411162749247630),(2231,16980385952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728311 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ba042c0851705 0xdec09181fd176a 0x11942eb416f81d2 0x62e195824482eb) (w 0x349a0ccc5291895 0x173405241a58ff6 0x1e845ed40a58ebe 0x6de45d8af1209a)) (q (w 0x5ce2f281730b0d 0x1947c480850619 0x10ca042c2090662 0xdec104904f01ba) (w 0x76e08e85c8838b 0x153a100c1d90289 0xa1417d421d8a7e 0x45ac003876316c6))) (q (q (w 0x85426784d30a32 0x8ce074896d16aa 0x286a06ac1ef01a9 0x8bc0284037806e) (w 0x2864651899a80a3 0x2b2c0838142845f 0x46c06c414397b2 0x140426641fd83fa)) (q (w 0x216448589211052 0xa0c4c642358af2 0x9160048a1a846f 0x96e4de8ca31305) (w 0xad42f181f50055 0x4241fd8de7201e 0x1bc0be80aa8057 0x2364564406180c2)))) (q (q (q (w 0x11a422384d522c2 0xb9a037c80102f6 0x2adc2df87331c56 0x8f414f40aba1d2) (w 0x107c19882ab02ea 0x258c5ba8a1c82eb 0x148445988b511e6 0x6920bec2450812)) (q (w 0x6962188d1320c6 0x288c18e875903d9 0x22b20bec9fb02fa 0x14843ce81ed80ba) (w 0xc7405541f587f6 0x2ae0be8a23144a 0x37e439b81f5144d 0xc741228759156e))) (q (q (w 0x27ec05584091446 0x2ae511831d04ba 0x28944fd81090569 0x288c12280ab101a) (w 0xac4ff417d8812 0x28940be81f903d6 0x20648ad880d0812 0x289c51182450156)) (q (w 0xae51180ab1002 0x5f65118b810155 0x20bc39f800d07e5 0xc22006c1970732) (w 0x231c4b084870bbe 0x20fc2b188f511e6 0x11c06880c9175e 0x23542d2843f0f3a))))) (q (q (q (q (w 0x1cc21b83fb0ea2 0x41c00640c98bb6 0x456c06480fb01fe 0xac1da834f0ede) (w 0x10c451180ab1032 0x10240be85db00e6 0x2ac40c8a1d048a 0x3cc030400d9446)) (q (w 0x66c5da81751ce2 0x340e9821f03ca 0x102418e81410012 0x1dbc05588191002) (w 0x289c511802b069e 0x3651180ab1002 0x914015c04f13f5 0x2872027c4090786))) (q (q (w 0x7d2030ca2521d2 0x206460d89fb0e6e 0x13c0308759143a 0x3420484770742) (w 0x13e51182450282 0x2ae5138687143d 0x914055807b13f5 0x288c02983a1009e)) (q (w 0x13e1e18141001a 0x43a03dc20317fd 0x20342e68d1b084e 0x50a055c6bb1446) (w 0x1ac1fe829100a2 0x176c2bc81f907f2 0x287c05589a681a3 0x612079c00d0157)))) (q (q (q (w 0x2ebc266822b0da2 0x169480e882f112a 0x3fc0838441086e 0x1cc46a843f00a2) (w 0x28943a883fb0192 0x1ce2ed857903f2 0x17341ad88ff0459 0x1d4c118868f0232)) (q (w 0x288c40680f3134e 0x176c2bc81f90786 0x914006840901a2 0x9141e1800d00e6) (w 0x8345ff40738812 0x3c2c44389bf12e2 0x2c41f582af1182 0x1a2c35385bf143e))) (q (q (w 0x344068789143a 0x1024511804f0ede 0x1a9c18340c980e6 0x2ffa079ca1f01a3) (w 0x83450e89bf1032 0x230444389bf12e2 0xfec0068a1d0582 0x288c027876f01e6)) (q (w 0xfec6f380f30d1e 0x102403980c9144a 0x1dbc00682450786 0x1352039ca23009e) (w 0x7544d240c99b02 0x1ee40c807a81ff 0x20dc36f8be31659 0x43e0398a26820f)))))) (q (q (q (q (q (w 0x274402890b187d 0x10fa04ec1f9019e 0x176416141198baa 0x8d44be892b020a) (w 0x3140378a1f0d1e 0x269c59184d7076a 0xfec08c800d013a 0x13546c18a250ea2)) (q (w 0x20040bd8469088e 0x7e4511804f021e 0xb42037c2450812 0x14bc03b84a70192) (w 0xe8c4e78c7f11a2 0x269c591806f05c2 0x28941fd8051013a 0x111c26a84d71b06))) (q (q (w 0x34122846902f6 0x200420481f9076a 0x1be511804f021e 0x21d40d78da502ed) (w 0x20fc47a84ff118e 0x2ebc26688670faa 0x4645ac85a50006 0xfec0238e5b00a2)) (q (w 0x269c0528a250ea2 0x177403581050c32 0x50403789bf0892 0x91402783b5001a) (w 0x288c087840903f2 0x269c63f81c88007 0x345ff8573041a 0x11e51188010812)))) (q (q (q (w 0x33c82e8c252065 0x106417f897080a3 0x269c2e082af10b2 0x11c4df844900a2) (w 0x2adc4ee8a2507f6 0x1a3c5138801143a 0x34122814101e6 0x1dbc03983b50812)) (q (w 0xe0018a23009e 0x39c2958e1f0c69 0x1dbc2348601088e 0x10d424040479032) (w 0x52c3598da91196 0x217c46090570ae2 0x22944538b271232 0x1d4c0ef828d06aa))) (q (q (w 0xfec320868f0462 0xa3c01884ca80a3 0xabc687888509aa 0x5244d385c1092e) (w 0xfec02880c5019e 0x8c434789dd144a 0x112450f8759156e 0x10240068141137e)) (q (w 0x11c3fa8819076a 0x456c3b78073144e 0x288c0278003048a 0x3607481fc8007) (w 0xce41ac832d1775 0x3600689a28063 0x11e4cd8bf91411 0x227c2cf8a951b29))))) (q (q (q (q (w 0x9bc80a85bb0d66 0x1d440048a1b0bb6 0x13e118879d07f6 0x2efc10b8a8911d9) (w 0x101402787250676 0xfec0048a1b0c82 0x14636886d30f3a 0x3b641fd879d0575)) (q (w 0x288c001823680d7 0x245e38a1a80df 0x263418b8a2480e7 0x263203bca230006) (w 0x1ac513409d8006 0x27418787950e6e 0x1bc5118759063a 0x32035c07300ee))) (q (q (w 0xc3c5fc89bb1b36 0x11c4c688230f3a 0x1cc03b875100d6 0xc511831d00de) (w 0x36511831d005e 0x32e443585cd1359 0x22fc1ee803107d6 0x29943cd8713164e)) (q (w 0x12dc5d6810d115a 0x20e421e8eb50f1a 0xc50d8339144e 0x203400682590012) (w 0x173404f402f9446 0xa240e6800f08f6 0xbc51387530c8e 0x288c03783c3101a)))) (q (q (q (w 0xbe512800d00e6 0x272018cdbb13f5 0x2894511802f03ee 0xa402c8a48805f) (w 0x221400840479446 0x4541608951123a 0x11c3f28a268023 0x287a02cc7b70812)) (q (w 0x1ae4fd8bf90d4e 0x20c419e81171501 0x144813804f096e 0x4b46a6839d0bbe) (w 0x176c411879d080a 0x240018a1b07f6 0x2574513868f0c82 0x1a3c16088c111da))) (q (q (w 0xfec04e83b500d6 0x288c0178059046e 0x23a017c00d0006 0x27ec3d48d83034a) (w 0xfec0088bba809f 0x27ec12c804f144a 0x287c1d987530462 0xed43458a0b131a)) (q (w 0x1da40c78df91556 0x1d6401787d71002 0x288c02980091436 0x2a32006c00d0006) (w 0x2b0c64540119032 0x28f44f989c6805f 0x2450d8a230052 0x36dc3fe84d480a3))))))) (q (q (q (q (q (q (w 0xebc4c640739b06 0x23e5118003143a 0xfac079891300a1 0x2a144a387370d62) (w 0x1bc8b7815f1d7a 0x2742df80110782 0x287440c8a2500c2 0x96a028c08f1446)) (q (w 0x288c50d822f0abe 0x7b2030c0090006 0x3cc3ce878d0e6e 0xce45118759144e) (w 0x1edc023825907f6 0xbc4e6409f811e 0xfec04f800f13da 0x2746008061008e))) (q (q (w 0x23c02887b70ea2 0x3450e8a1b1446 0xbc4df400f8012 0x8c41fd8c011776) (w 0x282c4c68a250ea6 0x37e403980f3063a 0x1d6450d800f0ed2 0x24001800d143a)) (q (w 0x2572007ca2300a6 0xbe1fd8cf30582 0x206400780311319 0x288c001800d143a) (w 0x2a5c31082608007 0x1dc3a8879d07f6 0x176c0378003087a 0x286c51183af143a)))) (q (q (q (w 0x27451383670012 0x3f72006ca23063a 0x245c7ed9057002a 0x233c5e98b7b12a6) (w 0xe7421b9027042e 0xb04202895d1f52 0x3e11886410d1e 0xafc1ee80ab1449)) (q (w 0x24544448925117e 0x22b44588a65164e 0x10f400683c3126e 0x289200aca2700de) (w 0x288c04e801503ee 0xed4007806a802b 0x1d443ce805907f6 0x288c51385db002a))) (q (q (w 0x1bc00680091436 0x27ec028800f813a 0x3c50e88191b76 0x27a00aca23013a) (w 0xc50d8047070e 0x1edc004800f001a 0xc6037801507f6 0x3004347802f1375)) (q (w 0xc450483b500d6 0x287440c8dbb002a 0x2450d8a23001e 0x3604e806f001a) (w 0x1d6450f804f1449 0x36ec24f818f00de 0x1da41da809d1002 0x287a007ca23001a))))) (q (q (q (q (w 0x127c0c789fb070e 0xed404e88011b76 0x3400180091436 0x1bc00783fb1446) (w 0x263bc80748007 0xe5a006c1c7148d 0x2c7c001400f84ca 0x3fdc63d87d2802b)) (q (w 0x16fc0ce402f8ef6 0x207c10d89228063 0x13e7b28002808f 0x9a45cb85b71091) (w 0xccc05d86430d76 0x3c62028c75f0eee 0xfdc001874d0352 0x18605d83bc80b3))) (q (q (w 0x1d7482585b30b21 0x190c34d89070d76 0x9e2035c8130176 0x1a6c2928455020e) (w 0x152037c80719fa 0x28745058a2500fa 0x78202ac0030afa 0x5fc50d40738b3a)) (q (w 0x1ce039862480eb 0x289450e80e1134d 0x1ce039814c80ef 0x1ddc32180bf22c1) (w 0x89203ec75f1f72 0x248c7e485fb0662 0x1324409803101c2 0x1f2047c53d0d16)))) (q (q (q (w 0x14f4598808f005e 0x1545108a2508ee 0xc00a857d143a 0x32017ca1b009e) (w 0xbc2ab800d84ee 0x1ac49c402f8006 0x1e0c3c0857d143a 0xbc51080030e9a)) (q (w 0x453c001402f944a 0xc017800c80ab 0xbe7fd8002801b 0x1ae505850f1439) (w 0x11dc50e8353011d 0x19f4027802f00d6 0x1a443c0402f8006 0xbc001874d00fb))) (q (q (w 0x3eac006ca25001a 0x269a017c0030afa 0x83a023ca0b008e 0x286c50589bf103e) (w 0x27ea04ec02f143a 0x287404fca0b00ae 0xc8a7809c814b 0x2960528002813b)) (q (w 0x27c225836d008d 0x3450e80031436 0xc03a809d005e 0x3eaa04ec003229e) (w 0x17b409f40ab8af6 0x98405fca6b0bce 0x77c78584431182 0xc06783fb0e9a)))))) (q (q (q (q (q (w 0x2da426a40c98f3a 0xb7410181391a22 0x269c2fd812f0eee 0x31450d8a21137e) (w 0x384064807481c3 0xbc00687b70006 0x33c02a809d08ee 0x153c29284f681c3)) (q (w 0x17ec3f185c10a7a 0x32450d89bf134e 0x31404e802f001a 0x1540708667019e) (w 0x287402a800300ea 0x2fc46040c9805e 0xc3a68f0b0652 0x14c484940bf87f6))) (q (q (w 0x1f8c6ba89fb05d2 0x2fc50d89bf134e 0x2fe1fd80030e9a 0xd5408886491689) (w 0x179c54a8b2714d6 0x308c45f88c109ca 0x9422183291eca 0xc1fd874d1e16)) (q (w 0x27ea012c1eb0f3a 0x9450d89bf1aea 0x1d3405f81eb05d2 0x3241fd802f0006) (w 0x2874006809d00aa 0xc02a8075005e 0x962bd8782801b 0x138a006c00d1319)))) (q (q (q (w 0x28c50d402f8b56 0x1560018c13001a 0x144c0b881270989 0x1de40048281082e) (w 0x2d6c1524009801a 0x28d4515812b0ef6 0x15600680550012 0x98c6918db1008d)) (q (w 0x22d441e82ed104e 0xe745d68963118e 0x47c3d389710ba6 0x17240318065015e) (w 0x1e74225800d0672 0x11e47b887d11f2 0x1682031c3311f11 0x68c7f5409d83c6))) (q (q (w 0x18c4b8809d1416 0x1e0a04eca1f001a 0x26404e80470afe 0x287c70f854f0e5a) (w 0x2cc434581410e9a 0x289c3bb8ad1137e 0x289402a89fb00e2 0x14f47448b831f9a)) (q (w 0x28740018a1b001a 0x8e2023c0031826 0x1645e682ed0002 0x253446388b5081a) (w 0x10c3588d6512ae 0x1f741ab83590452 0xc3a6843d07f6 0x63ce83390c8e))))) (q (q (q (q (w 0x2042d883b70945 0x340d18325103e 0x1562cd8ea28087 0x2e0c0058bf10385) (w 0x114429e82b91d12 0x9a405d8763097e 0x287400687770c86 0x99a023ca1b008e)) (q (w 0x11c51040598442 0x172419f800a808f 0x26606c811f0252 0x1084251824f085d) (w 0x2760d18325103e 0x3d92057c0a313f5 0x262023c003008e 0x17f402a40998346))) (q (q (w 0x26400640558a4a 0x17244fa81448133 0x49c08e89bf1706 0x27ec1bd8171038a) (w 0xb4512800d07f6 0x2940238a1d0006 0x255c06d8088814b 0x2eec50f86491c36)) (q (w 0x1e741fd87dd0f02 0x10f400180470e9a 0x11c001802d144a 0x35541d583d68113) (w 0x3205fc221103e 0x28740448a0b013a 0x289a044c0a50fae 0x27ec01ac00d006a)))) (q (q (q (w 0x2962618a26813b 0x201c6dc81d31065 0x26fc51380410e42 0xc01680a5144a) (w 0x2874044809d0666 0x202c046409d808e 0xd44fc8a09011b 0xc044802d001a)) (q (w 0xd604e8047143a 0x282c046c08d144d 0xc1be802d001a 0x2874044809d006a) (w 0x45124035808e 0x11c016800913f6 0x282a004c003006a 0xc01684510086))) (q (q (w 0x11c50e80350ec6 0x15423640098012 0xd41978a27100e 0x5a2004c009143a) (w 0xd6006816501ba 0x59a004c0091441 0x27ec1bd812b058a 0x2bc50d40439706)) (q (w 0x44f40044055801a 0xc02a86670113 0x199c044800280ab 0x27600180750113) (w 0x1d341ab809306b1 0x24e00681410006 0x1f842e980fb10a1 0x3bec4d381f30196)))))))) (q (q (q (q (q (q (q (w 0x5414a8a25143e 0xc3338009001a 0x29602a809d087a 0x1684324861f0629) (w 0xd5c58f8781143e 0x1d3405283fb0fba 0xc19c86670012 0x29602a809d087a)) (q (w 0x3a2458c83a91449 0x5414a853d0002 0x2943b18643065e 0xc3338009001a) (w 0x34a000c09d00aa 0xba445f803314ca 0x1ffc1ee87e11146 0x5043a681f307f2))) (q (q (w 0x10f40018339001a 0x15689e80028067 0x262052c0011415 0xc14a89a70426) (w 0xc58f8099801a 0x2be05286670012 0xa5454a83610b71 0x2bc1f08fab129a)) (q (w 0x27400186670012 0x2600680a50346 0xaaa04ec0891435 0x2bac4f8801d004e) (w 0x2e0c512875f00a2 0xccc1928a1b012a 0x2940d180090112 0x28c4fc4009801a)))) (q (q (q (w 0x2540214051941a 0x2240048051013a 0x52000c00d0002 0x16d2004c003052a) (w 0x201c104885d1676 0x125c5ce9160802b 0x269c0e980c512da 0x26fc1c280411a2e)) (q (w 0x304c3b18807002a 0x289c51283fb009e 0x340048a1d1416 0xc01680010e9a) (w 0x567af80028013 0x15450e808d0019 0xc1be802d0012 0xd2004c00300ea))) (q (q (w 0x106006843303b6 0x2d8c2a191230359 0x1d8c41b8e1f0f32 0x149410e404386f6) (w 0x164c20d815d0c66 0x10c596823f063e 0x1d8c403837b0082 0x1a2c60989fb144e)) (q (w 0x3400a8a1d009e 0x289400480030002 0xc03a8003005a 0x172454d81628013) (w 0x3a42e082852052 0x10e00682090ec6 0x484045827d0315 0x21403183311536))))) (q (q (q (q (w 0x269c06a897100ca 0x13c60989bf0086 0x43be800d12b6 0x28744fd8a0b0006) (w 0xb45128009002a 0x256c4df40158006 0x108401a8a9b13f6 0x2402a8a1d0442)) (q (w 0x289400680150346 0x26fa00ac003005a 0x74c0e28a0b028a 0xdec020821502b6) (w 0x2402a8a1d001a 0x84c0204051802a 0x15044b84041934e 0x269c13581f11706))) (q (q (w 0x48c0b78429040e 0x10202ac00d06f6 0x176c02a89bf1c7e 0x341bd80030aee) (w 0x2402880a1143a 0xb4512800d002a 0x2982004ca1b0006 0x5fc00440158cd6)) (q (w 0x238c1ed40418006 0x340dc89a680a3 0x242ab80330012 0x18e004807700ab) (w 0xba400985a70afd 0x7645c8825f0216 0xfe458f828b10f6 0x340a0874d00c6)))) (q (q (q (w 0x154023843d0672 0x4e00180090aae 0x28744df881300a1 0x3402a8013144a) (w 0x4e50589fb0012 0x12467889590125 0xce41fd825f0cd6 0xa6c0198a21087a)) (q (w 0x13c00080090aae 0x3a47e840338026 0x304c4d38a1d0a7a 0x3400480030002) (w 0x22fc33580e48093 0xfec024813d0516 0x242ab8047087a 0x26fc0218a1c808f))) (q (q (w 0x35404289708087 0x26fc0928043134e 0xcc0238c13143a 0x24000877d001a) (w 0x27ec009804f0006 0x240388a271416 0x213c51240138006 0x4c0008003009e)) (q (w 0x26fc02e81828067 0x14f41b08763080e 0x2c7c3c08c130132 0x243a680330f3a) (w 0x3400981a30002 0x2872019c0410006 0xcc006800900b2 0x16a009c9fb0026)))))) (q (q (q (q (q (w 0x12bc11383190cae 0x34742a580e908e2 0x1b5423f87310692 0x9ac64281bd1206) (w 0x39cc2508ec30792 0xd42f785c50d72 0x1c4000861b0a7a 0x4ac3bd837b0006)) (q (w 0x2874004800d0026 0x2d6c1528c128067 0x1dec00080030066 0x2400680130256) (w 0x2542f74033809e 0x4c0048001001a 0x349465b40018066 0x4a400080030a7a))) (q (q (w 0x12f422e4009801a 0xb4c55c91608027 0x241c887630016 0x2ec321868b001a) (w 0xc0278cb71272 0x19f451240098002 0xd60048a1a8067 0x126a020c0bf137d)) (q (w 0x125c8b0404381d2 0x149c11940478ec6 0x2433e40498b82 0x3d7c01a40518006) (w 0x1560018051144a 0x282a02ccff10dcd 0x289c255895b0082 0x28943488cb700de)))) (q (q (q (w 0x4001804f00a2 0x2402a8a1d006a 0xc0278939001a 0x10c10e40418002) (w 0x269c2ce804901d2 0x284c1008cd112e2 0x282c1fd80350e9a 0x289402089fb00ae)) (q (w 0x1bc513876300a2 0x2402a8a1d196e 0x340018001009e 0x1c0c88068806b) (w 0x170459b8497008e 0x1d8c34580e912da 0x48c65b87790c86 0x26fc104804113f6))) (q (q (w 0x4001804f006a 0x1e0068055143a 0x38cc005834b0185 0x14434581631976) (w 0x1de4321806f0ec6 0x1044fd8123196e 0x13c01a89bf0412 0x15450e80010006)) (q (w 0x2172004c00d0012 0x23f48b0818d0dea 0x3b45c182d30122 0x26fc10480070012) (w 0x32dc3218779006a 0x15450e868b0ec6 0x13c006804113f6 0x13c49c80010006))))) (q (q (q (q (w 0x3ba2000c0010006 0x90c195838b0a8a 0x17847ff40038002 0x1c54258845d137e) (w 0x27ec510843d04b2 0x451286232266 0x1c45138007996e 0xd7403080031416)) (q (w 0x289431185b7002e 0x1f641e540038002 0xd74121838b0a66 0x2600084f90a7a) (w 0x28942f580031439 0x2f5400540038002 0x363bb8e89097a 0x1dec01ac12b0a35))) (q (q (w 0x41ae80710006 0x14743b684988007 0x288c020c0010bd2 0x3aea001ca250006) (w 0xca021c001084a 0x20341a840038006 0x11e0008a230067 0x11a019c0010065)) (q (w 0x2894001800109a2 0xae400085228007 0x2ec13482f522c2 0x13443bb86430592) (w 0x205407c40498002 0xe001898c809f 0x40c085490799 0x2b64389801480a3)))) (q (q (q (w 0x22fc5328a950f06 0x35fc02883eb1cf6 0x13c5054015887a 0x1d0c02189a7002a) (w 0x28742ca8a210e76 0xcac0248ee908a6 0xc12183530d76 0x4512802d00ea)) (q (w 0x6cc071800a802b 0xd0c1bf85f50aa2 0x544fd80438002 0x241a00aca250cfa) (w 0x1aec3bb80610152 0x32dc6bf40518002 0xc1a98a1d00a2 0x289433e8015144a))) (q (q (w 0x13e000804e802b 0x1460008297048d 0x3dc4f140558eda 0x5600a8a2280af) (w 0x287202dca250496 0x282c015ca210056 0x1a9c3cb83e5069a 0x40088029101a)) (q (w 0x5402d8a1b0006 0x6c45134003944a 0xe00a8a250006 0x135400585891e4d) (w 0x4627c87d90b7a 0xd741c580090c46 0x188c0a98010802b 0x26341ae838b0012))))))) (q (q (q (q (q (q (w 0x26000824309a2 0x412184d10029 0x286a008c00102a6 0x88c03340098012) (w 0x1b24151840b0556 0xcac192881f1246 0xdbc00882430092 0x9cc21640118002)) (q (w 0x56000832b0076 0x7ec0b0841f12f5 0x333c13080fb03a6 0x176c3ce843d1ebe) (w 0xfac50580010716 0xe2c1b88b330b7a 0x90c00184d106ba 0x265a01dc0010c36))) (q (q (w 0x24001803b1ebe 0xa8402281668077 0x12b4166800b007e 0x16f42838345085a) (w 0xdc43ad83770102 0x1edc268835d0716 0x263400082430006 0x260a01dc03b143a)) (q (w 0x5c1ea86750abe 0x265c7af8a1d0002 0x2401d801706de 0x163a004c0010006) (w 0x407a01dc40103e6 0x348b0403f996e 0x14f4744800b1572 0x11600084f90a12)))) (q (q (q (w 0xc022803f1445 0x1fe2022c0091436 0x3d7c511405b8002 0x23f2030c00300bb) (w 0x40a400584dd0e6e 0x1a2c26882850b82 0x18e0008cb70c86 0x7bc181819912e1)) (q (w 0x18dc2ce8df50ace 0x8044df82090bfe 0xb2403189a719f2 0x149480f8cb70db6) (w 0x2fc438e84d50f6e 0x4001874906ba 0x282c5118061143a 0x264c68009008a))) (q (q (w 0x24022c00101bd 0x17cc1a280148013 0xe2c12183710a8a 0xc00b87b706ba) (w 0x3d7c00140158002 0x1e02030c00900ea 0xc3a4806f196e 0x287403a8557144e)) (q (w 0x2600a800900c2 0x318a00aca650705 0x288a030c0010492 0x5ca004c98d0012) (w 0xa031c5370b46 0x38c1bb4065896a 0x1940044067868e 0x554532882480cb))))) (q (q (q (q (w 0x168c2d5866b117e 0x1e0478382610da2 0x33e40f58dfb1bea 0x1e7421e8a21134e) (w 0x286c03a8049058e 0x186c00187490f6e 0x4450540498002 0x461be80491436)) (q (w 0x22024c00100ad 0xa008c0650022 0x4600480110156 0x288a02bc00100cd) (w 0x3c9c00540118022 0x387c37d81d10646 0x3c429e80bb0eee 0x1a6c321806108a6))) (q (q (w 0xc01f8fab0002 0x28741638a1a80c3 0x42032c001134e 0x26511800900c2) (w 0x90c4fd87611319 0xd7401a40118002 0x27ea01ac0010ef6 0xfc00140618012)) (q (w 0x440008dd7007f 0x1e1a004c00900c2 0x364c0ee401181e2 0x9ac1bf82a3017a) (w 0x10c00840678002 0x6cc00580670d16 0x90c1bf848900ae 0xfc000834309a2)))) (q (q (q (w 0x400480611bae 0x462f085c68013 0x1162004c0091445 0x4004898d0d4e) (w 0xfe50d80090eda 0x7042b081791645 0x163a021c0010a7a 0x10c67c89a70b52)) (q (w 0x9640fc8deb137e 0x27ec3db8a21143a 0x2402480550052 0x10e0048dbd0006) (w 0x24024c18f144d 0x1c0420540438086 0x1f6432e80f519a6 0x14433187970e6a))) (q (q (w 0x13441218297064e 0x2401480030f6e 0x10c50d40518002 0x27dc505403f807e) (w 0x286c01f80090eda 0x10e23b8050807f 0x3cfc4c6851d00b1 0x3d4510800104b2)) (q (w 0x22d46ce80290312 0x1460008ef312c6 0x269c01dc5a90075 0x26bc67b8e7a80ab) (w 0x258c463805100aa 0x14601487b71de6 0x15600085c10381 0x287440c83511319)))))) (q (q (q (q (q (w 0x15202bc00100a2 0xa401580d10e6e 0x10c02b82f90012 0xfc00184d10012) (w 0x3c1a02ac001087a 0x269c67c838915c2 0x288402cc10904b2 0x1edc268805700aa)) (q (w 0xc0218029007e 0xe0008009087a 0x372c059804d1b55 0xf7c0d38c490bba) (w 0x9640848d13137e 0xc024403f83f2 0x299427e40038012 0xe00189fa8087))) (q (q (w 0xe001848b0011 0x2400186a70181 0x1c7c41540038002 0x10045ed8481117e) (w 0x7fc25d400983e6 0x41b940498002 0x1560008376809b 0x105202bc00106e9)) (q (w 0x41bc40618002 0x1a600080f480cf 0xda2037c00101c5 0x407b40778002) (w 0x22600084c0810b 0xd8a045c0010685 0x41a2408d8002 0x24e00084108123)))) (q (q (q (w 0x109204ac0011881 0x427040998002 0x2860008aec813b 0x2e22051c00109e5) (w 0x428240a58002 0x2ae00085068153 0x1452057c0010a11 0x41c040bb8002)) (q (w 0x30e0008516817f 0x2c4a062c0010a59 0x42c240c98002 0x1e600080788197) (w 0x35a067c0010b15 0x416c40d18002 0x356000858c81a7 0xd9204bc001012d))) (q (q (w 0x431140d78002 0x36e000862881b3 0x108a06ec0010c71 0x431e40df8002) (w 0x38e000855481c3 0x19e2072c0010ce1 0x433f40e78002 0x3ce00086a481db)) (q (w 0xb1a07ac00104a9 0x422240f78002 0x41600086e881f3 0xa72083c0010de1) (w 0x4379410b8002 0x43e00086f6821b 0x1c5a088c0010e09 0x45be41158002))))) (q (q (q (q (w 0x46600088aa822f 0x1d82077c00101dd 0x4060411d8002 0x3f600080fc8183) (w 0x1fa08fc00102ad 0x40e0407f8002 0x48e00085ea8243 0xe92093c0010e39)) (q (w 0x41d3412b8002 0x4be000851c825b 0x4d209cc00106b9 0x41ea41358002) (w 0x4fe000840e827b 0xa5a0a1c00105f9 0x400b41458002 0x526000838a802f))) (q (q (w 0x9020a5c00106dd 0x402f414d8002 0x55600081ca80bf 0x8ea0abc00106fd) (w 0x424e415b8002 0x57e00083ba82bb 0x100a075c00101d5 0x42fa41618002)) (q (w 0x5a6000825682c7 0x54a0b7c0010931 0x428541538002 0x3a607483ce8003) (w 0x520b8cc0b1a05 0x2b8452d401584b2 0x4f20b9c43d1e16 0x514567413d8296)))) (q (q (q (w 0x263408c8a2282eb 0x1c7c60786728233 0x1ac512417987a2 0x29e56a80a680d7) (w 0x50a0bdccd304f5 0x1ce411380670a52 0x1479a827104fe 0x37bc00c80af004e)) (q (w 0x4e429e80d92266 0x27ea002c0030112 0x27ea0bec51f0566 0x1e20bfc30307be) (w 0x1b8c15c4079a212 0x1e43e2870b05b6 0x1cfc048817f0286 0x309c0be814300ce))) (q (q (w 0x199c79a859d0fae 0x1a347fc40798006 0x1e44e289c90123 0x9c010800501f6) (w 0x2bc0a491331bde 0x2e4044813901b2 0x1e600186670a7a 0x89c37185290aa5)) (q (w 0x30c04987c70f92 0x37bc07780eb02d6 0x44cc09c853d0112 0x89a0bec00301b2) (w 0x3bc0a1816b0a52 0x4a46f78f3501fa 0x364899817d000a 0xc29e80890272))))))))) (q (q (q (q (q (q (q (w 0x11c7ff89fa800b 0x2c64344868b04a2 0x1ddc2e986db0112 0x44cc25e8cff0a7a) (w 0x1e04502412981b2 0x1a2c38f87131daa 0x19c1f581430022 0x4e404481290e86)) (q (w 0x2bc5ea8e891b46 0x14f43bb8ec301f6 0x44cc25e8cff0a1a 0x19e3eb8c2701b2) (w 0x2dbc3b383950b01 0xffc1f88963118e 0x309c2f08011073a 0x4a63ce87d703ce))) (q (q (w 0x27144e4874f00f9 0x4a6094807d8006 0x284450a82871ff1 0x4a416541438006) (w 0x407a03ec14300fa 0x28f452281298d26 0x281203ec00300fa 0x5f60e7901f0d8e)) (q (w 0xfac0be901f1429 0x2d3c0c3868b0342 0x1464286813f07ce 0x368c01080fb02b2) (w 0x12f47618bd505ba 0x1ddc744800d0db6 0x2c8c512882100fa 0x2243eb85cd092e)))) (q (q (q (w 0x52405781390a7a 0x8600180d90b3a 0x1e633380790285 0x2e45108067137d) (w 0x42033c0791416 0x272203cc79d19f2 0xc03c89c508b6 0x2e40338a251416)) (q (w 0x1e0a010c1490042 0x19e4c9874b09da 0xc010813f932e 0x50e0cf816a8043) (w 0x2246f780ef01d6 0xc06c81390a7a 0x26743a5881081d7 0x1e44e289bb1392))) (q (q (w 0x1e600180d90b3a 0x1e20acc74f1d55 0x3bc0a140798172 0x1f4744800d01fa) (w 0x4e429e8b2301d6 0x282a03ec0d90b3a 0x1e6512807d00f2 0x14343868cd7044d)) (q (w 0x33fc04987c902d6 0x12f40b780fd01de 0x1ddc744800d0db6 0x1e46339133000a) (w 0x4fc29e813901b2 0x287450d80030042 0x281c0998a4a800b 0x167c58e400d9396))))) (q (q (q (q (w 0x219c18981770136 0x6d441682b11136 0x21d42428d391af2 0x258c1ff88bf116a) (w 0x2f6c74983f51856 0x1d3c2f08a690022 0x28fc4e4843d0202 0x7e43ce84b5140a)) (q (w 0x4cc43640218006 0x1e622989bf0006 0x30ac42b8e0300e5 0x10f408085e114f6) (w 0x3403c8a051392 0x26f2006c1f90042 0x864fc8a150266 0x3600180d30019))) (q (q (w 0x27f451681331381 0x28740028021001a 0xc0a48066800b 0x360018d0b015a) (w 0x5248998013000d 0x344c687b701b2 0x4947ad8dee800f 0x14f40448139015e)) (q (w 0x1c4c6800d8006 0x25ec1028dee800f 0x1a3c00a88bf1b1e 0x21442b68a450962) (w 0x4940068d510292 0x22429e813902a6 0x281451f8997087a 0x1e50d8003000e)))) (q (q (q (w 0x262c006845b0291 0x1c5088a15141a 0xc50f40078006 0x114c0018ba68027) (w 0x287400280071446 0x1f5c01a8066800b 0x35c00540078006 0x4200ac089021e)) (q (w 0xfac4df87830e26 0x114c0ab8163002a 0x17c045800701a6 0x45c08840078006) (w 0x2632008c15702c6 0x42010c7d7006a 0x1dec044802101a6 0x1e0038003026e))) (q (q (w 0x224042814d00a9 0x2c03781108023 0x55c0b1801118f6 0xd44cb80d30043) (w 0x22c3bd80070112 0x286c00187d7000a 0x2240458020800f 0x1c50e40218ef6)) (q (w 0x84069898a800f 0x1c5078a0d006a 0x1600187d7000a 0x254192881502c1) (w 0x1c0ad844e800f 0x5a400a4007809e 0x52c045877b02c6 0x27ec09989be809f)))))) (q (q (q (q (q (w 0x1c512404f809e 0x12d40028045009e 0x1e50e8005008a 0x1c00280d30089) (w 0x288c50d8a1d0006 0xc740a29004800b 0x1e50d80050eb2 0x14f4027c0691bdd)) (q (w 0x41a033c0030eb2 0x384097816b033e 0x34c0118019131a 0x1d64034812100ce) (w 0xc002853d000e 0x289401d89fa8033 0x34c4c68041006a 0x645058a21134e))) (q (q (w 0x1401487d700a6 0x1650e8003000e 0x5e487386b30f55 0x10045f7858f02e6) (w 0x10f4347879d0e9e 0x1450d400784b2 0x665128301000b 0x8e00c805d0009)) (q (w 0x22c13680bf1ee9 0x425a01ac9a3135e 0x8c5128145063a 0xc008804e8077) (w 0x16a408589808083 0x264c0ac8980809f 0x257453581050006 0x4400285db1db2)))) (q (q (q (w 0x1cdc39c8041009e 0x1d6418e81450f2a 0xec01182370006 0x1046b08a0a8083) (w 0x27ea01dc03b000a 0x269a020c31d0182 0x13e009874f1b36 0xee01d80410045)) (q (w 0x3952020cb330009 0x2ac0b3853501f6 0x16c07440678a9a 0x157c10880fb1392) (w 0x367421e897b199e 0x366c4d889970142 0x1e742ed8a3f0e9e 0x9c64e405b8006))) (q (q (w 0x2ec14c824d11aa 0x22c02f812b023a 0x1d3c050805b140a 0x1047d58a3f132e) (w 0x282c0018089000a 0x288a013c0190076 0x9c002915b1f56 0x2ec12640198032)) (q (w 0x1d64019898c804f 0x10600c8033944a 0xae002837d0055 0x203402dc0f913f5) (w 0xa4020802b144a 0x26fa015ca0b0032 0xa6408a807f0926 0x22c3b7811d0526))))) (q (q (q (q (w 0x4e43a7805113f6 0x155c01b8a1f025e 0x1201bc0030eb2 0x3bc033404180a2) (w 0x474149815d1b46 0x33c4fd808b00be 0x2944c680030272 0x142ed80370082)) (q (w 0xde01580190076 0x13a020cd6113f5 0x25c2027c79d0bb6 0xe5c17782f72172) (w 0x7c00d81510862 0x93407d826118de 0x15c05d80e707d6 0x13c03480db01aa))) (q (q (w 0x104045876f025a 0xdc0a0915b03f2 0x142ed85570fae 0x1e7400c87590076) (w 0x1650580030056 0x8a00cc44d132d 0x1650e800500a6 0x6e7e680770f7d)) (q (w 0x14f409c812707b1 0x46c0b240238112 0x51418e87968057 0x48c0478780806f) (w 0xee00184771436 0xec020c6930f01 0x524040404f8e96 0x22407b898f00a3)))) (q (q (q (w 0x26bc01189a880af 0x17b4560857e80bf 0x37d413085ab0b46 0x17c20081d91f56) (w 0x10f43a5861b131a 0x1402b80910f3a 0x3401189c680af 0x263400281491436)) (q (w 0x13c512809100ae 0x1d2c02080050026 0x31ec062400d8026 0x3fdc00d89890ef6) (w 0x204c0798a1b0246 0x286a00dca250b7e 0x4a423b89fb0042 0x4c002800d0036))) (q (q (w 0x6e7fc8012801b 0x36002800d0231 0x3600680171415 0x8e030847502c1) (w 0xc29e80cf0971 0x36006898c809f 0x1d2c002803b1449 0x116c009403b8026)) (q (w 0xc42fd89be80af 0xee02b803a8063 0x174c2a78ee1022d 0x1ddc59882611c3e) (w 0x1946098cf903d6 0x6c044853d01ee 0x10f401d87b70f3a 0xc00680050c36))))))) (q (q (q (q (q (q (w 0x1a4c01089fa8077 0x4c23b803b0036 0xee30d806a8043 0x1ddc067803d0015) (w 0xa8c154814d1826 0x258c45a882504a2 0xc345844b19e2 0x300c367803b137e)) (q (w 0x4f40a583250046 0x1f5c505881f03d2 0xc345837d000a 0x34009801b0d26) (w 0x27c00240238042 0x8650d80230042 0x8e51281751445 0xe7c06b824d0099))) (q (q (w 0x452407285650e7e 0xc0f4837d0132 0x21c19080a68077 0x45c1128463007a) (w 0x13240618e0709e2 0x3ee47e685bf1246 0x238c29e87bf1fee 0x7a40d580031026)) (q (w 0x27451280230076 0x3401880050282 0x8e0028021144a 0x2894409805b1445) (w 0x286c0108023000a 0x860108a228047 0x120a018c0f70009 0x1edc2458cf9087a)))) (q (q (q (w 0xadc375870d0606 0x13bc04687470f6a 0x18b426a88d71cfe 0x13c2e985f70c5e) (w 0x5043eb853d1246 0xdf401187b7001a 0x20643ac8af50eda 0xa43228005057a)) (q (w 0xee00180310042 0xec0eb80ff1379 0x43400681410062 0x2882018c0050042) (w 0x186c24589a7000e 0x80c0148013000a 0xc42fd835f03a6 0x140108819006e))) (q (q (w 0x206402d8023001a 0x1e50d80050042 0x202006c1491319 0x4e401540218112) (w 0x8044d340238412 0x22d44a283370532 0x28944df8cf312c6 0x140108089005a)) (q (w 0xc620082008057 0x4e44df8a25006a 0x8423b8089005a 0x14011802b000a) (w 0x1a344c680171416 0x1c009800d0036 0x2a1409a8e06801b 0x52440985bf1c52))))) (q (q (q (q (w 0x289200dc0030272 0x26c44e4801b0062 0x52400280210046 0x344cb8017142a) (w 0x94003400d800e 0x288c00680130e96 0x59408f89f0801b 0x4e4104816b1cb2)) (q (w 0x3200bc0030112 0x36009874b0082 0x6e001802700a9 0x64c006c00d1445) (w 0x1df408c4021800a 0x892011c005001a 0x17fc28c801d014e 0x1bfc29f84af1a7a))) (q (q (w 0x2a142a7854d0d82 0x42d403b863f0c6a 0x238c058878b01be 0x1d6487485bf01c6) (w 0x26fa00ec0031032 0x96402c817100f6 0x7451280291442 0x10f4002814108ee)) (q (w 0x84006800713f6 0x122c00640078046 0x4b416f4007800e 0x1400680070ede) (w 0xe5c0bd8014800b 0x4b40458029012e 0x1403a40078ede 0x286c0b68a4c801b)))) (q (q (q (w 0x181c0764015800a 0x32c551913309aa 0x652010cd830ff6 0x318404186fd117e) (w 0x8e21d85790bba 0x215c05986c301a1 0x177401180830dfa 0x8e2bc81f90212)) (q (w 0x4a013c00d1445 0x22402840138122 0x26fc0a480168053 0x2f246824017931a) (w 0x8c2ee825f0d32 0x18c426c8b768047 0xae3a786b314da 0x6dc6b486b514d9))) (q (q (w 0xc62d484010e9e 0x3032009c0131445 0x2e08b800b0192 0x4e45b183b10221) (w 0x22c0448011131a 0x3a01ac00502ae 0x1dd40ab808b08ce 0xde0028a26801f)) (q (w 0x2e3ba80890015 0x2cb40ad83930145 0x9ac1cd83970072 0x22400880d50016) (w 0x3c3ba81570116 0xc5a9800c8017 0x287401489a6801f 0x4112007c98d001e)))))) (q (q (q (q (q (w 0x21ec19b8807017e 0x22451080170226 0x3240168a250802 0x5240c484770272) (w 0x4c7da8a1d131a 0x34016800f1a16 0x3e4fd8003006e 0x340168d0b0049)) (q (w 0x365118003001e 0x14322800b1491 0x156c054400b8006 0x55c045814d017a) (w 0x28c2007c26d0ef2 0x1d2c0078c7b004a 0x1400083331486 0x22c13690310006))) (q (q (w 0x4c01a800b02ae 0x2e002800d08ee 0x2c52680011489 0x60028013001a) (w 0x1d640a283c7006d 0x1e0a000ca0b0002 0x342c00080450a8e 0xdc0388a1b005a)) (q (w 0x40298a230006 0x155c03880148003 0xb402380188017 0x2894044800b1436) (w 0x22005c033006e 0x26000843904a6 0x2c013805d1439 0x2c0af898c8017)))) (q (q (q (w 0x2d4000400b806e 0x2c08c800d8006 0x41888e3c8017 0x40c2ee8e5a801f) (w 0x8401189be8023 0x4e001800101a6 0x3740248f2f15a5 0x30644f7401583fe)) (q (w 0x29ac462891115e2 0xc2c1828479122a 0x312442c885f10c2 0x4240fc814f028e) (w 0x5e001800101a6 0xc200ac55d0029 0x33e42d480090056 0x5c0258015134e))) (q (q (w 0x1d3c1fa81bf007e 0x12cc4b88013144a 0x42412c8341001e 0x7e450f868f13f6) (w 0x2c24580d322b6 0x3451183b5143a 0x260018001006e 0x3a7c00f81bb18dd)) (q (w 0x35400d811108ce 0x1da404480db00d2 0x4096808b1002 0x16a400889be8027) (w 0x1c4d38cf908d2 0x3d4512874f0026 0x34c2ab915b0012 0x288c029848b03f2))))) (q (q (q (q (w 0x50450f8a1d001a 0xc00080370016 0x3c433e820a800f 0x23ec09d400980e2) (w 0x14f46838923016e 0x33c044909b100e 0x201c1b5400d8006 0x463f81308023)) (q (w 0x22dc6a9802e8027 0x1ac449a893b1b12 0xc0c182870d0dae 0x269c67c806308fa) (w 0x1b3c00985310432 0x35246978de1096e 0x24544448925117e 0x22b44588a6510d2))) (q (q (w 0x26fc68981df1a0a 0x1d3c4fd82590d1e 0xc0008005143e 0xe2417588a8800b) (w 0x33406384b707a6 0x15640368a650086 0x2214441881d123e 0x4c4d38311001e)) (q (w 0x8342b98c7f12e2 0x424008800503a6 0x9643a7800d1436 0xed451286410d1e) (w 0x11dc0048a23003a 0x201c50f800b0282 0x44fd8007006e 0x3c47d540058006)))) (q (w 0x122c0358a2300e2 0x186c01b800b000a 0x24e43c34005800e 0x554511807101e2) (w 0x2c01b8007000a 0x30002 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h42 h56 h59 h64 h100 h108 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u106 := (R (R (R Z4103 u36 36) u42 42) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u120 := (R (R (R Z4110 u36 36) u56 56) u100 100)
  have good : Claims4 f s2728311 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z3295 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z806,Z4057,Z806,Z806⟩,Z1516,Z2418⟩,⟨⟨Z309,Z3505,Z309,Z309⟩,Z990,(R (R Z1629 u28 28) u64 64),Z2642⟩,⟨⟨Z518,Z3742,Z518,Z518⟩,Z1180,(R u37 Z1969 37),(R u120 Z2900 120)⟩,⟨⟨(R Z665 u69 69),Z3918,(R Z665 u69 69),(R Z665 u69 69)⟩,(R Z1362 u28 28),(R (R Z2247 u36 36) u42 42),(R (R (R (R Z3074 u28 28) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3313,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z822,(R (R Z4107 u36 36) u100 100),Z822,Z822⟩,Z1543,Z2448⟩,⟨⟨Z378,Z3564,Z378,Z378⟩,Z1036,Z1657,(R u120 Z2678 120)⟩,⟨⟨Z543,Z3786,Z543,Z543⟩,(R u120 Z1218 120),Z2026,(R u57 Z2926 57)⟩,⟨⟨Z718,Z3944,Z718,Z718⟩,Z1421,Z2333,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3351,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z923,Z4146,Z923,Z923⟩,Z1562,(R u57 Z2490 57)⟩,⟨⟨(R u65 Z450 65),Z3615,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1080 21),Z1810,(R u120 Z2793 120)⟩,⟨⟨Z565,Z3833,Z565,Z565⟩,(R u57 Z1251 57),(R u121 (R u106 Z2100 106) 121),(R u121 Z2942 121)⟩,⟨⟨Z764,Z3971,Z764,Z764⟩,Z1437,(R u106 Z2368 106),(R Z3184 u64 64)⟩⟩,⟨⟨⟨Z179,Z3439,Z179,Z179⟩,(R Z957 u17 17),Z1592,Z2591⟩,⟨⟨(R u106 Z492 106),Z3666,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u21 Z1131 21),(R u37 Z1911 37),(R u120 Z2841 120)⟩,⟨⟨Z612,Z3885,Z612,Z612⟩,Z1316,(R Z2194 u59 59),(R u121 Z2979 121)⟩,⟨⟨Z784,Z4032,Z784,Z784⟩,(R u85 Z1487 85),Z2392,(R Z3237 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z3299 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z810,Z4064,Z810,Z810⟩,Z1527,Z2425⟩,⟨⟨Z333,Z3512,Z333,Z333⟩,(R Z1011 u28 28),Z1635,Z2646⟩,⟨⟨Z522,Z3758,Z522,Z522⟩,Z1190,(R u37 Z1974 37),(R u120 Z2907 120)⟩,⟨⟨Z671,Z3924,Z671,Z671⟩,(R (R Z1366 u28 28) u59 59),(R u101 Z2304 101),Z3085⟩⟩,⟨⟨⟨Z88,Z3321,Z88,Z88⟩,⟨Z883,Z4125,Z883,Z883⟩,Z1547,(R Z2460 u64 64)⟩,⟨⟨Z403,Z3570,Z403,Z403⟩,Z1040,(R u106 Z1755 106),(R u120 Z2686 120)⟩,⟨⟨Z547,Z3793,Z547,Z547⟩,(R u120 Z1223 120),(R u120 Z2047 120),(R u121 Z2930 121)⟩,⟨⟨Z723,Z3951,Z723,Z723⟩,Z1425,Z2345,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3388,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z929,Z4153,Z929,Z929⟩,Z1571,Z2554⟩,⟨⟨Z462,Z3620,Z462,Z462⟩,Z1102,(R (R Z1815 u97 97) u100 100),Z2797⟩,⟨⟨Z580,Z3866,Z580,Z580⟩,(R u121 Z1274 121),(R u106 Z2161 106),(R u57 Z2947 57)⟩,⟨⟨Z772,Z3978,Z772,Z772⟩,Z1441,(R u106 Z2372 106),Z3204⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3452,(R Z190 u100 100),(R Z190 u100 100)⟩,Z969,Z1598,Z2600⟩,⟨⟨(R u106 Z498 106),Z3690,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u21 Z1142 21),(R u101 Z1933 101),Z2851⟩,⟨⟨(R Z616 u108 108),Z3897,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1326,Z2214,(R u121 Z3026 121)⟩,⟨⟨Z788,(R (R Z4038 u36 36) u100 100),Z788,Z788⟩,Z1496,Z2399,Z3253⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3303,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z814,Z4071,Z814,Z814⟩,Z1533,Z2429⟩,⟨⟨Z344,Z3521,Z344,Z344⟩,Z1016,Z1643,Z2656⟩,⟨⟨Z530,Z3764,Z530,Z530⟩,Z1199,(R u101 Z1995 101),(R u120 Z2911 120)⟩,⟨⟨Z678,Z3931,Z678,Z678⟩,Z1375,(R u101 Z2313 101),Z3100⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3326,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z898,Z4132,Z898,Z898⟩,Z1553,Z2471⟩,⟨⟨(R u1 Z408 1),Z3577,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1765,Z2753⟩,⟨⟨Z554,Z3817,Z554,Z554⟩,(R u120 Z1227 120),(R u120 Z2057 120),(R u121 Z2934 121)⟩,⟨⟨Z747,Z3958,Z747,Z747⟩,Z1429,(R u106 Z2356 106),(R u121 Z3144 121)⟩⟩,⟨⟨⟨Z155,Z3417,Z155,Z155⟩,Z936,Z1583,Z2567⟩,⟨⟨Z473,Z3641,Z473,Z473⟩,(R u85 Z1107 85),(R u101 Z1891 101),Z2823⟩,⟨⟨(R Z591 u28 28),Z3875,(R Z591 u28 28),(R Z591 u28 28)⟩,Z1288,(R (R u106 Z2167 106) u108 108),(R u57 Z2953 57)⟩,⟨⟨Z776,Z4018,Z776,Z776⟩,(R u21 Z1452 21),Z2379,Z3208⟩⟩,⟨⟨⟨Z285,Z3463,Z285,Z285⟩,Z979,Z1603,(R Z2615 u59 59)⟩,⟨⟨Z502,Z3721,Z502,Z502⟩,(R u85 Z1157 85),(R u101 Z1938 101),(R u120 Z2888 120)⟩,⟨⟨Z621,(R (R Z3906 u36 36) u100 100),Z621,Z621⟩,Z1335,(R Z2220 u108 108),(R u121 Z3036 121)⟩,⟨⟨Z792,Z4043,Z792,Z792⟩,Z1504,Z2409,Z3260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R u120 Z3307 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z818,Z4078,Z818,Z818⟩,Z1539,Z2434⟩,⟨⟨(R Z352 u69 69),Z3528,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1027,Z1653,(R (R Z2673 u36 36) u56 56)⟩,⟨⟨Z534,Z3780,Z534,Z534⟩,Z1214,(R u101 Z1999 101),(R u57 Z2918 57)⟩,⟨⟨Z697,Z3938,Z697,Z697⟩,Z1390,(R u101 Z2322 101),(R Z3104 u108 108)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3333,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z906 u17 17),Z4139,(R Z906 u17 17),(R Z906 u17 17)⟩,Z1558,(R Z2484 u108 108)⟩,⟨⟨(R u65 Z443 65),Z3591,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z1787 u33 33) u36 36),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨Z558,Z3823,Z558,Z558⟩,(R u57 Z1239 57),(R u57 Z2080 57),(R u121 Z2938 121)⟩,⟨⟨Z756,Z3964,Z756,Z756⟩,Z1433,(R u106 Z2362 106),(R Z3179 u64 64)⟩⟩,⟨⟨⟨Z172,Z3433,Z172,Z172⟩,Z945,Z1587,Z2586⟩,⟨⟨Z486,Z3651,Z486,Z486⟩,(R u85 Z1112 85),(R u37 Z1906 37),(R u120 Z2837 120)⟩,⟨⟨Z597,Z3880,Z597,Z597⟩,(R Z1311 u28 28),Z2172,(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨Z780,Z4025,Z780,Z780⟩,(R u85 Z1478 85),Z2387,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3489,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z983 u81 81),Z1608,Z2630⟩,⟨⟨Z506,Z3726,Z506,Z506⟩,(R u85 Z1168 85),(R u37 Z1959 37),(R u120 Z2895 120)⟩,⟨⟨Z645,Z3911,Z645,Z645⟩,Z1339,Z2230,(R u121 Z3040 121)⟩,⟨⟨Z796,Z4050,Z796,Z796⟩,Z1512,Z2414,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3296,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z807,Z4058,Z807,Z807⟩,Z1517,Z2420⟩,⟨⟨(R Z323 u5 5),Z3508,(R Z323 u5 5),(R Z323 u5 5)⟩,Z993,(R Z1630 u64 64),Z2643⟩,⟨⟨Z519,Z3746,Z519,Z519⟩,Z1182,(R u37 Z1970 37),(R u120 Z2901 120)⟩,⟨⟨(R Z668 u69 69),Z3919,(R Z668 u69 69),(R Z668 u69 69)⟩,(R (R Z1363 u28 28) u59 59),(R u37 Z2278 37),(R (R (R (R Z3075 u28 28) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3317,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z823,(R (R Z4111 u36 36) u100 100),Z823,Z823⟩,Z1544,(R Z2456 u64 64)⟩,⟨⟨Z400,Z3566,Z400,Z400⟩,Z1037,Z1658,(R u120 Z2680 120)⟩,⟨⟨Z544,Z3787,Z544,Z544⟩,Z1219,(R (R Z2034 u36 36) u56 56),(R u57 Z2927 57)⟩,⟨⟨Z719,Z3945,Z719,Z719⟩,Z1422,Z2339,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3352,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z924,Z4147,Z924,Z924⟩,Z1563,(R u121 Z2516 121)⟩,⟨⟨Z455,Z3616,Z455,Z455⟩,(R u21 Z1081 21),Z1811,(R u120 Z2794 120)⟩,⟨⟨Z566,Z3841,Z566,Z566⟩,(R u121 Z1265 121),(R u121 Z2102 121),(R u121 Z2943 121)⟩,⟨⟨Z765,Z3972,Z765,Z765⟩,Z1438,Z2369,Z3187⟩⟩,⟨⟨⟨Z181,Z3441,Z181,Z181⟩,(R Z959 u17 17),Z1595,Z2592⟩,⟨⟨(R u106 Z495 106),Z3668,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u21 Z1132 21),(R u37 Z1912 37),(R u120 Z2842 120)⟩,⟨⟨(R Z613 u108 108),Z3886,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1317,(R Z2195 u59 59),(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨Z785,Z4033,Z785,Z785⟩,(R u85 Z1488 85),Z2394,Z3240⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3300,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z811,(R (R Z4067 u36 36) u100 100),Z811,Z811⟩,Z1529,Z2426⟩,⟨⟨Z334,Z3515,Z334,Z334⟩,(R Z1013 u28 28),Z1637,Z2647⟩,⟨⟨Z524,Z3759,Z524,Z524⟩,Z1193,(R u101 Z1985 101),(R u120 Z2908 120)⟩,⟨⟨Z672,Z3925,Z672,Z672⟩,(R Z1367 u59 59),(R u101 Z2307 101),Z3087⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3322,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z894,Z4126,Z894,Z894⟩,Z1548,(R Z2461 u64 64)⟩,⟨⟨Z404,Z3572,Z404,Z404⟩,Z1041,(R u106 Z1756 106),Z2688⟩,⟨⟨Z548,Z3797,Z548,Z548⟩,(R u120 Z1224 120),(R u120 Z2051 120),(R u121 Z2931 121)⟩,⟨⟨Z724,Z3952,Z724,Z724⟩,Z1426,Z2349,(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z141,Z3390,Z141,Z141⟩,⟨(R Z930 u81 81),Z4165,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1572,Z2562⟩,⟨⟨Z465,Z3632,Z465,Z465⟩,(R u85 Z1103 85),(R u37 Z1873 37),Z2798⟩,⟨⟨(R Z586 u28 28),Z3868,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u121 Z1277 121),(R (R u106 Z2164 106) u108 108),(R u57 Z2948 57)⟩,⟨⟨Z773,Z3979,Z773,Z773⟩,Z1442,(R u106 Z2373 106),Z3205⟩⟩,⟨⟨⟨Z247,Z3456,Z247,Z247⟩,Z970,Z1599,Z2601⟩,⟨⟨Z499,Z3716,Z499,Z499⟩,(R u21 Z1144 21),(R u101 Z1934 101),(R Z2858 u117 117)⟩,⟨⟨(R Z617 u108 108),Z3900,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1328,(R Z2217 u108 108),(R u121 Z3027 121)⟩,⟨⟨Z789,Z4040,Z789,Z789⟩,Z1500,Z2401,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u120 Z3304 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z815,Z4072,Z815,Z815⟩,Z1536,Z2430⟩,⟨⟨Z346,Z3522,Z346,Z346⟩,Z1018,Z1644,Z2662⟩,⟨⟨Z531,Z3775,Z531,Z531⟩,(R Z1205 u56 56),(R u101 Z1996 101),(R u57 Z2915 57)⟩,⟨⟨Z684,Z3932,Z684,Z684⟩,Z1384,(R u101 Z2316 101),(R Z3101 u108 108)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3327,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z899,Z4133,Z899,Z899⟩,Z1554,Z2476⟩,⟨⟨(R u1 Z411 1),Z3578,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1060 85),Z1782,Z2770⟩,⟨⟨Z555,Z3818,Z555,Z555⟩,(R u120 Z1228 120),(R Z2059 u100 100),(R u121 Z2935 121)⟩,⟨⟨Z748,Z3959,Z748,Z748⟩,Z1430,Z2358,(R u121 Z3150 121)⟩⟩,⟨⟨⟨Z158,Z3427,Z158,Z158⟩,Z941,Z1584,Z2579⟩,⟨⟨Z476,Z3642,Z476,Z476⟩,(R u85 Z1109 85),(R u101 Z1895 101),Z2824⟩,⟨⟨Z592,Z3876,Z592,Z592⟩,Z1305,(R u106 Z2168 106),(R u57 Z2955 57)⟩,⟨⟨Z777,Z4019,Z777,Z777⟩,(R u21 Z1462 21),Z2382,Z3209⟩⟩,⟨⟨⟨Z286,Z3465,Z286,Z286⟩,Z980,Z1604,(R Z2616 u59 59)⟩,⟨⟨(R u106 Z503 106),Z3722,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u85 Z1159 85),(R u101 Z1939 101),(R u120 Z2889 120)⟩,⟨⟨Z622,Z3908,Z622,Z622⟩,Z1336,(R Z2221 u108 108),(R u121 Z3037 121)⟩,⟨⟨Z793,Z4047,Z793,Z793⟩,Z1506,Z2411,Z3261⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R u120 Z3308 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z819,(R (R Z4104 u36 36) u100 100),Z819,Z819⟩,Z1540,Z2435⟩,⟨⟨Z363,Z3545,Z363,Z363⟩,Z1031,Z1654,(R u120 Z2674 120)⟩,⟨⟨Z539,Z3782,Z539,Z539⟩,(R u120 Z1215 120),(R u101 Z2000 101),(R u57 Z2923 57)⟩,⟨⟨Z705,Z3939,Z705,Z705⟩,Z1391,Z2325,Z3105⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3337,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z920,Z4140,Z920,Z920⟩,Z1559,Z2485⟩,⟨⟨(R u65 Z446 65),Z3596,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1076,(R (R Z1788 u33 33) u36 36),(R u120 Z2790 120)⟩,⟨⟨Z559,Z3824,Z559,Z559⟩,(R u57 Z1242 57),(R u57 Z2083 57),(R u121 Z2939 121)⟩,⟨⟨Z757,Z3965,Z757,Z757⟩,Z1434,Z2365,(R Z3180 u64 64)⟩⟩,⟨⟨⟨Z173,Z3434,Z173,Z173⟩,Z946,Z1588,Z2588⟩,⟨⟨Z488,Z3661,Z488,Z488⟩,Z1128,(R u37 Z1907 37),(R u120 Z2838 120)⟩,⟨⟨Z599,Z3881,Z599,Z599⟩,(R Z1312 u28 28),Z2179,(R u121 Z2976 121)⟩,⟨⟨Z781,Z4026,Z781,Z781⟩,(R u85 Z1481 85),Z2388,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨Z300,Z3495,Z300,Z300⟩,(R Z985 u81 81),Z1620,Z2636⟩,⟨⟨Z512,Z3727,Z512,Z512⟩,(R u85 Z1169 85),(R u37 Z1960 37),(R u120 Z2896 120)⟩,⟨⟨Z647,Z3915,Z647,Z647⟩,Z1340,Z2233,(R u121 Z3041 121)⟩,⟨⟨Z797,(R (R Z4053 u36 36) u100 100),Z797,Z797⟩,Z1513,Z2415,(R u120 Z3292 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3297,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z808,Z4062,Z808,Z808⟩,Z1518,Z2421⟩,⟨⟨Z331,Z3509,Z331,Z331⟩,Z995,(R (R Z1631 u28 28) u64 64),Z2644⟩,⟨⟨Z520,Z3752,Z520,Z520⟩,Z1187,(R u37 Z1971 37),(R u120 Z2904 120)⟩,⟨⟨(R Z669 u69 69),Z3922,(R Z669 u69 69),(R Z669 u69 69)⟩,(R (R Z1364 u28 28) u59 59),(R u37 Z2291 37),(R (R (R Z3076 u28 28) u59 59) u188 188)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3318,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z824,(R (R Z4112 u36 36) u100 100),Z824,Z824⟩,Z1545,(R Z2458 u64 64)⟩,⟨⟨Z401,Z3568,Z401,Z401⟩,Z1038,Z1712,Z2682⟩,⟨⟨Z545,Z3789,Z545,Z545⟩,(R u120 Z1221 120),(R u120 Z2045 120),(R u57 Z2928 57)⟩,⟨⟨Z720,Z3946,Z720,Z720⟩,Z1423,Z2343,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3384,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z925,Z4151,Z925,Z925⟩,Z1566,(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨Z459,Z3618,Z459,Z459⟩,(R u21 Z1083 21),(R (R Z1813 u97 97) u100 100),(R u120 Z2795 120)⟩,⟨⟨Z569,Z3854,Z569,Z569⟩,(R u121 Z1268 121),(R u121 Z2106 121),(R u121 Z2944 121)⟩,⟨⟨Z769,Z3973,Z769,Z769⟩,Z1439,Z2370,Z3198⟩⟩,⟨⟨⟨Z184,Z3443,Z184,Z184⟩,Z967,Z1596,Z2593⟩,⟨⟨Z496,Z3670,Z496,Z496⟩,(R u21 Z1133 21),(R u37 Z1913 37),Z2849⟩,⟨⟨(R Z614 u108 108),Z3895,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1319,(R Z2196 u59 59),(R u121 Z2981 121)⟩,⟨⟨Z786,Z4034,Z786,Z786⟩,(R u85 Z1490 85),Z2395,Z3245⟩⟩⟩,⟨⟨⟨⟨Z35,(R u120 Z3301 120),Z35,Z35⟩,⟨Z812,Z4069,Z812,Z812⟩,Z1530,Z2427⟩,⟨⟨Z335,Z3517,Z335,Z335⟩,(R Z1014 u28 28),Z1640,Z2649⟩,⟨⟨Z528,Z3762,Z528,Z528⟩,Z1194,(R u101 Z1986 101),(R u120 Z2909 120)⟩,⟨⟨Z675,(R (R Z3928 u36 36) u100 100),Z675,Z675⟩,Z1369,(R u101 Z2310 101),Z3091⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3323,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z896,Z4130,Z896,Z896⟩,Z1550,Z2465⟩,⟨⟨Z405,Z3574,Z405,Z405⟩,(R u21 Z1044 21),(R u106 Z1758 106),(R u120 Z2691 120)⟩,⟨⟨Z550,Z3810,Z550,Z550⟩,Z1225,Z2052,(R u121 Z2932 121)⟩,⟨⟨Z730,Z3953,Z730,Z730⟩,Z1427,(R Z2351 u42 42),(R u121 Z3138 121)⟩⟩,⟨⟨⟨Z149,Z3399,Z149,Z149⟩,⟨(R Z932 u81 81),Z4166,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1580,Z2563⟩,⟨⟨Z470,Z3635,Z470,Z470⟩,(R u85 Z1104 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2804 u117 117)⟩,⟨⟨(R Z588 u28 28),Z3873,(R Z588 u28 28),(R Z588 u28 28)⟩,(R u121 Z1280 121),(R (R u106 Z2165 106) u108 108),(R u57 Z2950 57)⟩,⟨⟨Z774,Z3980,Z774,Z774⟩,Z1445,(R u106 Z2374 106),Z3206⟩⟩,⟨⟨⟨Z261,Z3460,Z261,Z261⟩,Z971,Z1600,Z2604⟩,⟨⟨(R u106 Z500 106),Z3718,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u21 Z1145 21),(R u101 Z1936 101),(R u120 Z2886 120)⟩,⟨⟨Z618,Z3901,Z618,Z618⟩,Z1331,(R Z2218 u108 108),(R u121 Z3028 121)⟩,⟨⟨Z790,Z4041,Z790,Z790⟩,Z1501,Z2402,Z3258⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R u120 Z3305 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z816,Z4076,Z816,Z816⟩,Z1537,Z2432⟩,⟨⟨(R Z348 u69 69),Z3524,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1019,Z1646,(R (R Z2668 u36 36) u56 56)⟩,⟨⟨Z532,Z3776,Z532,Z532⟩,(R Z1206 u56 56),(R u101 Z1997 101),(R u57 Z2916 57)⟩,⟨⟨Z690,Z3933,Z690,Z690⟩,Z1388,(R u101 Z2317 101),(R Z3102 u108 108)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3328,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z901,Z4134,Z901,Z901⟩,Z1556,(R Z2482 u108 108)⟩,⟨⟨(R u65 Z434 65),Z3579,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1062 85),Z1783,Z2771⟩,⟨⟨Z556,Z3820,Z556,Z556⟩,Z1229,Z2064,(R u121 Z2936 121)⟩,⟨⟨Z749,Z3960,Z749,Z749⟩,Z1431,Z2359,(R Z3155 u117 117)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3428,(R Z163 u36 36),(R Z163 u36 36)⟩,Z943,Z1585,Z2580⟩,⟨⟨(R Z481 u42 42),Z3644,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u85 Z1110 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨Z594,Z3878,Z594,Z594⟩,(R Z1309 u28 28),(R (R u106 Z2169 106) u108 108),(R u121 Z2973 121)⟩,⟨⟨Z778,(R (R Z4022 u36 36) u100 100),Z778,Z778⟩,Z1470,Z2383,Z3210⟩⟩,⟨⟨⟨Z287,Z3467,Z287,Z287⟩,Z981,Z1605,(R Z2618 u59 59)⟩,⟨⟨(R u106 Z504 106),Z3724,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u85 Z1166 85),Z1957,(R u120 Z2893 120)⟩,⟨⟨(R Z640 u5 5),Z3909,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1337,Z2222,(R u121 Z3038 121)⟩,⟨⟨Z794,Z4048,Z794,Z794⟩,Z1507,Z2412,Z3262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3309,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z820,(R (R Z4105 u36 36) u100 100),Z820,Z820⟩,Z1541,Z2439⟩,⟨⟨Z371,Z3546,Z371,Z371⟩,Z1034,Z1655,Z2675⟩,⟨⟨Z541,Z3783,Z541,Z541⟩,Z1216,Z2009,(R u57 Z2924 57)⟩,⟨⟨Z709,Z3940,Z709,Z709⟩,Z1392,Z2329,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3339,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z921,Z4141,Z921,Z921⟩,Z1560,(R Z2486 u108 108)⟩,⟨⟨(R u65 Z447 65),Z3613,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1077 21),Z1808,(R u120 Z2791 120)⟩,⟨⟨Z560,Z3825,Z560,Z560⟩,(R u57 Z1245 57),(R u121 (R u106 Z2093 106) 121),(R u121 Z2940 121)⟩,⟨⟨Z760,Z3966,Z760,Z760⟩,Z1435,(R u106 Z2366 106),(R Z3181 u64 64)⟩⟩,⟨⟨⟨Z175,Z3436,Z175,Z175⟩,Z954,Z1589,Z2589⟩,⟨⟨(R u106 Z489 106),Z3663,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1129,(R u37 Z1908 37),(R u120 Z2839 120)⟩,⟨⟨Z602,Z3882,Z602,Z602⟩,(R Z1314 u28 28),(R Z2191 u59 59),(R u121 Z2977 121)⟩,⟨⟨Z782,Z4027,Z782,Z782⟩,(R u85 Z1482 85),Z2389,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨Z305,Z3498,Z305,Z305⟩,(R Z988 u81 81),(R Z1627 u28 28),Z2639⟩,⟨⟨Z515,Z3729,Z515,Z515⟩,(R u85 Z1170 85),(R u37 Z1961 37),(R u120 Z2897 120)⟩,⟨⟨Z648,Z3916,Z648,Z648⟩,Z1341,Z2242,Z3052⟩,⟨⟨Z804,Z4055,Z804,Z804⟩,Z1514,Z2416,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z3298 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z809,Z4063,Z809,Z809⟩,Z1519,Z2424⟩,⟨⟨Z332,Z3510,Z332,Z332⟩,Z996,(R (R Z1632 u28 28) u64 64),Z2645⟩,⟨⟨Z521,Z3756,Z521,Z521⟩,Z1188,(R u37 Z1972 37),(R u120 Z2906 120)⟩,⟨⟨(R Z670 u69 69),Z3923,(R Z670 u69 69),(R Z670 u69 69)⟩,(R (R Z1365 u28 28) u59 59),Z2299,(R (R (R (R Z3077 u28 28) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3319,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z827,(R (R Z4113 u36 36) u100 100),Z827,Z827⟩,Z1546,(R Z2459 u64 64)⟩,⟨⟨Z402,Z3569,Z402,Z402⟩,Z1039,(R (R (R Z1734 u33 33) u36 36) u42 42),(R u120 Z2684 120)⟩,⟨⟨Z546,Z3792,Z546,Z546⟩,Z1222,Z2046,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z721,(R (R Z3949 u36 36) u100 100),Z721,Z721⟩,Z1424,Z2344,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3385,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z927,Z4152,Z927,Z927⟩,Z1570,Z2541⟩,⟨⟨Z460,Z3619,Z460,Z460⟩,(R u21 Z1085 21),(R (R Z1814 u97 97) u100 100),Z2796⟩,⟨⟨Z574,Z3861,Z574,Z574⟩,(R u121 Z1271 121),(R u121 Z2109 121),(R u121 Z2945 121)⟩,⟨⟨Z771,Z3974,Z771,Z771⟩,Z1440,Z2371,Z3200⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3446,(R Z189 u100 100),(R Z189 u100 100)⟩,Z968,Z1597,Z2594⟩,⟨⟨Z497,Z3689,Z497,Z497⟩,(R u21 Z1140 21),(R u101 Z1932 101),Z2850⟩,⟨⟨(R Z615 u108 108),Z3896,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1325,Z2211,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨Z787,Z4035,Z787,Z787⟩,(R u85 Z1493 85),Z2398,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3302,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z813,Z4070,Z813,Z813⟩,Z1532,Z2428⟩,⟨⟨Z343,Z3519,Z343,Z343⟩,(R Z1015 u28 28),Z1642,Z2651⟩,⟨⟨Z529,Z3763,Z529,Z529⟩,Z1196,(R u101 Z1987 101),(R u120 Z2910 120)⟩,⟨⟨Z677,Z3930,Z677,Z677⟩,Z1373,(R u101 Z2311 101),(R Z3099 u108 108)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3325,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z897,Z4131,Z897,Z897⟩,Z1551,Z2470⟩,⟨⟨Z406,Z3575,Z406,Z406⟩,(R u21 Z1046 21),(R (R Z1761 u97 97) u100 100),(R Z2697 u100 100)⟩,⟨⟨Z551,Z3816,Z551,Z551⟩,(R u120 Z1226 120),(R u120 Z2053 120),(R u121 Z2933 121)⟩,⟨⟨Z746,Z3954,Z746,Z746⟩,Z1428,(R Z2354 u42 42),(R u121 Z3143 121)⟩⟩,⟨⟨⟨Z153,Z3412,Z153,Z153⟩,⟨(R Z934 u81 81),Z4167,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1582,Z2565⟩,⟨⟨Z471,Z3639,Z471,Z471⟩,(R u85 Z1106 85),(R u101 Z1889 101),Z2806⟩,⟨⟨(R Z590 u28 28),Z3874,(R Z590 u28 28),(R Z590 u28 28)⟩,(R Z1282 u81 81),(R (R u106 Z2166 106) u108 108),(R u57 Z2951 57)⟩,⟨⟨Z775,Z4017,Z775,Z775⟩,(R u21 Z1449 21),Z2375,Z3207⟩⟩,⟨⟨⟨Z284,Z3462,Z284,Z284⟩,Z972,Z1602,Z2613⟩,⟨⟨(R u106 Z501 106),Z3719,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u85 Z1156 85),(R u101 Z1937 101),(R u120 Z2887 120)⟩,⟨⟨Z619,Z3902,Z619,Z619⟩,Z1332,(R Z2219 u108 108),(R u121 Z3029 121)⟩,⟨⟨Z791,Z4042,Z791,Z791⟩,Z1503,Z2404,Z3259⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3306,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z817,Z4077,Z817,Z817⟩,Z1538,Z2433⟩,⟨⟨(R Z349 u69 69),Z3525,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1020,Z1648,(R (R Z2672 u36 36) u56 56)⟩,⟨⟨Z533,Z3778,Z533,Z533⟩,Z1213,(R u101 Z1998 101),(R u57 Z2917 57)⟩,⟨⟨Z694,Z3937,Z694,Z694⟩,Z1389,(R u101 Z2320 101),(R Z3103 u108 108)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3331,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z903,Z4138,Z903,Z903⟩,Z1557,(R Z2483 u108 108)⟩,⟨⟨(R u65 Z440 65),Z3589,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1066 85),Z1785,(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z557,Z3821,Z557,Z557⟩,Z1235,(R u57 Z2076 57),(R u121 Z2937 121)⟩,⟨⟨Z751,Z3963,Z751,Z751⟩,Z1432,(R u106 Z2361 106),Z3158⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3432,(R Z164 u36 36),(R Z164 u36 36)⟩,Z944,Z1586,Z2583⟩,⟨⟨(R Z484 u42 42),Z3649,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u85 Z1111 85),Z1905,(R (R Z2830 u53 53) u56 56)⟩,⟨⟨Z596,Z3879,Z596,Z596⟩,(R Z1310 u28 28),Z2170,(R u121 Z2974 121)⟩,⟨⟨Z779,Z4024,Z779,Z779⟩,(R u85 Z1475 85),Z2385,Z3211⟩⟩,⟨⟨⟨Z288,Z3488,Z288,Z288⟩,Z982,Z1606,Z2626⟩,⟨⟨(R u106 Z505 106),Z3725,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u85 Z1167 85),Z1958,(R u120 Z2894 120)⟩,⟨⟨(R Z643 u5 5),Z3910,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1338,Z2229,(R u121 Z3039 121)⟩,⟨⟨Z795,Z4049,Z795,Z795⟩,Z1511,Z2413,Z3263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R u120 Z3310 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z821,(R (R Z4106 u36 36) u100 100),Z821,Z821⟩,Z1542,Z2442⟩,⟨⟨Z372,Z3563,Z372,Z372⟩,Z1035,Z1656,Z2677⟩,⟨⟨Z542,Z3784,Z542,Z542⟩,(R u120 Z1217 120),Z2011,(R u57 Z2925 57)⟩,⟨⟨Z713,Z3943,Z713,Z713⟩,Z1393,Z2332,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3341,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z922,Z4145,Z922,Z922⟩,Z1561,(R Z2487 u108 108)⟩,⟨⟨(R u65 Z449 65),Z3614,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1078 21),Z1809,(R u120 Z2792 120)⟩,⟨⟨Z564,Z3830,Z564,Z564⟩,(R u57 Z1248 57),(R u121 (R u106 Z2096 106) 121),(R u121 Z2941 121)⟩,⟨⟨Z763,(R (R Z3969 u36 36) u100 100),Z763,Z763⟩,Z1436,(R u106 Z2367 106),(R Z3182 u64 64)⟩⟩,⟨⟨⟨Z178,Z3437,Z178,Z178⟩,Z956,Z1591,Z2590⟩,⟨⟨Z491,Z3665,Z491,Z491⟩,(R u21 Z1130 21),(R u37 Z1909 37),(R u120 Z2840 120)⟩,⟨⟨Z603,Z3883,Z603,Z603⟩,Z1315,(R Z2193 u59 59),(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨Z783,Z4031,Z783,Z783⟩,(R u85 Z1484 85),Z2390,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨Z308,Z3500,Z308,Z308⟩,Z989,(R (R Z1628 u28 28) u64 64),Z2641⟩,⟨⟨Z516,Z3735,Z516,Z516⟩,(R u85 Z1171 85),(R u37 Z1962 37),(R u120 Z2898 120)⟩,⟨⟨Z650,Z3917,Z650,Z650⟩,Z1358,(R (R Z2245 u36 36) u42 42),(R (R (R Z3073 u59 59) u64 64) u188 188)⟩,⟨⟨Z805,Z4056,Z805,Z805⟩,Z1515,Z2417,Z3294⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
