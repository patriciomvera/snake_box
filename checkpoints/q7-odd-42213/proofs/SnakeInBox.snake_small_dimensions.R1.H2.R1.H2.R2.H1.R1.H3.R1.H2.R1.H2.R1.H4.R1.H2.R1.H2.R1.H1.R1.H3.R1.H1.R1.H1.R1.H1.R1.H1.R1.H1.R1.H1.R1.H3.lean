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
private def s2505381 : Store4 := (node (node (node (node (node (lf 155655) (lf 4093943829) (lf 61029808201775) (lf 155655)) (node (lf 1946329107) (lf 106115691405495) (lf 3227943) (lf 1946329107)) (node (lf 8117414157133615890572) (lf 7449731143) (lf 105564391079976) (lf 8117414157133615890572)) (node (lf 1384489) (lf 53332690001951) (lf 1384489) (lf 1384489))) (node (node (lf 4764803079) (lf 106115288719529) (lf 1153052362061512880) (lf 4764803079)) (node (lf 47830836387863) (lf 35738289143840) (lf 3326271) (lf 47830836387863)) (node (lf 53328528777233) (lf 123709085573265) (lf 139653010145376) (lf 53328528777233)) (node (lf 12483674284) (lf 122610245099679) (lf 12483674284) (lf 12483674284))) (node (node (lf 22541666164741) (lf 4362575917) (lf 8188035132) (lf 22541666164741)) (node (lf 100615985488019) (lf 1630279) (lf 3318163) (lf 100615985488019)) (node (lf 106113677893785) (lf 122609976533143) (lf 106113677893785) (lf 106113677893785)) (node (lf 7449600047) (lf 9445746397716005126304) (lf 7449600047) (lf 7449600047))) (node (node (lf 96217938927759) (lf 35738356211759) (lf 3162371) (lf 96217938927759)) (node (lf 828746454143238280) (lf 14631420108) (lf 1245208) (lf 828746454143238280)) (node (lf 30239321546759) (lf 6510321741) (lf 30239321546759) (lf 30239321546759)) (node (lf 106114751783081) (lf 130857454854310) (lf 106114751783081) (lf 106114751783081)))) (node (node (node (lf 1089541) (lf 4026826772) (lf 16040911055) (lf 1089541)) (node (lf 10182728842672787832836) (lf 106115691372703) (lf 3195179) (lf 10182728842672787832836)) (node (lf 8191210140627843104918) (lf 4058707078566841466894) (lf 117659958689846) (lf 8191210140627843104918)) (node (lf 468396903785332744) (lf 69825364418639) (lf 468396903785332744) (lf 468396903785332744))) (node (node (lf 4765048839) (lf 101717040758936) (lf 811091) (lf 4765048839)) (node (lf 47832446984211) (lf 106115557171377) (lf 3342663) (lf 47832446984211)) (node (lf 53330676293657) (lf 14027432081) (lf 53330676293657) (lf 53330676293657)) (node (lf 4094009381) (lf 140202699579551) (lf 4094009381) (lf 4094009381))) (node (node (lf 92919001325703) (lf 4362575901) (lf 69827176546366) (lf 92919001325703)) (node (lf 118209782210711) (lf 1468229558850871302) (lf 3342703) (lf 118209782210711)) (node (lf 123708011454617) (lf 6510288983) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819226791) (lf 59380608024612) (lf 12819226791) (lf 12819226791))) (node (node (lf 2951695233922430500872) (lf 69823350956079) (lf 3252619) (lf 2951695233922430500872)) (node (lf 87421711769747) (lf 6241755205) (lf 105563585773596) (lf 87421711769747)) (node (lf 56628540137479) (lf 123709890977949) (lf 56628540137479) (lf 56628540137479)) (node (lf 106114751766697) (lf 7047274537) (lf 106114751766697) (lf 106114751766697)))) (node (node (node (lf 4630683653) (lf 34088551858198) (lf 140203773452495) (lf 4630683653)) (node (lf 10268876933) (lf 140200686117023) (lf 3326251) (lf 10268876933)) (node (lf 18144022437905) (lf 13893165199) (lf 117660629778496) (lf 18144022437905)) (node (lf 6789194545579406164104) (lf 123710025195679) (lf 6789194545579406164104) (lf 6789194545579406164104))) (node (node (lf 11208351879) (lf 12819341499) (lf 1040507) (lf 11208351879)) (node (lf 100615582834835) (lf 9445602264933595545760) (lf 3293515) (lf 100615582834835)) (node (lf 88521357631633) (lf 1522266157846519826) (lf 88521357631633) (lf 88521357631633)) (node (lf 12684992677) (lf 53332690051105) (lf 12684992677) (lf 12684992677))) (node (node (lf 92919001391241) (lf 4094009373) (lf 140754603065534) (lf 92919001391241)) (node (lf 144128933447761928) (lf 126457663250566) (lf 83572547584016) (lf 144128933447761928)) (node (lf 2751766533) (lf 6376104027) (lf 2751766533) (lf 2751766533)) (node (lf 35737416622121) (lf 61029942616135) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 7674638256168252850312) (lf 69823216705567) (lf 3178761) (lf 7674638256168252850312)) (node (lf 1286173) (lf 14832771277) (lf 126454307012636) (lf 1286173)) (node (lf 100616656707719) (lf 123709890863261) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953460905) (lf 1941613) (lf 12953460905) (lf 12953460905)))) (node (node (node (lf 13221601413) (lf 104465954168998) (lf 1153052362330144976) (lf 13221601413)) (node (lf 30238247673875) (lf 140200551833759) (lf 3211583) (lf 30238247673875)) (node (lf 53328528793617) (lf 53331750412305) (lf 1884262) (lf 53328528793617)) (node (lf 163831125229612) (lf 140202833862863) (lf 163831125229612) (lf 163831125229612))) (node (node (lf 7305658333200028598407) (lf 4362575931) (lf 8523833403) (lf 7305658333200028598407)) (node (lf 118208171548823) (lf 1613893) (lf 3178845) (lf 118208171548823)) (node (lf 123705863954585) (lf 423386749323591750) (lf 123705863954585) (lf 123705863954585)) (node (lf 4228243495) (lf 436899747296051232) (lf 4228243495) (lf 4228243495))) (node (node (lf 86321394720901) (lf 1564735) (lf 17249067233) (lf 86321394720901)) (node (lf 396334361072533512) (lf 181425459019852) (lf 86871619387416) (lf 396334361072533512)) (node (lf 11544076420) (lf 14967087323) (lf 11544076420) (lf 11544076420)) (node (lf 35737416605713) (lf 495453140528414790) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 84672462880915) (lf 69823216607263) (lf 3227925) (lf 84672462880915)) (node (lf 103914386186381) (lf 5436465223) (lf 117658348077086) (lf 103914386186381)) (node (lf 127005875364007) (lf 69825498701915) (lf 127005875364007) (lf 127005875364007)) (node (lf 483379) (lf 15906472108) (lf 483379) (lf 483379))))) (node (node (node (node (lf 141838207991812) (lf 4026941476) (lf 1648378493358686254) (lf 141838207991812)) (node (lf 1946361877) (lf 106115691405471) (lf 3309863) (lf 1946361877)) (node (lf 52231030448159) (lf 5302181903) (lf 1376296) (lf 52231030448159)) (node (lf 26940786663461) (lf 69825498701903) (lf 26940786663461) (lf 26940786663461))) (node (node (lf 2617368583) (lf 106115288719513) (lf 1007715) (lf 2617368583)) (node (lf 30238247673863) (lf 35738289045536) (lf 3350935) (lf 30238247673863)) (node (lf 53330676293661) (lf 14027448465) (lf 53330676293661) (lf 53330676293661)) (node (lf 3288703013) (lf 140202699612319) (lf 3288703013) (lf 3288703013))) (node (node (lf 22541666230281) (lf 4362575901) (lf 7248511036) (lf 22541666230281)) (node (lf 118208171532435) (lf 56630687948871) (lf 3211631) (lf 118208171532435)) (node (lf 106113677893777) (lf 14899929286) (lf 106113677893777) (lf 106113677893777)) (node (lf 4058562945784431820814) (lf 1153045214564843680) (lf 4058562945784431820814) (lf 4058562945784431820814))) (node (node (lf 113810124972175) (lf 35738356211743) (lf 3187075) (lf 113810124972175)) (node (lf 828750302635278472) (lf 1679437) (lf 123155503644696) (lf 828750302635278472)) (node (lf 56628540153895) (lf 6510321693) (lf 56628540153895) (lf 56628540153895)) (node (lf 11879702697) (lf 130857387475110) (lf 11879702697) (lf 11879702697)))) (node (node (node (lf 1409359877) (lf 1499191) (lf 16040911023) (lf 1409359877)) (node (lf 10268876947) (lf 140200686117047) (lf 3244331) (lf 10268876947)) (node (lf 1318945) (lf 14027448519) (lf 123157516910646) (lf 1318945)) (node (lf 468400752277372936) (lf 69825364418591) (lf 468400752277372936) (lf 468400752277372936))) (node (node (lf 10134560903) (lf 105565532782744) (lf 811059) (lf 10134560903)) (node (lf 47832447049751) (lf 141300197728441) (lf 3162443) (lf 47832447049751)) (node (lf 53330676293649) (lf 15101206673) (lf 53330676293649) (lf 53330676293649)) (node (lf 7315234853) (lf 140202699514015) (lf 7315234853) (lf 7315234853))) (node (node (lf 84122371432581) (lf 4094009373) (lf 69827176415294) (lf 84122371432581)) (node (lf 6715326495144419672198) (lf 127008023109831) (lf 3252619) (lf 6715326495144419672198)) (node (lf 123708011454609) (lf 53332287348761) (lf 123708011454609) (lf 123708011454609)) (node (lf 11745419407) (lf 57181181870116) (lf 11745419407) (lf 11745419407))) (node (node (lf 6493974569610265067656) (lf 69823350956063) (lf 3293443) (lf 6493974569610265067656)) (node (lf 102815008792731) (lf 7315497029) (lf 1277980) (lf 102815008792731)) (node (lf 10846928735012546469894) (lf 14832853149) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 11879686313) (lf 7047274537) (lf 11879686313) (lf 11879686313)))) (node (node (node (lf 10000343173) (lf 30239925518358) (lf 1144045712428351662) (lf 10000343173)) (node (lf 10537312389) (lf 105015911309471) (lf 3178801) (lf 10537312389)) (node (lf 35736342749209) (lf 14966972559) (lf 126456722931776) (lf 35736342749209)) (node (lf 8560118009301034123428) (lf 123710025162959) (lf 8560118009301034123428) (lf 8560118009301034123428))) (node (node (lf 13355835527) (lf 104466222637210) (lf 1007707) (lf 13355835527)) (node (lf 118207768879251) (lf 9445602264933595480224) (lf 3342667) (lf 118207768879251)) (node (lf 106113677910173) (lf 14765555860) (lf 106113677910173) (lf 106113677910173)) (node (lf 3288719399) (lf 436900847076180048) (lf 3288719399) (lf 3288719399))) (node (node (lf 684626317392527492) (lf 106115557187741) (lf 140754602934462) (lf 684626317392527492)) (node (lf 396334361072549908) (lf 126458200121478) (lf 86871082516496) (lf 396334361072549908)) (node (lf 335909) (lf 6241869907) (lf 335909) (lf 335909)) (node (lf 35737416622097) (lf 61029808365607) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 7674638256168252833928) (lf 34638307647519) (lf 3227913) (lf 7674638256168252833928)) (node (lf 51129505521685) (lf 15906513101) (lf 139648446742556) (lf 51129505521685)) (node (lf 127005875314855) (lf 14832738461) (lf 127005875314855) (lf 127005875314855)) (node (lf 11879653521) (lf 893005) (lf 11879653521) (lf 11879653521)))) (node (node (node (lf 1105927) (lf 104465954168982) (lf 1153052362330144944) (lf 1105927)) (node (lf 47830433718291) (lf 9371806279240076607646) (lf 3244351) (lf 47830433718291)) (node (lf 53330676293663) (lf 53331750395921) (lf 2080894) (lf 53330676293663)) (node (lf 1433773) (lf 123710025097375) (lf 1433773) (lf 1433773))) (node (node (lf 13745036271623) (lf 4094124061) (lf 7315628093) (lf 13745036271623)) (node (lf 100615582834823) (lf 178125984538628) (lf 3277149) (lf 100615582834823)) (node (lf 106113677910161) (lf 423386749323591702) (lf 106113677910161) (lf 106113677910161)) (node (lf 3154436111) (lf 1153045214564942032) (lf 3154436111) (lf 3154436111))) (node (node (lf 112710479126669) (lf 35738356244535) (lf 17249067201) (lf 112710479126669)) (node (lf 6789122479188201341064) (lf 1695949) (lf 92369177608216) (lf 6789122479188201341064)) (node (lf 1368103) (lf 122060556427418) (lf 1368103) (lf 1368103)) (node (lf 11215908654132681343016) (lf 495453140528414758) (lf 11215908654132681343016) (lf 11215908654132681343016))) (node (node (lf 1220629) (lf 96111964126363120197550110) (lf 3244315) (lf 1220629)) (node (lf 8117288054694580748428) (lf 6376005711) (lf 123155906297886) (lf 8117288054694580748428)) (node (lf 127005875298439) (lf 53332690034719) (lf 127005875298439) (lf 127005875298439)) (node (lf 417811) (lf 1957999) (lf 417811) (lf 417811))))) (node (node (node (node (lf 1106053) (lf 4026941460) (lf 1648386740299874350) (lf 1106053)) (node (lf 1677893637) (lf 140200686117051) (lf 3326247) (lf 1677893637)) (node (lf 52231030431767) (lf 7449862223) (lf 105565330604086) (lf 52231030431767)) (node (lf 22542605918217) (lf 69825498701855) (lf 22542605918217) (lf 22542605918217))) (node (node (lf 2617434119) (lf 101717107875993) (lf 1007699) (lf 2617434119)) (node (lf 47830433718279) (lf 35738154827808) (lf 3342661) (lf 47830433718279)) (node (lf 35736342700049) (lf 15101206733) (lf 35736342700049) (lf 35736342700049)) (node (lf 4094042157) (lf 140202699579599) (lf 4094042157) (lf 4094042157))) (node (node (lf 9740061023700435124228) (lf 532541) (lf 2089087) (lf 9740061023700435124228)) (node (lf 118209782145171) (lf 56630687883271) (lf 3244399) (lf 118209782145171)) (node (lf 123708011454621) (lf 14899929238) (lf 123708011454621) (lf 123708011454621)) (node (lf 11879702695) (lf 1153045214430625952) (lf 11879702695) (lf 11879702695))) (node (node (lf 96217938911367) (lf 69823350956087) (lf 3195139) (lf 96217938911367)) (node (lf 828750302635262088) (lf 6241787981) (lf 86871887822876) (lf 828750302635262088)) (node (lf 56627600613383) (lf 12839366271999406604316) (lf 56627600613383) (lf 56627600613383)) (node (lf 106114751783057) (lf 1908841) (lf 106114751783057) (lf 106114751783057)))) (node (node (node (lf 2483101701) (lf 34638307581975) (lf 17114718415) (lf 2483101701)) (node (lf 10537312403) (lf 106115691307167) (lf 3260715) (lf 10537312403)) (node (lf 18144022470681) (lf 14966972615) (lf 139650191573046) (lf 18144022470681)) (node (lf 468400752277356552) (lf 123710025195735) (lf 468400752277356552) (lf 468400752277356552))) (node (node (lf 13355786375) (lf 4228358203) (lf 679987) (lf 13355786375)) (node (lf 47832446984199) (lf 7121298999747529801888) (lf 3195211) (lf 47832446984199)) (node (lf 87046201075363972919820304) (lf 6107619411) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 7315365933) (lf 9371954918371161129118) (lf 7315365933) (lf 7315365933))) (node (node (lf 92918464454789) (lf 499757) (lf 69826371108926) (lf 92918464454789)) (node (lf 1253401) (lf 127008023044231) (lf 3187075) (lf 1253401)) (node (lf 1351717) (lf 5973401625) (lf 1351717) (lf 1351717)) (node (lf 8781505959783715618958) (lf 59380607778852) (lf 8781505959783715618958) (lf 8781505959783715618958))) (node (node (lf 7674566190327676371080) (lf 34638576148511) (lf 3326211) (lf 7674566190327676371080)) (node (lf 120407194837147) (lf 7315628109) (lf 117658213859356) (lf 120407194837147)) (node (lf 10847144907794660253702) (lf 15101305037) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 106114751766673) (lf 860201) (lf 106114751766673) (lf 106114751766673)))) (node (node (node (lf 11074084997) (lf 34088551759894) (lf 16040730801) (lf 11074084997)) (node (lf 1237015) (lf 140200551866551) (lf 3211569) (lf 1237015)) (node (lf 53328528793625) (lf 8781650092566125265038) (lf 1753174) (lf 53328528793625)) (node (lf 8560081976655523119240) (lf 140202833862871) (lf 8560081976655523119240) (lf 8560081976655523119240))) (node (node (lf 13355901063) (lf 1548349) (lf 1007675) (lf 13355901063)) (node (lf 87421443301511) (lf 9445602264933327044768) (lf 3178833) (lf 87421443301511)) (node (lf 123705863954589) (lf 1761367) (lf 123705863954589) (lf 123705863954589)) (node (lf 4228259887) (lf 436900847076180000) (lf 4228259887) (lf 4228259887))) (node (node (lf 756683911430455428) (lf 106115557073053) (lf 1153061708313116862) (lf 756683911430455428)) (node (lf 396330512580509704) (lf 647245) (lf 1179664) (lf 396330512580509704)) (node (lf 368677) (lf 8255152219) (lf 368677) (lf 368677)) (node (lf 35737416605737) (lf 56631493189671) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 1543675923) (lf 69823216672815) (lf 3260685) (lf 1543675923)) (node (lf 51131384602653) (lf 15906480325) (lf 105563719991326) (lf 51131384602653)) (node (lf 127004935774343) (lf 1826911) (lf 127004935774343) (lf 127004935774343)) (node (lf 12953460881) (lf 892973) (lf 12953460881) (lf 12953460881)))) (node (node (node (lf 1543577607) (lf 101167352037526) (lf 1071986469257216176) (lf 1543577607)) (node (lf 17044108140551) (lf 1581121) (lf 3277119) (lf 17044108140551)) (node (lf 18143888220177) (lf 1513254010252525584) (lf 123159664394326) (lf 18143888220177)) (node (lf 1532077) (lf 140202833862815) (lf 1532077) (lf 1532077))) (node (node (lf 22541666164743) (lf 499771) (lf 8188166236) (lf 22541666164743)) (node (lf 118207768879239) (lf 13758931077) (lf 3293533) (lf 118207768879239)) (node (lf 123708011454623) (lf 396364601467912214) (lf 123708011454623) (lf 123708011454623)) (node (lf 7449468967) (lf 1013431976714698912) (lf 7449468967) (lf 7449468967))) (node (node (lf 112711552868493) (lf 35738356244511) (lf 141304358772929) (lf 112711552868493)) (node (lf 720660063086346376) (lf 1794253) (lf 100065759117336) (lf 720660063086346376)) (node (lf 30239724216359) (lf 1810525) (lf 30239724216359) (lf 30239724216359)) (node (lf 11215841098488869093392) (lf 468430992672604198) (lf 11215841098488869093392) (lf 11215841098488869093392))) (node (node (lf 15944596496403) (lf 96114251527134608856825886) (lf 3326241) (lf 15944596496403)) (node (lf 8117414157133615939732) (lf 7449747535) (lf 139648580960286) (lf 8117414157133615939732)) (node (lf 1035923583082487942) (lf 53332690001999) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 3959873587) (lf 69826438291535) (lf 3959873587) (lf 3959873587))))) (node (node (node (node (lf 9798992004) (lf 3355738132) (lf 17114718439) (lf 9798992004)) (node (lf 1946329093) (lf 106115691372719) (lf 3162411) (lf 1946329093)) (node (lf 7010483411371519295630) (lf 7449731087) (lf 1490998) (lf 7010483411371519295630)) (node (lf 468400752277372964) (lf 69825364451415) (lf 468400752277372964) (lf 468400752277372964))) (node (node (lf 4764917767) (lf 106115288604825) (lf 1007667) (lf 4764917767)) (node (lf 47832447000599) (lf 106115691389105) (lf 3227975) (lf 47832447000599)) (node (lf 53328528744465) (lf 123709085556881) (lf 53328528744465) (lf 53328528744465)) (node (lf 7315267629) (lf 122609976598687) (lf 7315267629) (lf 7315267629))) (node (node (lf 92918464454791) (lf 4362575917) (lf 69827176546398) (lf 92918464454791)) (node (lf 118208171532423) (lf 1468220762757849094) (lf 3285391) (lf 118208171532423)) (node (lf 123705863905425) (lf 14430027926) (lf 123705863905425) (lf 123705863905425)) (node (lf 12819243183) (lf 843875) (lf 12819243183) (lf 12819243183))) (node (node (lf 927837191354310790) (lf 35738356146207) (lf 3227907) (lf 927837191354310790)) (node (lf 10404368998033204142098) (lf 7315529805) (lf 100066027552796) (lf 10404368998033204142098)) (node (lf 56628540203047) (lf 15101305051) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953460911) (lf 860263) (lf 12953460911) (lf 12953460911)))) (node (node (node (lf 2483200005) (lf 34088551858214) (lf 17114718383) (lf 2483200005)) (node (lf 10537345173) (lf 140200686117039) (lf 3309867) (lf 10537345173)) (node (lf 53328528793629) (lf 16040714439) (lf 1572928) (lf 53328528793629)) (node (lf 101716168335497) (lf 140202833862875) (lf 101716168335497) (lf 101716168335497))) (node (node (lf 10134610055) (lf 4501284810151336230938) (lf 67076786634802) (lf 10134610055)) (node (lf 87421443301523) (lf 9445602264933595545776) (lf 3244363) (lf 87421443301523)) (node (lf 88521357631641) (lf 5839151123) (lf 88521357631641) (lf 88521357631641)) (node (lf 15906250925) (lf 1843297) (lf 15906250925) (lf 15906250925))) (node (node (lf 92919001325701) (lf 499741) (lf 140754603065566) (lf 92919001325701)) (node (lf 18143619768341) (lf 117661570228358) (lf 3219847) (lf 18143619768341)) (node (lf 3020234789) (lf 6510288921) (lf 3020234789) (lf 3020234789)) (node (lf 1450033) (lf 1892455) (lf 1450033) (lf 1450033))) (node (node (lf 7674638256168252850316) (lf 69823216705591) (lf 3350935) (lf 7674638256168252850316)) (node (lf 837756402579759250) (lf 14027432133) (lf 123155772080156) (lf 837756402579759250)) (node (lf 100617059377319) (lf 15101304989) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953460909) (lf 15638257833) (lf 12953460909) (lf 12953460909)))) (node (node (node (lf 13221568645) (lf 855785096552431766) (lf 15638077617) (lf 13221568645)) (node (lf 17044108140563) (lf 105015642808479) (lf 3260721) (lf 17044108140563)) (node (lf 35736342749201) (lf 1712209) (lf 1835104) (lf 35736342749201)) (node (lf 8560118009301034123400) (lf 123710025162911) (lf 8560118009301034123400) (lf 8560118009301034123400))) (node (node (lf 13356032135) (lf 4362575931) (lf 8523833435) (lf 13356032135)) (node (lf 100615985504407) (lf 9445602263833815416992) (lf 3277139) (lf 100615985504407)) (node (lf 106113677910169) (lf 52232641372183) (lf 106113677910169) (lf 106113677910169)) (node (lf 7449485359) (lf 436900846807679008) (lf 7449485359) (lf 7449485359))) (node (node (lf 9887797121271134789636) (lf 103916332482716) (lf 140203706269886) (lf 9887797121271134789636)) (node (lf 396334361072549896) (lf 745551) (lf 123154966773776) (lf 396334361072549896)) (node (lf 303109) (lf 6376087635) (lf 303109) (lf 303109)) (node (lf 26941055115281) (lf 61029808136231) (lf 26941055115281) (lf 26941055115281))) (node (node (lf 10134659219) (lf 69823216672799) (lf 3178773) (lf 10134659219)) (node (lf 86322065875085) (lf 13758931085) (lf 1294366) (lf 86322065875085)) (node (lf 100617059360903) (lf 53332690034775) (lf 100617059360903) (lf 100617059360903)) (node (lf 450611) (lf 15906480301) (lf 450611) (lf 450611)))) (node (node (node (lf 2617319431) (lf 104465886920854) (lf 1153052362329948336) (lf 2617319431)) (node (lf 30238650343447) (lf 35738289143856) (lf 3309887) (lf 30238650343447)) (node (lf 35736342732825) (lf 15101206735) (lf 126458870415456) (lf 35736342732825)) (node (lf 1532079) (lf 140202699612375) (lf 1532079) (lf 1532079))) (node (node (lf 13745036271621) (lf 4094124061) (lf 8188166204) (lf 13745036271621)) (node (lf 118209782161559) (lf 13691822212) (lf 3342685) (lf 118209782161559)) (node (lf 88521223381137) (lf 423386749323493398) (lf 88521223381137) (lf 88521223381137)) (node (lf 4228243471) (lf 1153045214564941984) (lf 4228243471) (lf 4228243471))) (node (node (lf 87420906365063) (lf 69823350956091) (lf 17248821441) (lf 87420906365063)) (node (lf 828750302635278484) (lf 1794255) (lf 105563317338136) (lf 828750302635278484)) (node (lf 56628003282983) (lf 6510321755) (lf 56628003282983) (lf 56628003282983)) (node (lf 11215908654132681342992) (lf 130857454854342) (lf 11215908654132681342992) (lf 11215908654132681342992))) (node (node (lf 1677893651) (lf 96114251522628260181950494) (lf 3211559) (lf 1677893651)) (node (lf 8117414157133615939724) (lf 6375989319) (lf 100066832859176) (lf 8117414157133615939724)) (node (lf 1035927981531652230) (lf 69825498701911) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 3691405331) (lf 69826438291503) (lf 3691405331) (lf 3691405331))))))
set_option maxRecDepth 65536 in
private def p2505381 : Prog := (q (q (q (q (q (q (q (q (q (w 0x148e161837d0671 0x9dc292c4310895 0xa1414781a08a4f 0x14a6212844a850b) (w 0x14ae1c0834b067d 0x842296c3850a4d 0xcea297c44b084e 0x7dc1084531885a)) (q (w 0xd1229ac0ab0a67 0x10c422045378172 0x2bc05a80068a73 0x2d60418204815f) (w 0x682295c0a10a55 0x38a141c283051a 0xf1c1ec428d826e 0x12b626784ac8a77))) (q (q (w 0x14f60a4813709f5 0x86a29fc45d077d 0x89428245418532 0x89c27f45018a02) (w 0x137a27fc5010446 0x13fc26e84db0442 0x13761cb834489b7 0xce427fc425088d)) (q (w 0x150e0a084e48a03 0x83a2a2c1e90341 0x81a0ddc1bf0376 0x130425841bf83ee) (w 0x151e0cc82d9091e 0xc0e18183070a01 0xc1e09b82910569 0x12460cc846f0921)))) (q (q (q (w 0x14da280c42b0795 0xdcc17045378752 0x10dc225454986d6 0x123e24781988a97) (w 0x153611881c90535 0x1a294c5290675 0x13e22a7c0bd0166 0xcfa27cc54f015e)) (q (w 0xb2c28a45518692 0x155612182048aa7 0x155e1b1824f0881 0x1a2acc1f70409) (w 0x11022adc0910116 0x46c26c455d86ba 0xb6425684c289b3 0x132c23344ad8806))) (q (q (w 0x157e001848b0987 0xb6400184c3095d 0x15860fb82028987 0xce22b1c4230791) (w 0x7dc107456586fe 0x11b6237846c8acf 0xac2237c153030d 0x6bc20c45698502)) (q (w 0x6be20c83f90842 0x10661bf80a7067d 0xad42b5c2550505 0xa2b6c133056e) (w 0xfe2233c46908ce 0xfe620d842105e6 0x66207fc0eb01fd 0x122c0cc44698abe))))) (q (q (q (q (w 0x12be25782d88917 0xe8c2afc0ed06b5 0x118c23080028adf 0x118e053833c88c3) (w 0x3622b8c1f70425 0x3a407e4573810a 0x15de21384408aeb 0x28427b4579840a)) (q (w 0x23407480788af7 0x12e025806c80f3 0x3f2036c09501b5 0x98c2b340ed81da) (w 0x15fe08783b48afb 0x12a2c0c26b0895 0x109419c404b80b2 0xef61cb83bc8b07))) (q (q (w 0x160215cc2b90665 0xbcc20d45818716 0x72c03342f38842 0x72e1c9834280cf) (w 0x135220dc0c5068d 0x9540d044218086 0xdc10e425384a6 0xffc2a34585806a)) (q (w 0xe2c293458787fa 0xadc14382528b13 0x94c2b4458b856a 0x162c0f781e70342) (w 0xadc0f782828ad3 0xc7c1e142838562 0x163e1cb83c28b1b 0x164618f83930785)))) (q (q (q (w 0xda61c68369077d 0x86c0e280bb02f9 0x4c06f41c58432 0x7bc0d0401381c6) (w 0xac415b8281050e 0x165614081a08b27 0x862119c0eb0465 0x3ac07e45978516)) (q (w 0x3f61f5851881d7 0xf6a1f5c46d0005 0xf1c1ee446d878e 0x66c0cf82568b33) (w 0x166e1448216833f 0x16022cec4310891 0xe2c29245818862 0xc601880668b3f))) (q (q (w 0xc0a025c13f0095 0xd8c2bf40678712 0x11ae23580028607 0x662001c4650005) (w 0x12240cc4465890e 0x6662468198890f 0xb62244c4ab05b1 0x12cc16c448d8962)) (q (w 0xcc625b833085b3 0x1222232c4cd08c9 0x133c0014489899a 0x121e26784868007) (w 0x11e2239c4cb08e5 0x132c24044798996 0x129e26584a68903 0x125a23ac4c708e9)))))) (q (q (q (q (q (w 0x131c0cc4497898e 0x12ae26084bc8333 0x1232235c4c108d5 0x128c250448d8982) (w 0x121625184848943 0x14d223ec4a308f9 0x140410144a384c6 0x7e423444b182a6)) (q (w 0x8140a884b383f6 0x9ac15044b78412 0xbae1758546897b 0x130613582630a19) (w 0x131e27b82630a0d 0x1652265c28f0569 0xadc15881e503da 0xf24211843c899b))) (q (q (w 0x57c0b284688847 0x7b40f281a082bf 0x133e04c846682cb 0x152a280c2590559) (w 0xdec1da454b86f2 0x9dc04f852e86f7 0x15fe0ff82108a5f 0x109c10745958132)) (q (w 0x168e0b082128b43 0x112a2d2c2910565 0x28c26745a784e2 0x8422d4c213099f) (w 0x66424e45ab813e 0x16be11685ad84fa 0x6617b8019057d 0x8fc17bc4350881)))) (q (q (q (w 0x30c0638006847f 0x6d40db84488b63 0x6d40db844c8b67 0x6cc2d085b28b6b) (w 0x116c2d245a1836a 0x77c23284928b4b 0xc7424484b483bf 0xaec1f584a48b6f)) (q (w 0x3241a240118022 0x6d40d982148577 0x16e60da820e894b 0xbda2ddc1a50885) (w 0x4cc2d245bd8472 0x9e01383dc8b7f 0x11b60db81b308d9 0xf622e0c3c70791))) (q (q (w 0x9a2e1c2ff060a 0xbb41e64027804a 0x101c22a43cd85d2 0x171e1e380268b8b) (w 0xe0c1db82fd088d 0x172e12f82a08b93 0x173611c825d0541 0x16ea2e7c00f0311)) (q (w 0x101c22b45bb834e 0x174e13382a28ba3 0x146a2eac09f0425 0xb2c18a45d788b6) (w 0xe9c03183230812 0xe9e2648402862b 0x123a11cc2390b95 0x9fa204c1d103aa))))) (q (q (q (q (w 0xa14229427f893a 0xa14228449d88b6 0x172e22d81ef050b 0x12ba2ecc2650a49) (w 0x13da2edc38306f2 0x15022eec51b0752 0xc6c1dc45418192 0x177e1b183b48637)) (q (w 0x17860f781e70341 0x6ba2f1c431088d 0x17c03541af881a 0x74e0e985d28bcb) (w 0x83a2e1c5c3076d 0x84a107c26102ce 0x11ac26785d382d2 0xf622f3c48f0916))) (q (q (w 0x170c2f4c2fd05f2 0x17ae122843e8b87 0xdb42f6c36705c1 0xc341a082ce8bdf) (w 0x9941504341806a 0x172e20385ca8be3 0xc0a26ec0b909b9 0x1840834303870a)) (q (w 0x17d605f83468be7 0xd142fbc30d05a1 0x116c18345f9868e 0x46c1c083b6860f) (w 0x19e03383088bf7 0xc261af83770769 0x16ee12385bb0549 0x34a2fec08301a5)))) (q (q (q (w 0x103c22a45ff8252 0x180e203844e8c03 0x1816206839908a9 0x1152303c13701bd) (w 0xd1a304c40d0756 0x16aa305c345061a 0x183e13b860d83ee 0xd61a180350689)) (q (w 0x1762308c135077d 0x4541da45d986fe 0x185608982a08c27 0x71c20f461784c6) (w 0xf0e0a483c2838f 0x18660fb82650421 0x1ce194805b00e5 0x1012194c2d10685))) (q (q (w 0xb42fa4405837a 0xb7616e83ac805b 0x6ba2fac2450541 0x6be22c82db063e) (w 0x151230dc5310425 0x9d42a3454583c2 0x6f40b5461d84de 0x134a30fc3d907ba)) (q (w 0x1362269c12b0236 0x14c410844d98252 0x4342fe4621814e 0x12ce2598204821b) (w 0x11022abc4310aad 0x6ac22145fd849a 0xcf2311c24d0406 0x189605682130052))))))) (q (q (q (q (q (q (w 0xe2c1a6826b0a51 0xdd419d46278142 0x13fe27f833a8c53 0xad2315c02d01c5) (w 0xdfc223462d8292 0x47406c462f8862 0xae603d82b8823b 0x172417c84250ac9)) (q (w 0x40400c83328c63 0x16661f385988033 0x74a2e3c3e70b8d 0x54c1e54117822e) (w 0x3f428141d3878e 0xf2e21084e081fb 0x8b403a802708d1 0x61c1038203036a))) (q (q (w 0x58c0fb85670426 0x61c0d282028843 0x10860b181f70842 0x7dc210800b040d) (w 0xf1c0b183e90312 0x55c103416382a6 0x18ce05380d48843 0x84a31ac09b0675)) (q (w 0x186a0ffc0a903fe 0x5240724637814e 0xe2c13b85288c73 0xd2428a45298156) (w 0xc941b883c08c77 0xcc61ab83308c7b 0xd5e1cb80c30689 0x18fe050838b09fd)))) (q (q (q (w 0xb82320c4a90591 0xed2190c3270642 0x1852172c3b705ca 0x120c0b6432784d6) (w 0xd641d6461588d6 0x114230847086b3 0x122c240816a875b 0x190e09185de82d7)) (q (w 0x159a2b2c3490ac9 0xd12322c16704ea 0x54c1034647818a 0x65c00a81928c93) (w 0x192e0a483c4802b 0xd92326c0bf0689 0x12ba25cc4890972 0x842327c37d06ee))) (q (q (w 0xcea328c1f7014e 0x872329c38b0142 0x1dc0724655817e 0x44406b407781c6) (w 0x18e604886388caf 0x1902072c09101c9 0x10c421e464187d6 0x84c21684628cb3)) (q (w 0x1976197842e8cb7 0x38232fc0a90675 0xf02330c0b30116 0xdc168466386de) (w 0x1996218843e806f 0x80a333c08f01bd 0xcc168466982a6 0x19ae03f85e68067))))) (q (q (q (q (w 0x133c245466d810a 0x19c603f84c28cdf 0x111a339c1f90405 0x11aa1c1c38307fa) (w 0xdbc1de46758b8e 0x1e60608078877b 0x119a060c1bd0921 0xfaa0b0c48b02c2)) (q (w 0x119a04dc09b014a 0x8f421f46778082 0x4a42fa4435886a 0x19ee11082b48cf3) (w 0x29c010801f0cb5 0x5b4243847e8cb7 0x9a412f848e8cfb 0x19ee144867a8cff))) (q (q (w 0x151a00bc0170665 0xd8418d468185fa 0x1a0e1bb82d88637 0x80a342c0ad08cd) (w 0x60e14f85670306 0x1a1e08b83190a8d 0x352344c1410ccd 0xcf2345c03d014a)) (q (w 0x1a3604d83eb058a 0x178a1aac355085d 0xe2419c83018602 0x1a4601481888d1f) (w 0x6821e9c3d3085d 0x86c217c281050e 0x173e00585ce8d27 0x1a56005800f0319)))) (q (q (q (w 0xb622d3c4390b4d 0x17c01c4437886e 0x1a5e11180de8073 0x122a339c23d0ce5) (w 0x1a4234cc25d04ce 0x740c446918042 0x626348833d004a 0x63219ec28b08a5)) (q (w 0x2ec003418d8356 0x15fe054857e8d23 0x19ea34dc261091d 0x4dc2a1467b83e2) (w 0xac414085448a87 0x9c30f42b1856e 0x1a7612284428a8b 0x123a34fc4270405))) (q (q (w 0x1102350c2370482 0x18403546a38d3e 0x1ae01d80d680c3 0x13d2086c0a10219) (w 0x68227ac543025e 0x113a149c2970526 0xeac1704297861e 0x55410143ab8746)) (q (w 0x6e40b646a58482 0x7fe0ff857f0d4f 0xb82354c1730431 0x6ac10146ab8736) (w 0x1abe22f85688d5b 0x94a358c5b3053d 0x786158858b03c2 0x1ace05b813901bd)))))) (q (q (q (q (q (w 0x112235ac0a701a5 0x5140f046b7837a 0x1ac613486b083c3 0x1a35cc0e9000d) (w 0x7c1ee46bb8b0a 0x140611a85008d7b 0x16be10981b90b5d 0x119c34c46bf8ca2)) (q (w 0x1b0e19283c48d83 0x34a0f0c22103c1 0xe7430846c58226 0x50412982b68c23) (w 0xb1416184c28d8f 0x1b260b484688987 0x26a34dc25b0d35 0xc94170403f807e))) (q (q (w 0x28436246cb863e 0xc3418583c08d8b 0x17061f485c0861b 0xeda149c2930435) (w 0xf406b46cd8632 0x1b460a782028d9f 0x42078c0f109e9 0xfa40e942e985d2)) (q (w 0xef609a83bc83a7 0x10621f4c34d0c65 0x88415844198696 0x13d60a286ae8563) (w 0x4320ffc00103fd 0x5441034633869a 0x1b4e1f385188d5f 0xcea36ac1fb040d)))) (q (q (q (w 0x18c17046d7814a 0x1b6611b840880c7 0x40602c80930201 0x123a13fc19904fd) (w 0x81211dc23b0496 0xfec1f141f983f2 0x92e19f84ff0582 0x19f2160c32f0c29)) (q (w 0x6e432d81a9045a 0x194410983e90ab2 0xd3405381f7037e 0x8b604685748353) (w 0x186c19d82750581 0xa92160c0a70c42 0x15d612082090346 0x2b410980290aa1))) (q (q (w 0x1b6e09482a08c43 0xcfa367c0a50d9d 0x29c30d82c10052 0xa8412f84088583) (w 0xcb419d425f854a 0x22236ec3870c37 0x197a230c46108ee 0x5742b3465f865e)) (q (w 0x20423546df84ea 0x168e05685a28dc3 0xae625882b90411 0x11aa1d3c491074d) (w 0x8ee11d8081010e 0x42371c1f70cd1 0x19f2008c20903f6 0x67414d46e584e6))))) (q (q (q (q (w 0xd34270419b8336 0x1ba61c786028dcf 0x1562304c2910c11 0x104c20f46eb8106) (w 0x1bbe1a485168ddb 0x1bc613481d10545 0x166a379c65f08c1 0x44258459b816e)) (q (w 0x15ca008c1530cd2 0xc8c17044b18082 0x111c0e084028647 0x3d407985588807) (w 0x111e13c844c81eb 0x121a054c0a90d09 0x1fc1f5468584b6 0xd3435a46f5810a))) (q (q (w 0x11ac05485d28d6b 0x1bde12d869b0916 0x1be605282c5067d 0x198a31ac32f0c69) (w 0x1d4230439b8736 0x192411d866888c3 0x10e4137844a8477 0x121c11b82028cc7)) (q (w 0x5b430a847f02ae 0x15fc10880ad0d4a 0x85a0b6c1f70ace 0x4140694037806e) (w 0x5740b041058206 0xbec214833882c3 0x117c33d457f8bd2 0x2140b085a88cf7)))) (q (q (q (w 0x34a2d4c1f700fe 0xd416846fb813e 0x1bfe1c7833c8dfb 0x5600a8053032d) (w 0x195a029c15f0315 0xdac2b7415f8086 0x104416583de8adf 0x195e12786ea8823)) (q (w 0x2e06b800b01a5 0x13d2375c2890435 0x93436847018446 0x48609085de8da3) (w 0xf72381c35f05b1 0x171c06b801f0042 0x129625282a287bb 0x35c0fe801f08d1))) (q (q (w 0x129410882150016 0x4f433d41fd8b2a 0x12961228202842b 0xd1a2e3c2ed0971) (w 0x17de05f864d0bee 0x163a185c30b05a1 0xd0c065830b027a 0xbc41df40cb868a)) (q (w 0x19ee1b383be85e3 0xe341944705871a 0xe1c36b42df85be 0x1fc1b2846b065a) (w 0xca625580850106 0x1152167c30d059d 0xb44065830f0516 0xd2065c45d072a)))))))) (q (q (q (q (q (q (q (w 0xe3401a42d18726 0x11560a4853e861b 0x9440eb818d087d 0xe03f8002831b) (w 0x75e22c836f0c21 0x94a128c5770cd1 0xe841a244ab83ca 0x184603f86148a7f)) (q (w 0x65a0e5c2cb0395 0xb340ba83470056 0xdb4361402b87de 0x6b40d382a48d87) (w 0x1b5e12c8532835b 0x1c1e041824f0411 0xaca341c6830769 0x40c19f470988be))) (q (q (w 0x21411e81608207 0x6fc2b086d100fe 0x1292385c1f70426 0x1ac0ee44a583ee) (w 0x121c2358495014a 0xa9415081b5091e 0x16be2d78210892b 0xd12315c2230c55)) (q (w 0x9242f8470d871a 0xefc18f85ec8be3 0xa6e118829a8e1f 0x1b2a2d8c5b10689) (w 0x1b2e1df83c5071a 0x1b2c2c886c30bd9 0x1b2e12982b28bdb 0x132e0a084cb0d8d)))) (q (q (q (w 0x94c12a840b07f1 0xa0c0f3825287f3 0x1492141c56d0266 0x12ac266456d86fe) (w 0xafc19944ab8b16 0x9e01385d2857f 0x11361c2826b0899 0x13361c28115076d)) (q (w 0xb72297c3850a5d 0x100c22542dd85b6 0x162e16683468807 0x5a2e9c0c50439) (w 0xe1430940178122 0x1b1e22f86c28c27 0x3fa2afc36b0abd 0x3fe0f2816504a6))) (q (q (w 0x11a20b2c45b0b89 0x7961e3846d07ba 0x15fa001c0850005 0x18c41db446985f2) (w 0x340df446d86fe 0x15122b9c573010a 0x151619f83390852 0x15fe04b809d0d81)) (q (w 0x1716133825d08c9 0x6dc18283510959 0xbb414f844b0892 0x91429c84310bd6) (w 0x6d41738546836f 0x16f415282a10886 0x20c08e44498b76 0x1664202853a823b))))) (q (q (q (q (w 0x8443538212880b 0x14940e085e28897 0x182622d86088b77 0x1baa318c3970575) (w 0x2ec31546a78192 0x3fe0a180fe8177 0xb4a315c07f0da9 0xf9c1ee40cb8196)) (q (w 0x7961f381e485a7 0xf7621782210d51 0x1aa60f882210325 0x7f2360c4590dd1) (w 0xe1c20141fd848e 0x91e21b84c905b2 0x93433281ab0ac1 0x10cc1a88440886f))) (q (q (w 0x16e62dc818686a3 0x163a05ac24f0169 0xc02178c39705e2 0xbec2f142ff85fe) (w 0x91415242fd85fa 0x163e1c8867a8603 0x13fa33dc6fd0685 0x89c15a44ff87ae)) (q (w 0x83c37b46d583e2 0xe8e1d184528dd3 0x1322375c37f0b75 0xaf419940c18182) (w 0x112622483b8857b 0x10f237bc00b0985 0x10f61b083b305ce 0x14ac05086350ded)))) (q (q (q (w 0xcfa37bc381022a 0x98423246fd8142 0x27c08981fc8e23 0xbbc199409f8c2e) (w 0xce188803283fb 0xb941db81a50d01 0x11342da854b0b4e 0x9ac08d82a3097a)) (q (w 0x5760ae85b8834b 0x19aa135c3990b19 0x71415a431184da 0xe3c22a41c58446) (w 0x179a226c367071f 0xb4417040998132 0x3fc03042d1861a 0x4a4152406184a6))) (q (q (w 0x3b61b580ec81ff 0x4c407c85f304a5 0xc361b682bc81f3 0xfe21b5c0bd0b15) (w 0x54c38343f98552 0x187225ec50308ab 0x10c421b8525087a 0x16362b984ce8b17)) (q (w 0xffc0b385a10385 0x15620ddc2750376 0x127c042827d047a 0x10f424684c30dee) (w 0x1544212832d0586 0x59c328833b0c6a 0x70e0fb80a70426 0x1b2224fc1530e15)))))) (q (q (q (q (q (w 0x7dc29982130372 0x93c1b185768b43 0x1bdc32040b5816a 0xedc17282f90042) (w 0x35c1c083090a56 0x2e08a834f0016 0x860848313020d 0x19920fdc1fb0cb9)) (q (w 0x18141704309849e 0xfdc37643138dfe 0xa0421782870bc2 0x18cc275428185b6) (w 0x1b0c0a4814509c2 0xa1e27b851508be 0x117c143813d0d85 0x13dc31984e0850f))) (q (q (w 0x5240a2813d09d6 0x6c4217452b8a2a 0xac40b982b50d52 0xac611081f107de) (w 0x864144863309ed 0x13da217c4f509d6 0xdbc0af807b01d6 0x47404a84eb01aa)) (q (w 0xaa426a83cb043e 0x13840fa82a70bc2 0xa9e22f82b10a06 0x87c01782cf07c5) (w 0xdbc129840b039a 0x10bc15382b309d6 0x117c28a86e709c2 0x138422f82b1097a)))) (q (q (q (w 0x13dc2cf851a805f 0x87e12c82890516 0xcfc36882ff074d 0x169c31f85bb0a62) (w 0x3aa153c0a10716 0xacc00385e10126 0x117c1b7825300f2 0xb3e22a84ea81d7)) (q (w 0x146c15384f701d6 0x5e41588503079e 0x138410f802f02f6 0x14ac28a86e708be) (w 0x3ae22f8312805f 0xf2c08e855f09d5 0x140c1e0832b09aa 0x138422f82150722))) (q (q (w 0x122c33b818a823b 0x140c0af86d103be 0x13ac1e883d703c2 0x18d429886f9067e) (w 0x4342d3863f0b76 0x117c14e80a10716 0xb8418f839a82bf 0xb3c22f836f023a)) (q (w 0x57c27b82150a06 0x3ac28d802f0a32 0x145427086e7043e 0xf7a017c2870a56) (w 0x105c0e286930682 0x1b541e283bf082a 0x117c11182b503de 0x3ac28d84310aba))))) (q (q (q (q (w 0x88c2c98235043e 0x1454143852b005e 0xf7425e402f88be 0x191c1ad80ef033a) (w 0x17bc17082df071a 0x3ae16884eb0c62 0x8fc0e7807d00a5 0xfc420f80d1031a)) (q (w 0x140c07e83cb0cb2 0x10c428c84d509c2 0x107c1f8830880a7 0x146c02981f100fb) (w 0x32c187835d0012 0xd0c1dd8095000e 0xe4c30581cb0c8e 0x42c16880eb063e))) (q (q (w 0x13ac0a484e10296 0x2622f85ed028a 0xabc0cf841300f9 0x7c411082db0502) (w 0xfbc0b9801480a7 0x8840f880530056 0xeec1ca851b097a 0x13ac004832506da)) (q (w 0x5240a2814b09c2 0x2622f802f0bda 0x56058808b0d2d 0x1994015c1ab0411) (w 0xd3c309402f849a 0x121c24c827a80a7 0x32e042867080fb 0x34637886a104bd)))) (q (q (q (w 0x942075c1530571 0x1922077c0eb06ba 0xddc30d40fd83ee 0xb842a482bc823b) (w 0x57e12285588297 0x5b20bcc1ff0111 0x7dc0c1416d8366 0x8ea0c1c24502f7)) (q (w 0x54c0fb815d0b46 0x6362b185ea8317 0x14ca0cec11b0be9 0x98c2fa41ab899e) (w 0x934356843e838b 0x15642d4848a83c3 0x19ea0f7c1f70da2 0x8120ffc343052e))) (q (q (w 0x7dc2f8853901e6 0x96c38840f38492 0x119c1f984ae842b 0x10cc04080870c4a) (w 0x11042ac8443084a 0xeca040c1f7049e 0xbe42c1408786fa 0x87e12780810882)) (q (w 0x8211dc0b90c0d 0x284005402181d2 0x16fa005c3490c6a 0x9dc299423f8bc2) (w 0x404116800684bf 0x6961c281a48503 0x27a005c3810015 0x71c228409f84c6))))))) (q (q (q (q (q (q (w 0xe8c17041c7881e 0xa1e1af83b484c7 0xc3214bc42d03c1 0x20c2ba40918122) (w 0x68c34f42a7823e 0x9040d682a50bd6 0xac626780d4835b 0x7dc10986df0cdd)) (q (w 0xae604286ae8427 0x53c2b3826f0425 0xd24040415182a2 0x87c1d9408186c6) (w 0xd241b1808106fa 0x4d609a863c8103 0x113a109c24f0d45 0x69c332421f873e))) (q (q (w 0x53e0a7824d030e 0x33c23382e5095d 0x17242a34187810a 0x116c0f382ae857b) (w 0xb3e0a9867283cf 0xb02168c427087d 0x29c31b841909fe 0xb82160c08506fe)) (q (w 0x116430242db8d86 0xcec053827a85bf 0x12b4123832d0942 0x151c18c81dc848f) (w 0x17342e281b50926 0xc0415082e5050e 0xaf213dc5fb035a 0xd841af81a70472)))) (q (q (q (w 0x17ac09486b1054a 0x69e21882450a72 0x5aa11cc3850b4d 0x8dc0fc416b8052) (w 0x159c0128532857b 0xb962138622804b 0xb82113c2270a05 0x98434242f98d8e)) (q (w 0x1d4225853308fe 0x14d203ac1f70002 0x1adc2b3426d84da 0x11ac068430184ea) (w 0xe2403343098962 0x6da033c2fd07fa 0x20c2aa430f84ca 0x14b427b431383ee))) (q (q (w 0x12602485028633 0xc961b883250c95 0x2f41a386bb0a0d 0x13aa195c661000e) (w 0x1a241958559049e 0x2f605e80e100f6 0xb82195c55709d5 0x6cc30a43418822)) (q (w 0x5b60b685668367 0xe9a0c6c1530319 0x6d42594305860a 0xa9400e82a1054e) (w 0x20c12180d901a6 0xa9e0078460803b 0xdb6299835b804a 0x116416f813504c5))))) (q (q (q (q (w 0x138a09ac299073a 0x98e26c84fb0226 0xa66091811b09c9 0xb7e268812909ad) (w 0x496092812b09c5 0x5241c7858f0335 0xd44143412b86ce 0x49609282de8337)) (q (w 0x79a0a5c0930295 0x50c25541e7851e 0x3e62b580f88287 0x1ac2143c3e70809) (w 0x4ec030428f8862 0x19e161806680c3 0xb4a09dc2ab07f1 0x7a428142d3878e))) (q (q (w 0x7ae0f5850283d3 0x140a0f8c1f10a05 0x88428142df87de 0x7ce0f985028443) (w 0x140a0f1c1e30a05 0x13c281405180a2 0x1360268502809f 0x140a023c0470a05)) (q (w 0x5bc2814225844a 0x5d60ba850282df 0x140a0b9c1730a05 0x5c4281418f831e) (w 0x64e0c9850282e3 0x140a0c8c1910a05 0x6542814197832e 0x5f60c0817c832b)))) (q (q (q (w 0x8aa02ac18100a9 0x604114422b8302 0x8a61af837a8303 0x85a1b3c2270995) (w 0xdc614481730442 0x824215843b0791 0x5bc129437b840e 0x3241448217055a)) (q (w 0x88415a416f8442 0xa260f885be842f 0x80c008842d0311 0x626017807c8023) (w 0x102215ac6cf0611 0x12dc03f846b059e 0xb3e12286cf0962 0xee417d83510891))) (q (q (w 0x35400682068613 0x174c00340d5810a 0x19521a8c225009e 0x34104438d844a) (w 0x20c121801d01b2 0x78c0d0401d823e 0x8842cb411f83d6 0xf542b841a182e6)) (q (w 0x78e21480a708c6 0x38a0f5c04f0c71 0x138203bc0770d22 0x25410e42438af6) (w 0x1a125c1730496 0x2f21c7c0770092 0x182c01b43918092 0x97c2854037868e)))))) (q (q (q (q (q (w 0x145a12fc095017e 0xa2c10b4393869e 0xfb412280ee842f 0xe8e11185688737) (w 0x2f201bc0bf006d 0xb61118005005a 0xe4205ec25f09f5 0x1da002c005044e)) (q (w 0x5cc1a8407781ca 0x86c0e4817c81cb 0x420bec0c50ba6 0x14406d401182a6) (w 0xa7c107816c8393 0x5b613081f702f6 0x5ee0b982df032d 0x7e210dc3ed08dd))) (q (q (w 0x11c2f241f9847a 0x9a41ff859c84bf 0xfd40aa83c884d3 0xd2c1bf86f886a3) (w 0x5660d881588723 0x1bea0d8c19f03cd 0x30414341e7822a 0xada060c5990a76)) (q (w 0x18b2143c2270292 0x9ac17043a7844e 0x1b0c11882570256 0x5242658287074e) (w 0x1b2a095c1f1044e 0x11341704145828a 0x1c3a118c1490d86 0x95e0a483c30d86)))) (q (q (q (w 0xbc42c7859105c1 0x7ac1c7413d827a 0x560a480150446 0xb82135c58f0d55) (w 0x5242c88369064a 0x64c2a683a685e3 0x7c41138287002a 0x95c361826b05be)) (q (w 0xe6411843258292 0x12402780068463 0xda62e185468093 0xd5204cc5750131) (w 0x19d42d0435586a6 0x6b4150825b0d36 0x1634069438f848a 0x3404e80448733))) (q (q (w 0xece06c820901a6 0xecc03f808503c9 0x79612e869908e6 0x77212ec3f30d39) (w 0xb1c30f41dd8926 0x732163c3c705a6 0xfc06c406580ca 0xc440f3403f81a6)) (q (w 0x5ea0e6c1f70b56 0x2c414a8049023e 0x5cc112821d0432 0x11641ca8602823f) (w 0x116c10f834083cf 0x101c16f82f3080e 0xe210cc1f108b6 0xb340ba8047018e))))) (q (q (q (q (w 0xdb410a84768073 0x55403a800f0112 0x15c4047806c8113 0xe74227406d82b6) (w 0xa820aac459080e 0x6fa0bac2a30db2 0x1a640ba4215830a 0x104233846b0aea)) (q (w 0x34c06c8097013a 0xf42334041822a 0x25e0fb86d0807b 0x122a0bac23d05ed) (w 0xf406b421f8562 0x12c403f857f0d32 0x96c12281ee807b 0x744167426184c2))) (q (q (w 0x74609480ff035a 0x114c1a280950dad 0xa8e1b684a4852b 0x7dc10780990bfd) (w 0xa8c0af40998252 0xde11280368547 0x914158c4c70541 0xa6402584d2859b)) (q (w 0xc2c0598007059a 0xd0c1a280350066 0x1ae407d40338a6e 0xdcc02d8047009a) (w 0x138201ac1f300e6 0xd8c18440338066 0x145a025c2490c86 0x262019c50f0066)))) (q (q (q (w 0x4a42b98559046e 0x1fc1c7851880b7 0x4a4283815f0ae6 0x96420684568133) (w 0x33c01a853305c2 0x15bc1c7810b024a 0x13bc03d807f010a 0x27c189815f09f6)) (q (w 0x33404c851f0a16 0xcc41e940338066 0x27e1a784e08133 0x143a025c1230095) (w 0x131c0ce40338066 0xca091c50f09ee 0x145c0918537013e 0x15cc13981cc8067))) (q (q (w 0x13dc27081150c1a 0xa5428341238a32 0xf82019c03308b6 0xd1404a857102b6) (w 0xcc16f84070a0e 0x49626785708067 0x17341e3831b06d1 0x146427b84e103ca)) (q (w 0xa840da81ad0336 0x27c1318245054a 0xcf20adc0330c9a 0x67626f819b88b6) (w 0xa2c1108255055d 0x13ac0f8845b093a 0x56c0ce80b50a1e 0xaec28b80330c9a))))))))) (q (q (q (q (q (q (q (q (w 0x116c10b415b8066 0x7360b983e0833b 0xcc0ad840705be 0x7320f2c6d302b7) (w 0x56c1f281e5080e 0x79c0ff40338066 0xce019815b88b2 0x5920c1c2610305)) (q (w 0xe6c28c850f0dae 0x141c1a2809502c6 0x75401e41658066 0x4a407f86db0082) (w 0xf42a084f6807b 0x8ac270850f048a 0xcc0b2864d013e 0x56c28b81650336))) (q (q (w 0x10608f85f68067 0x35c03f809d030d 0x94a04ec11501b2 0xccc00c82f5038e) (w 0x7f422d808f0282 0x77200cc373011e 0xa9415082670b8a 0x9142e681ad0d0e)) (q (w 0xdc263409f8452 0xcc1d482a104b2 0xdc08f82b0806f 0xcc1d4850f048a) (w 0x534351403789c2 0xd8c05980490322 0x13ac2fc817f049e 0x89c1b381b10082)))) (q (q (q (w 0x8640f8845b000a 0x143a01bc03709c2 0x84a020c0370736 0x64275836302a6) (w 0xcc1d2839f05c2 0xde2708041006e 0x1062ee811b0a1d 0x1774087801909d5)) (q (w 0xe941cf82e1088a 0xdc02084e10066 0xeda00cc033088a 0xb841718375013e) (w 0xe541c983a5073e 0xcc22285dd0032 0x91401e40378a1e 0xe4c22285dd0a1e))) (q (q (w 0xdc01983950032 0x120c25382c6806f 0xd4424684af0246 0x146411483c70b86) (w 0xb8c1d483350432 0x3341d2839f05c2 0xdc00c83950726 0xf601984450bba)) (q (w 0xdc01e82190da5 0x74c16982e8807b 0x107c1fb82848083 0x10428c84070b96) (w 0x116c0a9837b0c56 0xdd41da83b7062e 0xe4c1d2839f05c2 0xdc00c8033072a))))) (q (q (q (q (w 0xde01e83ed007a 0xdc22281150bb9 0xe5428b80330032 0x5cc1c640198066) (w 0x1cc03180708067 0x7cc03983230262 0xf600c851a806f 0x1062c384470a8d)) (q (w 0x141a01bc131006d 0x15ac08440638ab2 0x4cc06180e9045a 0x164026806080e3) (w 0x3ea02cc1330202 0x234074822d01f2 0x4cc0b740618266 0x27e11086a680e7))) (q (q (w 0xa4a074c45f05e1 0x88403980c903d2 0x8f4126848a80e7 0x22e045804881f3) (w 0x3ee05c828d0476 0x1afa080c45b06cd 0x179a084c0a703ee 0x49c035410f83f6)) (q (w 0x14e42e3843e80d7 0x7c408041238862 0x36e02480da8203 0x872098c2250495) (w 0x36a0adc22502e6 0x89405b812f00f2 0x22c03b408f811e 0x36e11281390d66)))) (q (q (q (w 0x1da058c0b10091 0x5d2028c14700a2 0x474261412f86be 0x7dc053841901aa) (w 0x51e1bf834b0c6a 0x130a0b2c0cf067d 0xd2c1b083b10c6a 0x108c100844282df)) (q (w 0x5fe14784b682e7 0x4920c3c2c10351 0x11ea092c48b0cfa 0xde429980e7099e) (w 0x10e4331826f045e 0x20c2b0800f0a5e 0x39e0fb820500fe 0x7ba064c0c906e1))) (q (q (w 0x16b40d5419181ce 0x7dc0ba86230916 0x139c06484e48337 0x7e410f40c989e2) (w 0xf640b583da8357 0x6c6168820482d7 0x1f429283050b39 0x142400c850c838f)) (q (w 0x1c60388006839b 0xd7c17e81c10959 0x133421e85e30a4a 0x70621883850c26) (w 0x75612683f50cc9 0x77626285db0805 0x5d20f2c45f0505 0x14820f3c4350b8e)))))) (q (q (q (q (q (w 0x820f4c51d0032 0x3b400382e10186 0x6541558047009a 0x39a010c1330326) (w 0x7dc3364047847a 0x93401581b0809b 0x19cc1ad82108057 0x1582061c1f704de)) (q (w 0x1864079815f06b6 0x1a4a073c24504ca 0xa5c2b240c5818a 0x6e42ce40f38862) (w 0x10c42d9821b037a 0x65601e85148327 0xfa2064c0c909d1 0x6c60538571042a))) (q (q (w 0xdfc09486350569 0x8dc02641bd869a 0x7be0fb820f0482 0x15840d1825b0099) (w 0x16c0f782a50542 0xd3c0fb820f0252 0xc542a4828080b7 0xe6409384d50072)) (q (w 0x156407c82350266 0x13ac04f85070602 0xd3c218850f016a 0xe628a851909ee) (w 0x1c204fc0c909d9 0x152417080590742 0x1ac26a8035062a 0x494099801b0146)))) (q (q (q (w 0x146428784eb09ee 0x11c21b80b50a2a 0x1ec1a784310602 0x141a00dc039010a) (w 0x145428784f700e6 0x2d400d809f0073 0x62200dc34f0382 0x594236405983f2)) (q (w 0x1c61bf834f05fe 0x1c4256812f048d 0x18bc292843d00b2 0x2c0c3837f0dd6) (w 0x69c1a784310036 0x64276401b869e 0x94092407389e6 0x6c0ca409f8b5a))) (q (q (w 0xe041d8819a8147 0x185432d862101ae 0x21403f85710372 0x7dc0d48651014e) (w 0x68428340c9869e 0x32428c850f0a36 0x1252064c01b0146 0x6a42b9825b00fe)) (q (w 0x4a40d68679048a 0xbbc1d54125869e 0x174420382df083a 0x146428d84f70666) (w 0x10d403d835d07e2 0x49413f81f902ea 0x9640da800b039e 0x4a433c80ff035a))))) (q (q (q (q (w 0x6c05180c9048a 0x9c02281aa8037 0xe6409383c70842 0x11c4245804d07ca) (w 0x11c0fb81bb08ca 0x41a013c34f086e 0x31c12f805f01ee 0x1160468093000e)) (q (w 0xd401b818f0041 0xacc156804501da 0x159a010c1f10266 0x167429285950132) (w 0x49c26a802104b2 0x8d40a680270732 0x122c0cc8559037e 0x143c27584f7009a))) (q (q (w 0x14b421880b50a2a 0x11c21b81f70376 0x1bd2010c195069e 0xb642db802f0076) (w 0x8a41b08041013a 0x14c1c284cd0472 0x2d42758039022a 0x10c41a783830042)) (q (w 0x69a010c1950036 0x860108195069e 0xb6407c835f0a71 0x16404286f508ce) (w 0x18d4292843d028e 0x1bac1bf81a70016 0xd3c21883910706 0xd8406586b4804f)))) (q (q (q (w 0x70c0cd837d0762 0x5a40fb80d5023a 0xd3c053857102ce 0x1c0a017c0270016) (w 0x5bc2a8403586c2 0xde1a7811d0762 0xe61be8469076d 0x81c19b842b0c3d)) (q (w 0x12d418e800d076e 0x1224242803f0136 0x3641b0835f006a 0xd3c01c80d3014a) (w 0xed419b80c0801b 0x7e40138039001a 0x13da006c34f01a6 0xee28784eb0512))) (q (q (w 0x3601783e70019 0xdea01fc53101a9 0x10601a83eb02ae 0x11fc1ec8401090d) (w 0xb0c29185450852 0xec437c86350082 0xac00681f9005e 0xec28d400d869e)) (q (w 0xee2f48086805f 0x15e4017c235005d 0xf9c01380b5001a 0x1bd404d806a801b) (w 0x1a0a020c085069e 0xd3c18d8041006a 0x10a435e80d68083 0x130c37a868d0136))))))) (q (q (q (q (q (q (w 0x2141b0835f006a 0x1161a7803900fe 0x16dc173802f0885 0x1141da83b906ee) (w 0x9c05a80390082 0xbe1f3800d069e 0x3040b983f30985 0xe60ba807f010a)) (q (w 0xe2020c2e50bf9 0x1041f383c70076 0xbc067811d006e 0xd3c013800d010a) (w 0x84005801b0042 0x4a41f38044801b 0x6d413f81f902ea 0x3fc0d6800b00b6))) (q (q (w 0x3412281290cf2 0x3600d8021004e 0x4f200dc1f10e11 0x8628784f708be) (w 0xbe00685170a2a 0xde28780090a0d 0xee0d480398a2e 0xb7c00d813b03c9)) (q (w 0x146428784f709d6 0x7c06b810b0a2e 0x9d412c85710cfa 0x1944053843704de) (w 0x6e01d8083069a 0x15c0ed80690259 0x12fc23a849708fa 0xbb417d83650976)))) (q (q (q (w 0x42404f843f03ce 0xd4c212833f03c2 0x66c312802901ae 0x6e430a801f0046) (w 0x1944053801b0ae2 0x20c03f803903ee 0xd34006803b010a 0x354087401b805e)) (q (w 0x78c322843704de 0xd340fb8651014e 0x156200fc0390862 0x79a011c02b0212) (w 0x12fc13e836505aa 0x8c00186f50932 0x5a40b3819b06aa 0x78c32b80d50ae2))) (q (q (w 0xd340fb8651014e 0xbc00d801f0072 0x183c01b4003801a 0xc00685170037) (w 0xb14201401f832a 0x123c17f84c908d6 0x1bf401f81e10922 0x10b4197827104f2)) (q (w 0x10c4329859f0716 0x35a011c34d0142 0x28432d80290206 0xbe30881a88053) (w 0x41408886350759 0xee1a686b507d2 0x51421286290c01 0x13ac02681f103c2))))) (q (q (q (q (w 0x7dc287851b08be 0x145c1a6865104b2 0x9cc014802f0076 0x194413685d501aa) (w 0x434011803903ee 0xc00f834d0142 0x2941644003801a 0xe1c19686dd0672)) (q (w 0x75433f401f85ae 0x199417681b70652 0x8e1a682450a72 0x12a425f801f06c9) (w 0x8c15e802b0922 0x14e433282ed051e 0xd3400e834d048a 0x17340d684948047))) (q (q (w 0x2141a682450226 0x55427b402980fe 0xa4017c5190a36 0xec362802e8077) (w 0xc0118517069a 0x6b433f4023801a 0xe1c36e8525019e 0x19c04181230652)) (q (w 0x91429c866505da 0x1be4259402f869a 0x55c2a3834d070e 0x9a415e802b0412) (w 0x14e433282ed00ce 0xbe017834d048a 0x146c27b81d709d5 0x141a014c0830052)))) (q (q (q (w 0x146c27b84eb026a 0xa40af86c5003a 0x8c0178517069a 0xc9a00ec003001a) (w 0x154c1704023848a 0x16c41a1855f061a 0x146427b84eb072e 0x652014c07b0a2a)) (q (w 0x7400180290046 0xc7c33d40298106 0x13dc2758397077a 0x20c00180230a2a) (w 0x65400e8029079e 0xa60068517003a 0x145427b863100c5 0x7401482450046))) (q (q (w 0x65400685170006 0x8c27b4003803a 0x14540c185070c62 0x145400d8020801b) (w 0x3e2006c003001a 0x6140a8401b8b52 0x11c00d401d8356 0x740df401b8322)) (q (w 0x7dc15c84370dbe 0x16dc021809c803b 0x17042a582ea8043 0x71c03e838303a6) (w 0x54c0c981d50ce6 0xbf401040238862 0xe14266836106be 0x69c011402180a6)))))) (q (q (q (q (q (w 0x72014c3930a2e 0x6e36f84370036 0x145c00d80210051 0x36001800d0726) (w 0x1a2c015824502fd 0x1a3c091401d869a 0x19a4067842d0dba 0x7401b402981a2)) (q (w 0xca4014401d8362 0x91429c85eb05da 0xa6041834d0862 0x143c004818103c9) (w 0x7404184eb0052 0x13dc001800d075e 0x189c29480388013 0x341a683af0012))) (q (q (w 0x12b4253801e8013 0x9c038843d03ba 0x10c4375862f06fe 0x842928059069a) (w 0x1bac1bf81bd0036 0x341a680090a2e 0x360ca80098006 0x63412882ed0021)) (q (w 0x90c24f8037048a 0xfb438384eb03ae 0x3428d834d02a6 0x4200dc0030012) (w 0xfb40a98251079a 0x76119823e8023 0x7e1a6824503a1 0x1c207817700c9)))) (q (q (q (w 0x7403c82530552 0xa44141814b0302 0x7c287845b0c12 0x2c27584f70ade) (w 0xc28d8517016a 0x1384004800d0036 0xe9c14d82868007 0x2626e81f108be)) (q (w 0x4e41ab804901b9 0xc92005c0030172 0x117c0f5828702b2 0x141a006c22703e2) (w 0x6e0018033061e 0xa7a00ec0330a0d 0x13042be80250366 0x1d40ab800b09fa))) (q (q (w 0x9140af856100f6 0x7340fb86a50032 0x2e00180330036 0x117c004819f050d) (w 0xcc00c80e903e2 0x1454005850f0006 0x2f2004c5170a32 0x13da005c0030172)) (q (w 0x141c06d801b8b02 0xe400485170006 0x1b1c13582568013 0xa00fc14908be) (w 0x145c187850f001a 0x146a004c009088a 0x141c006c003023e 0x9e0aa851a8043))))) (q (q (q (q (w 0x11640d7810b05b5 0x13dc28d81c50d82 0x2401082df004e 0x117409540278a2e) (w 0x34282850d0053 0x9c28b80090006 0xa6014851a801b 0x3410580030a1e)) (q (w 0x2628b8009004e 0xc06f808b01c5 0x260048518801b 0x89405f80e501c1) (w 0x1452013c55b0a0e 0x141a00ec003003a 0xc010837f0262 0x741e780090692))) (q (q (w 0x46c1c0827a803b 0x204044815e8057 0x2400180cd094a 0x65400e83cf005f) (w 0x80c1538204806f 0x6da01cc003019a 0x7401b8265079e 0x11e42408178803b)) (q (w 0x7dc0568038806f 0x33431086f28073 0x814101800f0006 0x5d201dc34903ee) (w 0xe04327827d06c2 0x14cc2b881b90076 0x3c01b849b0072 0xc0668203040a)))) (q (q (q (w 0xde004808103ee 0x2ac29a86e50ae1 0xfe00e850e8073 0x1060f885d7056d) (w 0x7dc1c086210071 0x150c02040398012 0x8d400480810072 0x65401b823d049a)) (q (w 0xfc11383cf003a 0xab2010c0210006 0x150c12c823503e2 0xdfc04085250076) (w 0xc11383490a52 0x8400e850f006f 0x141c01cc3cf0012 0x56c058817a8083))) (q (q (w 0xe426d81f10082 0xfc00180cd003a 0x13c27c86668073 0x10600182270072) (w 0x89c020806d032d 0xfc0f882df0006 0x13b407d84e48083 0x2429685430082)) (q (w 0x89c01c8021079e 0x242ab8003007e 0x1452010c021079e 0xcc282403f8072) (w 0x1401340338a22 0xe40108033007e 0x144a00ec003003a 0x972010c01d005e)))))))) (q (q (q (q (q (q (w 0xddc248848d006a 0xec12d869b06fa 0x83c35282450546 0x2040fb8003019a) (w 0xefa010c0210a1e 0xe74001813908b2 0x123a013c4a309ee 0xdbc2de84eb0dc2)) (q (w 0x3c0b6802706ba 0xbe12285590ac2 0xbc00086e90049 0x15642b0800f03ee) (w 0xd740134001848a 0x146c0fb80010c46 0x8400485170a1e 0x2600e85188003))) (q (q (w 0x20428d810109d5 0xa007c0010006 0x400785170052 0x32000c1950416) (w 0x3e00180770162 0x13ac047802b09ed 0xc31d804b0a0e 0x86000850f048a)) (q (w 0x11441fd83c702d5 0xa9412c81d908b2 0x42c08b85cd0542 0x36c00784d509ee) (w 0x141c28d822500a2 0x145c3698003048a 0x7428780090042 0x428340098002)))) (q (q (q (w 0x13dc1c085de8003 0xc1c0ce810b09d6 0x7c400182270202 0x5437785170a36) (w 0x65400180090002 0x143c2ec85068003 0x3d425c40098002 0xa841768389070e)) (q (w 0x91433285390a4a 0x24283850f04ca 0xdc28340098002 0x141c2c484f68043) (w 0x5240f5800d015e 0x89c00080210a2e 0x13aa004c0030012 0x69402584f7011e))) (q (q (w 0x3600183490a1e 0xc06d801b0a1d 0x24000800d0a2e 0x13ac0a0800e801b) (w 0x156c0e484d4801f 0x4dc27581710242 0x89405b808f0b36 0xc0c007401b8006)) (q (w 0xd241bf801b09ee 0x5428b8003044a 0xc0048001001a 0x2601e80018a2a) (w 0xc06680e70a0d 0x17e2006c0090a1e 0x7413b8211012a 0xc000800503ee))))) (q (q (q (q (w 0x89c00080fb09ee 0x141c0048003001a 0x17dc2c28346800b 0x1405f8225003a) (w 0x3aa000c0010006 0x4122853906ba 0x41f6850f007a 0x14640b18000800b)) (q (w 0xc6428d40098a0e 0x18402a400d8032 0x3e0a58549000e 0x1cc00ac24f0dc5) (w 0x182c06e800f0656 0x3405c81370a7e 0x156c0008005066a 0x36001800906d6))) (q (q (w 0x13ec00dc70d05f1 0xd141ba85270a7a 0x3400180050c16 0xb8422f8704803b) (w 0x5240e580218122 0x74059800b000e 0xc004836b000a 0x52400d400b801a)) (q (w 0x6e00181cb000a 0x72c00d80210a9d 0xcd400581e90292 0x340018009000a) (w 0x3c00a84ee8017 0x14fc26e860b01ba 0x3400580b9026e 0x14001836b0ab6)))) (q (q (q (w 0x2628380090002 0x156c15f801701c1 0xb430582dd06b2 0xebc05f82230c9a) (w 0x2400280190006 0x174037400b8a2e 0xb2c0f6803105c2 0x106c0be80c50ba6)) (q (w 0x2ec02a80070642 0x524386801301c6 0x1411180010016 0x1e0018009017e) (w 0x1c00282230d4d 0x1628a80090006 0x143c003c39b0001 0x33406181f88013))) (q (q (w 0xbfc2c5400b8006 0x173c106811d0aa2 0x197c24580fd08ce 0x155c2b6837f0016) (w 0x168c1a480970dbe 0x1b32005c00103ee 0x10f40ef85470232 0x58421280fd0d2a)) (q (w 0x15c408e833b0cbe 0x2ac136838104e6 0xd2400080970a6a 0x13dc2d2851a801b) (w 0x16bc0548695039e 0x3f40ae823501f2 0xc2a181530dc6 0x2c000809703ee)))))) (q (q (q (w 0x62c14e8005001a 0x13da005c001000a 0x2c28b8003003e 0x146a006c0050b12) (w 0xc22f82570462 0x24006800b0a2e 0xf5c0a740098a0e 0x11b42a384ad01e6)) (q (w 0x1bac08c82390452 0x41bf843d0c5e 0x146c00283490862 0x5041d1845b09aa) (w 0x2e00180090a1e 0xe8c22d80230a35 0xc00580f10a1e 0x1c00080090416))) (q (q (w 0x44280856c8017 0x50c0fa845b0a36 0x24000850f0446 0xc09f80050692) (w 0x13ac28b80070016 0xc380850e800b 0x13ac00380050012 0xc12780ee8007)) (w 0x83ed0002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2505381 : (runProg 5 (evenMask 217) (s2505381,get4 s2505381 0) p2505381).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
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
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  intro h28 h36 h42 h56 h59 h64 h100 h108 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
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
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have u26 := (R (R (R Z4038 u36 36) u90 90) u100 100)
  have u50 := (R (R (R Z4106 u36 36) u100 100) u114 114)
  have u60 := (R (R (R Z4111 u36 36) u100 100) u124 124)
  have u62 := (R (R (R Z4112 u36 36) u100 100) u126 126)
  have good : Claims4 f s2505381 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u26 Z1305 26),Z2825,(R u1 Z9 1)⟩,⟨(R u26 Z465 26),Z1580,Z3501,(R u26 Z465 26)⟩,⟨Z723,(R u37 Z1970 37),Z4019,Z723⟩,⟨Z989,Z2389,Z989,Z989⟩⟩,⟨⟨(R u1 Z92 1),Z1425,(R u120 Z2910 120),(R u1 Z92 1)⟩,⟨Z519,(R (R (R Z1629 u28 28) u64 64) u160 160),Z3612,Z519⟩,⟨Z792,Z2046,Z4140,Z792⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2421,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z155,(R u26 Z1511 26),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),Z155⟩,⟨Z550,Z1765,Z3756,Z550⟩,⟨Z815,Z2214,Z815,Z815⟩,⟨(R u21 Z1144 21),Z2485,(R u21 Z1144 21),(R u21 Z1144 21)⟩⟩,⟨⟨Z334,Z1558,Z3317,Z334⟩,⟨(R Z615 u108 108),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z3928 u36 36) u100 100),(R Z615 u108 108)⟩,⟨Z944,(R u62 Z2343 62),Z944,Z944⟩,⟨Z1213,(R (R Z2642 u113 113) u123 123),Z1213,Z1213⟩⟩⟩,⟨⟨⟨Z35,(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),(R u120 Z2838 120),Z35⟩,⟨(R Z481 u42 42),Z1585,Z3519,(R Z481 u42 42)⟩,⟨Z773,(R Z1983 u167 167),Z4055,Z773⟩,⟨(R (R Z1013 u28 28) u148 148),Z2399,(R (R Z1013 u28 28) u148 148),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1444 u90 90) u124 124),(R u57 Z2926 57),(R u1 Z104 1)⟩,⟨Z528,Z1643,Z3651,Z528⟩,⟨Z796,(R u120 Z2053 120),Z796,Z796⟩,⟨(R u21 Z1081 21),Z2427,(R u21 Z1081 21),(R u21 Z1081 21)⟩⟩,⟨⟨Z175,(R u62 Z1516 62),(R (R (R Z3233 u59 59) u64 64) u191 191),Z175⟩,⟨Z557,(R (R Z1788 u33 33) u36 36),Z3825,Z557⟩,⟨Z822,(R u60 Z2229 60),Z822,Z822⟩,⟨(R u85 Z1166 85),(R (R (R u50 Z2563 50) u58 58) u178 178),(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨(R Z376 u136 136),Z1562,Z3322,(R Z376 u136 136)⟩,⟨Z645,(R u37 Z1910 37),Z3946,Z645⟩,⟨Z956,Z2359,Z956,Z956⟩,⟨Z1219,(R u50 Z2651 50),Z1219,Z1219⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2849,(R u1 Z44 1)⟩,⟨(R u106 Z500 106),Z1589,Z3525,(R u106 Z500 106)⟩,⟨Z782,(R u101 Z1997 101),Z4069,Z782⟩,⟨Z1036,Z2412,Z1036,Z1036⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1475 85),(R u62 (R u57 Z3106 57) 62),(R u65 Z126 65)⟩,⟨Z541,Z1655,Z3668,Z541⟩,⟨Z805,(R (R Z2086 u33 33) u42 42),Z805,Z805⟩,⟨(R u85 Z1107 85),Z2439,(R u85 Z1107 85),(R u85 Z1107 85)⟩⟩,⟨⟨Z184,(R u62 Z1520 62),(R (R Z3259 u123 123) u125 125),Z184⟩,⟨(R (R Z586 u28 28) u140 140),(R (R Z1814 u97 97) u100 100),Z3895,(R (R Z586 u28 28) u140 140)⟩,⟨(R u26 Z897 26),(R u37 Z2278 37),(R u26 Z897 26),(R u26 Z897 26)⟩,⟨Z1187,Z2600,Z1187,Z1187⟩⟩,⟨⟨Z404,Z1569,Z3351,Z404⟩,⟨Z671,(R u101 Z1933 101),Z3954,Z671⟩,⟨Z970,Z2370,Z970,Z970⟩,⟨(R u120 Z1226 120),Z2753,(R u120 Z1226 120),(R u120 Z1226 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z1389 u89 89) u123 123),(R u120 Z2906 120),(R u65 Z68 65)⟩,⟨Z515,Z1598,Z3608,Z515⟩,⟨Z786,Z2020,(R (R Z4107 u36 36) u100 100),Z786⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2416,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z139,(R u62 Z1504 62),(R u57 Z3118 57),Z139⟩,⟨Z545,Z1712,Z3742,Z545⟩,⟨Z810,(R (R Z2191 u59 59) u171 171),Z810,Z810⟩,⟨(R u21 Z1140 21),(R (R Z2461 u64 64) u176 176),(R u21 Z1140 21),(R u21 Z1140 21)⟩⟩,⟨⟨Z284,Z1553,(R u120 Z3298 120),Z284⟩,⟨(R (R Z591 u28 28) u140 140),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3919,(R (R Z591 u28 28) u140 140)⟩,⟨(R (R (R Z934 u81 81) u90 90) u114 114),(R u101 Z2304 101),(R (R (R Z934 u81 81) u90 90) u114 114),(R (R (R Z934 u81 81) u90 90) u114 114)⟩,⟨Z1196,(R (R Z2615 u59 59) u179 179),Z1196,Z1196⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z1573,Z3415,(R (R Z455 u89 89) u105 105)⟩,⟨Z705,(R u37 Z1959 37),Z3971,Z705⟩,⟨Z980,Z2385,Z980,Z980⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R (R Z2804 u114 114) u117 117) u126 126),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R (R Z2829 u53 53) u56 56),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u26 Z471 26),Z1582,Z3505,(R u26 Z471 26)⟩,⟨Z734,(R u37 Z1971 37),(R (R Z4022 u36 36) u100 100),Z734⟩,⟨Z990,Z2390,Z990,Z990⟩⟩,⟨⟨(R u1 Z100 1),Z1426,(R u57 Z2923 57),(R u1 Z100 1)⟩,⟨Z520,(R (R (R Z1631 u28 28) u64 64) u160 160),Z3613,Z520⟩,⟨Z793,(R u120 Z2047 120),Z793,Z793⟩,⟨(R u21 Z1077 21),Z2424,(R u21 Z1077 21),(R u21 Z1077 21)⟩⟩,⟨⟨Z158,(R u26 Z1512 26),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),Z158⟩,⟨Z551,Z1782,Z3820,Z551⟩,⟨Z817,(R (R (R Z2217 u105 105) u108 108) u123 123),Z817,Z817⟩,⟨(R Z1154 u151 151),(R Z2486 u108 108),(R Z1154 u151 151),(R Z1154 u151 151)⟩⟩,⟨⟨Z335,Z1559,Z3318,Z335⟩,⟨(R Z616 u108 108),Z1905,Z3931,(R Z616 u108 108)⟩,⟨Z945,(R u62 Z2345 62),Z945,Z945⟩,⟨(R u120 Z1215 120),(R (R Z2646 u113 113) u123 123),(R u120 Z1215 120),(R u120 Z1215 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1341,(R u120 Z2839 120),(R u1 Z37 1)⟩,⟨(R u106 Z489 106),Z1586,Z3521,(R u106 Z489 106)⟩,⟨Z777,(R u101 Z1985 101),Z4056,Z777⟩,⟨(R (R Z1014 u28 28) u148 148),Z2401,(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1446 u90 90) u124 124),(R u57 Z2927 57),(R u65 Z116 65)⟩,⟨Z531,Z1645,Z3661,Z531⟩,⟨Z797,(R u120 Z2057 120),Z797,Z797⟩,⟨(R u21 Z1083 21),Z2428,(R u21 Z1083 21),(R u21 Z1083 21)⟩⟩,⟨⟨Z178,(R u26 Z1517 26),(R (R (R Z3234 u59 59) u64 64) u191 191),Z178⟩,⟨Z559,Z1808,Z3854,Z559⟩,⟨Z823,Z2230,Z823,Z823⟩,⟨(R u85 Z1167 85),(R (R (R u50 Z2565 50) u58 58) u178 178),(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩,⟨⟨Z400,Z1563,Z3325,Z400⟩,⟨Z647,(R u37 Z1911 37),(R (R Z3949 u36 36) u100 100),Z647⟩,⟨(R Z957 u17 17),(R u106 Z2362 106),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u120 Z1221 120),(R u60 Z2656 60),(R u120 Z1221 120),(R u120 Z1221 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2858 u117 117),(R u65 Z63 65)⟩,⟨(R u106 Z503 106),Z1591,Z3545,(R u106 Z503 106)⟩,⟨Z783,(R u101 Z1999 101),Z4072,Z783⟩,⟨Z1037,Z2413,Z1037,Z1037⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1496 u89 89) u125 125),(R u62 (R u57 Z3111 57) 62),(R u65 Z127 65)⟩,⟨Z542,Z1656,Z3670,Z542⟩,⟨Z806,(R (R u106 (R Z2165 u105 105) 106) u108 108),Z806,Z806⟩,⟨(R u21 Z1130 21),(R (R Z2456 u64 64) u176 176),(R u21 Z1130 21),(R u21 Z1130 21)⟩⟩,⟨⟨(R Z189 u100 100),Z1529,(R (R Z3260 u123 123) u125 125),(R Z189 u100 100)⟩,⟨(R (R Z588 u28 28) u140 140),(R (R Z1815 u97 97) u100 100),Z3897,(R (R Z588 u28 28) u140 140)⟩,⟨(R u50 (R u26 Z898 26) 50),(R u37 Z2281 37),(R u50 (R u26 Z898 26) 50),(R u50 (R u26 Z898 26) 50)⟩,⟨Z1190,Z2607,Z1190,Z1190⟩⟩,⟨⟨Z405,Z1570,Z3353,Z405⟩,⟨Z684,(R u101 Z1934 101),Z3960,Z684⟩,⟨Z971,(R u106 Z2373 106),Z971,Z971⟩,⟨(R u120 Z1227 120),(R u62 (R u50 Z2770 50) 62),(R u120 Z1227 120),(R u120 Z1227 120)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1390 u89 89) u123 123),(R u120 Z2907 120),Z88⟩,⟨Z516,Z1605,Z3609,Z516⟩,⟨Z787,Z2026,(R (R Z4113 u36 36) u100 100),Z787⟩,⟨(R u85 Z1060 85),Z2417,(R u85 Z1060 85),(R u85 Z1060 85)⟩⟩,⟨⟨Z146,(R u26 Z1506 26),(R u62 Z3178 62),Z146⟩,⟨Z546,(R (R (R Z1734 u33 33) u36 36) u42 42),Z3746,Z546⟩,⟨Z811,(R (R Z2193 u59 59) u171 171),Z811,Z811⟩,⟨(R u21 Z1141 21),(R Z2482 u108 108),(R u21 Z1141 21),(R u21 Z1141 21)⟩⟩,⟨⟨Z288,Z1554,(R u120 Z3299 120),Z288⟩,⟨Z612,(R u101 Z1889 101),Z3922,Z612⟩,⟨Z936,(R (R Z2325 u105 105) u125 125),Z936,Z936⟩,⟨(R Z1204 u56 56),(R (R Z2616 u59 59) u179 179),(R Z1204 u56 56),(R Z1204 u56 56)⟩⟩,⟨⟨Z459,Z1574,Z3445,Z459⟩,⟨Z719,(R u37 Z1960 37),Z3972,Z719⟩,⟨Z982,Z2386,Z982,Z982⟩,⟨(R u57 (R u26 Z1245 26) 57),Z2806,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),(R (R Z2830 u53 53) u56 56),(R u65 Z19 65)⟩,⟨(R u26 Z473 26),Z1583,Z3506,(R u26 Z473 26)⟩,⟨Z743,(R u37 Z1972 37),Z4050,Z743⟩,⟨Z992,Z2392,Z992,Z992⟩⟩,⟨⟨(R u1 Z102 1),Z1428,(R u57 Z2924 57),(R u1 Z102 1)⟩,⟨Z521,(R (R (R Z1632 u28 28) u64 64) u160 160),Z3641,Z521⟩,⟨Z794,(R u120 Z2051 120),Z794,Z794⟩,⟨(R u21 Z1078 21),Z2425,(R u21 Z1078 21),(R u21 Z1078 21)⟩⟩,⟨⟨(R Z164 u36 36),(R u62 (R u26 Z1513 26) 62),Z3211,(R Z164 u36 36)⟩,⟨Z554,Z1785,Z3821,Z554⟩,⟨Z819,(R (R (R Z2219 u105 105) u108 108) u123 123),Z819,Z819⟩,⟨(R u85 Z1156 85),(R Z2487 u108 108),(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨Z343,Z1560,Z3319,Z343⟩,⟨(R Z617 u108 108),(R u37 Z1907 37),Z3940,(R Z617 u108 108)⟩,⟨Z946,(R Z2351 u42 42),Z946,Z946⟩,⟨Z1216,Z2647,Z1216,Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1358,(R u120 Z2840 120),(R u1 Z38 1)⟩,⟨(R u106 Z492 106),Z1587,Z3522,(R u106 Z492 106)⟩,⟨Z778,(R u101 Z1995 101),Z4064,Z778⟩,⟨(R (R Z1015 u28 28) u148 148),Z2409,(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1449 21),(R u57 Z2928 57),(R u65 Z118 65)⟩,⟨Z532,Z1653,Z3663,Z532⟩,⟨Z801,(R u57 Z2076 57),Z801,Z801⟩,⟨(R u21 Z1085 21),Z2432,(R u21 Z1085 21),(R u21 Z1085 21)⟩⟩,⟨⟨Z179,(R u62 (R u26 Z1518 26) 62),(R (R (R Z3236 u59 59) u64 64) u191 191),Z179⟩,⟨Z565,Z1811,Z3866,Z565⟩,⟨Z883,(R u60 Z2233 60),Z883,Z883⟩,⟨Z1180,(R (R (R u50 Z2567 50) u58 58) u178 178),Z1180,Z1180⟩⟩,⟨⟨Z401,Z1565,Z3327,Z401⟩,⟨Z648,(R u37 Z1913 37),Z3951,Z648⟩,⟨(R Z959 u17 17),(R u106 Z2366 106),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1222,(R u60 (R u50 Z2662 50) 60),Z1222,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u120 Z2895 120),(R u65 Z64 65)⟩,⟨Z512,Z1592,Z3546,Z512⟩,⟨Z784,Z2009,(R (R Z4104 u36 36) u100 100),Z784⟩,⟨Z1038,Z2414,Z1038,Z1038⟩⟩,⟨⟨(R u65 Z129 65),Z1500,(R u62 (R u57 Z3112 57) 62),(R u65 Z129 65)⟩,⟨Z543,Z1657,Z3689,Z543⟩,⟨Z807,Z2170,Z807,Z807⟩,⟨(R u21 Z1131 21),(R (R Z2458 u64 64) u176 176),(R u21 Z1131 21),(R u21 Z1131 21)⟩⟩,⟨⟨(R Z190 u100 100),Z1540,(R Z3261 u125 125),(R Z190 u100 100)⟩,⟨(R (R Z589 u28 28) u140 140),(R u37 Z1873 37),(R (R Z3906 u36 36) u100 100),(R (R Z589 u28 28) u140 140)⟩,⟨(R u50 (R u26 Z901 26) 50),(R u37 Z2284 37),(R u50 (R u26 Z901 26) 50),(R u50 (R u26 Z901 26) 50)⟩,⟨Z1193,Z2610,Z1193,Z1193⟩⟩,⟨⟨(R u1 Z408 1),Z1571,Z3376,(R u1 Z408 1)⟩,⟨Z687,(R u101 Z1937 101),Z3966,Z687⟩,⟨Z972,Z2382,Z972,Z972⟩,⟨(R u120 Z1228 120),(R u62 (R u50 Z2771 50) 62),(R u120 Z1228 120),(R u120 Z1228 120)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z1391 u89 89) u123 123),(R u120 Z2908 120),(R u1 Z90 1)⟩,⟨Z517,Z1606,Z3610,Z517⟩,⟨Z788,(R (R Z2034 u36 36) u56 56),Z4124,Z788⟩,⟨(R u85 Z1062 85),Z2418,(R u85 Z1062 85),(R u85 Z1062 85)⟩⟩,⟨⟨Z149,(R u62 (R u26 Z1507 26) 62),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z149⟩,⟨Z547,(R u106 Z1756 106),Z3747,Z547⟩,⟨Z813,(R (R Z2194 u59 59) u171 171),Z813,Z813⟩,⟨(R u21 Z1142 21),(R Z2483 u108 108),(R u21 Z1142 21),(R u21 Z1142 21)⟩⟩,⟨⟨Z289,Z1556,Z3300,Z289⟩,⟨(R Z613 u108 108),(R u101 Z1891 101),Z3924,(R Z613 u108 108)⟩,⟨Z941,Z2329,Z941,Z941⟩,⟨(R Z1205 u56 56),(R (R Z2618 u59 59) u179 179),(R Z1205 u56 56),(R Z1205 u56 56)⟩⟩,⟨⟨Z460,Z1577,Z3475,Z460⟩,⟨Z720,(R u37 Z1961 37),Z3980,Z720⟩,⟨(R Z985 u81 81),Z2387,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u57 Z1248 57),Z2823,(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u120 Z2837 120),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u26 Z476 26),Z1584,Z3517,(R u26 Z476 26)⟩,⟨Z771,(R u37 Z1974 37),(R (R Z4053 u36 36) u100 100),Z771⟩,⟨(R (R Z1011 u28 28) u148 148),Z2394,(R (R Z1011 u28 28) u148 148),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z103 1),Z1437,(R u57 Z2925 57),(R u1 Z103 1)⟩,⟨Z522,Z1637,Z3645,Z522⟩,⟨Z795,Z2052,Z795,Z795⟩,⟨(R u21 Z1080 21),Z2426,(R u21 Z1080 21),(R u21 Z1080 21)⟩⟩,⟨⟨Z173,(R u62 Z1515 62),(R (R (R Z3232 u59 59) u64 64) u191 191),Z173⟩,⟨Z556,(R (R Z1787 u33 33) u36 36),Z3823,Z556⟩,⟨Z821,(R (R (R Z2220 u105 105) u108 108) u123 123),Z821,Z821⟩,⟨(R u85 Z1157 85),(R u57 (R u50 Z2490 50) 57),(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩,⟨⟨(R Z352 u69 69),Z1561,Z3321,(R Z352 u69 69)⟩,⟨(R Z640 u5 5),(R u37 Z1908 37),Z3945,(R Z640 u5 5)⟩,⟨Z954,(R u106 Z2356 106),Z954,Z954⟩,⟨(R u120 Z1217 120),(R u60 (R u50 Z2649 50) 60),(R u120 Z1217 120),(R u120 Z1217 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u120 Z2841 120),(R u1 Z43 1)⟩,⟨(R u106 Z498 106),Z1588,Z3524,(R u106 Z498 106)⟩,⟨Z781,(R u101 Z1996 101),(R (R Z4067 u36 36) u100 100),Z781⟩,⟨Z1023,Z2411,Z1023,Z1023⟩⟩,⟨⟨(R u65 Z125 65),(R Z1470 u157 157),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u65 Z125 65)⟩,⟨Z539,Z1654,Z3665,Z539⟩,⟨Z804,(R u57 Z2080 57),Z804,Z804⟩,⟨(R u85 Z1106 85),Z2435,(R u85 Z1106 85),(R u85 Z1106 85)⟩⟩,⟨⟨Z181,(R u62 (R u26 Z1519 26) 62),(R (R Z3258 u123 123) u125 125),Z181⟩,⟨Z566,(R (R Z1813 u97 97) u100 100),Z3868,Z566⟩,⟨(R u26 Z894 26),(R u60 Z2242 60),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1182,Z2594,Z1182,Z1182⟩⟩,⟨⟨Z403,Z1566,Z3328,Z403⟩,⟨(R Z665 u69 69),(R u101 Z1932 101),Z3952,(R Z665 u69 69)⟩,⟨Z967,(R u106 Z2368 106),Z967,Z967⟩,⟨(R u120 Z1223 120),(R u120 Z2680 120),(R u120 Z1223 120),(R u120 Z1223 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1388 u89 89),(R u120 Z2904 120),(R u65 Z65 65)⟩,⟨Z513,Z1596,Z3548,Z513⟩,⟨Z785,Z2011,(R (R Z4105 u36 36) u100 100),Z785⟩,⟨Z1040,Z2415,Z1040,Z1040⟩⟩,⟨⟨(R u65 Z130 65),(R u26 Z1501 26),(R u57 Z3117 57),(R u65 Z130 65)⟩,⟨Z544,Z1658,Z3703,Z544⟩,⟨Z809,Z2188,Z809,Z809⟩,⟨(R u21 Z1133 21),(R (R Z2460 u64 64) u176 176),(R u21 Z1133 21),(R u21 Z1133 21)⟩⟩,⟨⟨(R Z272 u5 5),(R (R Z1551 u90 90) u126 126),(R (R Z3263 u123 123) u125 125),(R Z272 u5 5)⟩,⟨(R (R Z590 u28 28) u140 140),(R u37 Z1879 37),Z3909,(R (R Z590 u28 28) u140 140)⟩,⟨(R u50 (R u26 Z903 26) 50),(R u37 Z2287 37),(R u50 (R u26 Z903 26) 50),(R u50 (R u26 Z903 26) 50)⟩,⟨Z1194,Z2613,Z1194,Z1194⟩⟩,⟨⟨(R u65 Z434 65),Z1572,Z3412,(R u65 Z434 65)⟩,⟨Z702,(R u101 Z1938 101),(R (R Z3969 u36 36) u100 100),Z702⟩,⟨Z979,Z2383,Z979,Z979⟩,⟨(R u57 (R u26 Z1239 26) 57),(R u120 Z2795 120),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z1393 u89 89) u123 123),(R u120 Z2909 120),(R u1 Z91 1)⟩,⟨Z518,(R (R (R Z1628 u28 28) u64 64) u160 160),Z3611,Z518⟩,⟨Z789,(R u120 Z2045 120),Z4134,Z789⟩,⟨(R u85 Z1066 85),Z2420,(R u85 Z1066 85),(R u85 Z1066 85)⟩⟩,⟨⟨Z152,(R u62 Z1510 62),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),Z152⟩,⟨Z548,(R (R (R Z1761 u97 97) u100 100) u114 114),Z3749,Z548⟩,⟨Z814,(R (R Z2195 u59 59) u171 171),Z814,Z814⟩,⟨(R u21 Z1143 21),(R Z2484 u108 108),(R u21 Z1143 21),(R u21 Z1143 21)⟩⟩,⟨⟨Z331,Z1557,(R u120 Z3310 120),Z331⟩,⟨(R Z614 u108 108),(R u101 Z1895 101),Z3925,(R Z614 u108 108)⟩,⟨Z943,(R u62 Z2332 62),Z943,Z943⟩,⟨(R Z1206 u56 56),(R (R Z2641 u113 113) u123 123),(R Z1206 u56 56),(R Z1206 u56 56)⟩⟩,⟨⟨(R u26 Z462 26),Z1579,Z3500,(R u26 Z462 26)⟩,⟨Z721,(R u37 Z1969 37),Z4018,Z721⟩,⟨(R Z988 u81 81),Z2388,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u57 Z1251 57),Z2824,(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2505381 ok2505381)
