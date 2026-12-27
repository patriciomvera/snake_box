import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2755182 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 115457138711701987074490430) (lf 57349) (lf 57349)) (node (lf 123705863954585) (lf 15301640227) (lf 123705863954585) (lf 123705863954585)) (lf 68723570860085) (lf 69825364418591)) (node (node (lf 86321394720901) (lf 3522857) (lf 86321394720901) (lf 86321394720901)) (node (lf 8486322024707362447522) (lf 138551351017536) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 9371810785588751548590) (lf 9076870068535266394310)) (node (node (lf 30238650327059) (lf 3424615) (lf 30238650327059) (lf 30238650327059)) (lf 7449468967) (lf 1794243) (lf 140203773452495)) (node (node (lf 85837127663781805736230924) (lf 100065759117336) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 9002839869819446395028) (lf 122609976533143) (lf 2023543))) (node (node (node (lf 2483101701) (lf 70927023808577) (lf 2483101701) (lf 2483101701)) (node (lf 319523) (lf 13087604776) (lf 319523) (lf 319523)) (lf 139100906021021) (lf 122609976598687)) (node (node (lf 113810124972175) (lf 3408183) (lf 113810124972175) (lf 113810124972175)) (node (lf 128104447402121) (lf 16912449603) (lf 128104447402121) (lf 128104447402121)) (lf 106115691323553) (lf 66527500509225)) (node (node (lf 118208171532435) (lf 3539315) (lf 118208171532435) (lf 118208171532435)) (lf 35737416605737) (lf 15906611405) (lf 130857454665904)) (node (node (lf 8117414155484147122316) (lf 92369446043676) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 7010591510958326464662) (lf 8120885273) (lf 17114783927))) (node (node (node (lf 1543577607) (lf 3416479) (lf 1543577607) (lf 1543577607)) (node (lf 99517413531813) (lf 117659824472116) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808193998979228) (lf 123709957996704)) (node (node (lf 1812111379) (lf 3547567) (lf 1812111379) (lf 1812111379)) (node (lf 1532077) (lf 14362173526) (lf 1532077) (lf 1532077)) (lf 1859779) (lf 909419)) (node (node (lf 101715631349911) (lf 3359103) (lf 101715631349911) (lf 101715631349911)) (lf 12953460909) (lf 14966972559) (lf 2056437)) (node (node (lf 105014032031887) (lf 10940039198) (lf 105014032031887) (lf 105014032031887)) (lf 106115288703145) (lf 14832853147) (lf 8389615707))) (node (node (node (lf 22541666230281) (lf 3440925) (lf 22541666230281) (lf 22541666230281)) (node (lf 56628003282983) (lf 126456051843126) (lf 56628003282983) (lf 56628003282983)) (lf 106115691405471) (lf 8707908163813707907236)) (node (node (lf 3556974613) (lf 3424599) (lf 3556974613) (lf 3556974613)) (node (lf 11879686309) (lf 138553766936676) (lf 11879686309) (lf 11879686309)) (lf 118211393151111) (lf 16980484269)) (node (node (lf 102815008792731) (lf 13087408144) (lf 102815008792731) (lf 102815008792731)) (lf 12282388627) (lf 5839151123) (lf 8389599349)) (node (node (lf 35736342749201) (lf 11274616867) (lf 35736342749201) (lf 35736342749201)) (lf 4228358203) (lf 139103322218715) (lf 114852675792889672658288700)))) (node (node (node (node (lf 1106053) (lf 140204578693311) (lf 1106053) (lf 1106053)) (node (lf 106113677893785) (lf 1925155) (lf 106113677893785) (lf 106113677893785)) (lf 35738221912093) (lf 140202833862875)) (node (node (lf 112711552868493) (lf 3260715) (lf 112711552868493) (lf 112711552868493)) (node (lf 1384489) (lf 14362001475) (lf 1384489) (lf 1384489)) (lf 9371806279240076607646) (lf 9076870068535266164902)) (node (node (lf 47832446984199) (lf 3260777) (lf 47832446984199) (lf 47832446984199)) (lf 12819243183) (lf 7315529805) (lf 16040960233)) (node (node (lf 121506840682651) (lf 10201137176) (lf 121506840682651) (lf 121506840682651)) (lf 11437260579116744491030) (lf 1108003719927611542) (lf 8523800679))) (node (node (node (lf 4630683653) (lf 70926889394241) (lf 4630683653) (lf 4630683653)) (node (lf 1368227) (lf 125355600674856) (lf 1368227) (lf 1368227)) (lf 106115557073053) (lf 9371950412022486253726)) (node (node (lf 927837190414786694) (lf 3522871) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 128105521225897) (lf 14362001480) (lf 128105521225897) (lf 128105521225897)) (lf 869299194305118368) (lf 136904835916005)) (node (node (lf 118209782210711) (lf 3424633) (lf 118209782210711) (lf 118209782210711)) (lf 11215841098488869093392) (lf 1695823) (lf 958563)) (node (node (lf 52229017165847) (lf 10469531676) (lf 52229017165847) (lf 52229017165847)) (lf 9076653869361651826838) (lf 991305) (lf 2039929))) (node (node (node (lf 4764917767) (lf 3383707) (lf 4764917767) (lf 4764917767)) (node (lf 125905424130181) (lf 12080472116) (lf 125905424130181) (lf 125905424130181)) (lf 35738356211759) (lf 8634112179769926238370)) (node (node (lf 14161191059) (lf 3490121) (lf 14161191059) (lf 14161191059)) (node (lf 1925295) (lf 139652339056726) (lf 1925295) (lf 1925295)) (lf 6778626117) (lf 1958123)) (node (node (lf 6789122479188201341064) (lf 3473791) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12953460881) (lf 53331750395921) (lf 2056439)) (node (node (lf 7010483411371519295630) (lf 105563719991326) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 136901614280873) (lf 16846119067) (lf 8255135803))) (node (node (node (lf 84122371432583) (lf 3440927) (lf 84122371432583) (lf 84122371432583)) (node (lf 56628540203047) (lf 138550679928886) (lf 56628540203047) (lf 56628540203047)) (lf 140200686117047) (lf 1892455)) (node (node (lf 86321931657363) (lf 3211615) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992677) (lf 138553901154406) (lf 12684992677) (lf 12684992677)) (lf 4899528773) (lf 130307497500845)) (node (node (lf 120409073885339) (lf 125353990062096) (lf 120409073885339) (lf 120409073885339)) (lf 11363464594523139899412) (lf 981902380672499858) (lf 8389566565)) (node (node (lf 35736342732825) (lf 12214255651) (lf 35736342732825) (lf 35736342732825)) (lf 12685107355) (lf 123709890863261) (lf 1139548161054703804)))) (node (node (node (node (lf 1204359) (lf 1148555360443547838) (lf 1204359) (lf 1204359)) (node (lf 106113677861009) (lf 16912449571) (lf 106113677861009) (lf 106113677861009)) (lf 68723570810925) (lf 123710025162911)) (node (node (lf 918828892453732493) (lf 3244337) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 10920940892388331929636) (lf 15301640259) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 11806492703664705601584) (lf 57731273498697)) (node (node (lf 118207768879251) (lf 3342701) (lf 118207768879251) (lf 118207768879251)) (lf 12819226767) (lf 7315496973) (lf 16040927409)) (node (node (lf 103914654638229) (lf 126454038577176) (lf 103914654638229) (lf 103914654638229)) (lf 11437512784544503480342) (lf 712777) (lf 7986798647))) (node (node (node (lf 13221568645) (lf 3195139) (lf 13221568645) (lf 13221568645)) (node (lf 29140078370853) (lf 136350717116456) (lf 29140078370853) (lf 29140078370853)) (lf 139100905971885) (lf 123710025212113)) (node (node (lf 6493974569610265067656) (lf 3522875) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8560081976655523119240) (lf 876616) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1597507) (lf 136904835915945)) (node (node (lf 7896026202252887867526) (lf 3187075) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 11879702697) (lf 14027448519) (lf 1007715)) (node (node (lf 88521357615255) (lf 123155772080156) (lf 88521357615255) (lf 88521357615255)) (lf 101717107974297) (lf 6510157849) (lf 136905708437736))) (node (node (node (lf 13355786375) (lf 3211543) (lf 13355786375) (lf 13355786375)) (node (lf 125906229436549) (lf 139650057355316) (lf 125906229436549) (lf 125906229436549)) (lf 69823350956063) (lf 107598678076773038304280612)) (node (node (lf 14161240211) (lf 3293515) (lf 14161240211) (lf 14161240211)) (node (lf 1417261) (lf 15772418144) (lf 1417261) (lf 1417261)) (lf 112163408068740) (lf 68726792429645)) (node (node (lf 828750302635278472) (lf 85771570872336) (lf 828750302635278472) (lf 828750302635278472)) (lf 3959857203) (lf 15101206733) (lf 2056419)) (node (node (lf 8191210140627843072142) (lf 117658348077086) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 136902151184537) (lf 8389369947) (lf 17114816731))) (node (node (node (lf 92919001325701) (lf 3260709) (lf 92919001325701) (lf 92919001325701)) (node (lf 96218610196615) (lf 12885491776) (lf 96218610196615) (lf 96218610196615)) (lf 105015911309471) (lf 108203214782563847118798918)) (node (node (lf 99516339658901) (lf 3375461) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906349229) (lf 16912449643) (lf 15906349229) (lf 15906349229)) (lf 12175328519692063703106) (lf 69826438291503)) (node (node (lf 981871590655615122) (lf 138548129792016) (lf 981871590655615122) (lf 981871590655615122)) (lf 93091568025196665124454420) (lf 761877) (lf 7852564533)) (node (node (lf 53330676293657) (lf 1335363) (lf 53330676293657) (lf 53330676293657)) (lf 12550824091) (lf 1008927827197264028) (lf 1139544861982818492)))) (node (node (node (node (lf 1597587) (lf 70927023841401) (lf 1597587) (lf 1597587)) (node (lf 7084274890716363292816) (lf 98967321215016) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557187741) (lf 140202699612375)) (node (node (lf 43432789811215) (lf 3473717) (lf 43432789811215) (lf 43432789811215)) (node (lf 101716705222823) (lf 1925187) (lf 101716705222823) (lf 101716705222823)) (lf 106115691421873) (lf 57731273269289)) (node (node (lf 100615582834823) (lf 3482023) (lf 100615582834823) (lf 100615582834823)) (lf 1450033) (lf 14027432077) (lf 130857723298000)) (node (node (lf 6936696433977169445004) (lf 138548666662936) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 101717107859607) (lf 8120967255) (lf 16712130775))) (node (node (node (lf 13221666949) (lf 3293443) (lf 13221666949) (lf 13221666949)) (node (lf 55528088969221) (lf 105565196386356) (lf 55528088969221) (lf 55528088969221)) (lf 9298023808194401697964) (lf 123709958095056)) (node (node (lf 7674638256168252850312) (lf 3440961) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 385069) (lf 17046683720) (lf 385069) (lf 385069)) (lf 811075) (lf 16712016041)) (node (node (lf 10330320810210796666888) (lf 3416479) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106114751766697) (lf 14966972615) (lf 811059)) (node (node (lf 122606352326807) (lf 136349911810076) (lf 122606352326807) (lf 122606352326807)) (lf 136902151184567) (lf 6376087579) (lf 136905708339384))) (node (node (node (lf 11208417415) (lf 3490073) (lf 11208417415) (lf 11208417415)) (node (lf 8412526037914533249156) (lf 12214403126) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 34638307647519) (lf 130307766132963)) (node (node (lf 3556941843) (lf 3424597) (lf 3556941843) (lf 3556941843)) (node (lf 7315267629) (lf 126459138850916) (lf 7315267629) (lf 7315267629)) (lf 56630687948871) (lf 16980484325)) (node (node (lf 32437673631771) (lf 98965710602256) (lf 32437673631771) (lf 32437673631771)) (lf 12282405043) (lf 1728595) (lf 1859763)) (node (node (lf 18144022470673) (lf 15771877406) (lf 18144022470673) (lf 18144022470673)) (lf 9150418326558640242840) (lf 6510321693) (lf 2072701))) (node (node (node (lf 756688309946753158) (lf 3375401) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 100617059360903) (lf 126456722931776) (lf 100617059360903) (lf 100617059360903)) (lf 140200551833775) (lf 131407277777095)) (node (node (lf 810733704834072708) (lf 3506533) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3288719399) (lf 138555109113976) (lf 3288719399) (lf 3288719399)) (lf 1925325) (lf 16040911023)) (node (node (lf 1286173) (lf 10200834072) (lf 1286173) (lf 1286173)) (lf 103915996881045) (lf 1761367) (lf 16712114357)) (node (node (lf 106113677910173) (lf 14362001443) (lf 106113677910173) (lf 106113677910173)) (lf 35738222026805) (lf 69825498701911) (lf 115457138711704186634747998))))) (node (node (node (node (node (lf 155653) (lf 115457101795695841518534718) (lf 155653) (lf 155653)) (node (lf 123705863954577) (lf 15302156388) (lf 123705863954577) (lf 123705863954577)) (lf 35738221977645) (lf 69825364353055)) (node (node (lf 95117487743109) (lf 3162411) (lf 95117487743109) (lf 95117487743109)) (node (lf 8486285992611741450374) (lf 139650862661696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9371810785588751548574) (lf 9076870068535266394278)) (node (node (lf 47832446984211) (lf 3457383) (lf 47832446984211) (lf 47832446984211)) (lf 7449600047) (lf 1925339) (lf 140203773452463)) (node (node (lf 88521223397525) (lf 105563317338136) (lf 88521223397525) (lf 88521223397525)) (lf 9002857884217955877012) (lf 1108007568553951430) (lf 8523817079))) (node (node (node (lf 4630585349) (lf 70927023611969) (lf 4630585349) (lf 4630585349)) (node (lf 417827) (lf 11274879016) (lf 417827) (lf 417827)) (lf 106115557138605) (lf 140202699579551)) (node (node (lf 113811198713999) (lf 3424567) (lf 113811198713999) (lf 113811198713999)) (node (lf 101716705222821) (lf 16913031292) (lf 101716705222821) (lf 101716705222821)) (lf 106115557171377) (lf 13282196222757368004680)) (node (node (lf 118209782145171) (lf 3252619) (lf 118209782145171) (lf 118209782145171)) (lf 26941055115281) (lf 14832738445) (lf 129757943038128)) (node (node (lf 8117414157133615890572) (lf 98966515908636) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9076653869361651925158) (lf 794697) (lf 16577781975))) (node (node (node (lf 4764803079) (lf 3449251) (lf 4764803079) (lf 4764803079)) (node (lf 125905692598437) (lf 123157382692916) (lf 125905692598437) (lf 125905692598437)) (lf 1564735) (lf 123709823778976)) (node (node (lf 82814444134824463330082835) (lf 3211591) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1925293) (lf 15772336214) (lf 1925293) (lf 1925293)) (lf 1613893) (lf 876643)) (node (node (lf 101715631349909) (lf 3383707) (lf 101715631349909) (lf 101715631349909)) (lf 11879686289) (lf 16040714383) (lf 2007267)) (node (node (lf 122606218076303) (lf 92369580261406) (lf 122606218076303) (lf 122606218076303)) (lf 106115288703129) (lf 14967070931) (lf 8389615675))) (node (node (node (lf 40134926016521) (lf 3490077) (lf 40134926016521) (lf 40134926016521)) (node (lf 30239321546759) (lf 12214689846) (lf 30239321546759) (lf 30239321546759)) (lf 140200686117051) (lf 9003056068993060733092)) (node (node (lf 29139004465157) (lf 3473751) (lf 29139004465157) (lf 29139004465157)) (node (lf 12685025453) (lf 139653278580836) (lf 12685025453) (lf 12685025453)) (lf 127008023044231) (lf 15906480301)) (node (node (lf 120407194837147) (lf 9664266256) (lf 120407194837147) (lf 120407194837147)) (lf 12550824083) (lf 14698602707) (lf 8121131109)) (node (node (lf 53328528793617) (lf 11275624488) (lf 53328528793617) (lf 53328528793617)) (lf 4094124083) (lf 123709890977949) (lf 114852565098911132447113276)))) (node (node (node (node (lf 1204357) (lf 140203773386943) (lf 1204357) (lf 1204357)) (node (lf 123705863938201) (lf 1925283) (lf 123705863938201) (lf 123705863938201)) (lf 68723839311917) (lf 123710025195679)) (node (node (lf 112710479093893) (lf 3309867) (lf 112710479093893) (lf 112710479093893)) (node (lf 26940786663461) (lf 14362894422) (lf 26940786663461) (lf 26940786663461)) (lf 1581121) (lf 9076870067985174806694)) (node (node (lf 84023517438318590189256710) (lf 3309929) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12819226791) (lf 6241755205) (lf 16040960209)) (node (node (lf 121506572230805) (lf 117657945423896) (lf 121506572230805) (lf 121506572230805)) (lf 11437512784544503578662) (lf 1108007568553853078) (lf 8523800663))) (node (node (node (lf 9463472261) (lf 14167680482238421467232) (lf 9463472261) (lf 9463472261)) (node (lf 1466531) (lf 126455112319016) (lf 1466531) (lf 1466531)) (lf 139101174472877) (lf 1843297)) (node (node (lf 927837191354310790) (lf 3359035) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 128104984289417) (lf 15033172040) (lf 128104984289417) (lf 128104984289417)) (lf 869299194305052832) (lf 128108608659625)) (node (node (lf 118209782145159) (lf 3449251) (lf 118209782145159) (lf 118209782145159)) (lf 11215908654132681342992) (lf 7449747535) (lf 958515)) (node (node (lf 86441664369572614550798358) (lf 13087506460) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 9076653868811560468630) (lf 598041) (lf 13872528070710259515496))) (node (node (node (lf 9597689991) (lf 3178761) (lf 9597689991) (lf 9597689991)) (node (lf 99517413499013) (lf 15772057652) (lf 99517413499013) (lf 99517413499013)) (lf 35738356211743) (lf 1876069)) (node (node (lf 10403111059) (lf 3162443) (lf 10403111059) (lf 10403111059)) (node (lf 1532067) (lf 125359358771296) (lf 1532067) (lf 1532067)) (lf 6778560517) (lf 1925347)) (node (node (lf 720660063086346376) (lf 3539327) (lf 720660063086346376) (lf 720660063086346376)) (lf 7084346957107568115856) (lf 15101206735) (lf 2023651)) (node (node (lf 8191075032088930599054) (lf 10603749406) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 136901614280857) (lf 9224371956933029675162) (lf 17114833147))) (node (node (node (lf 92918464454791) (lf 3490079) (lf 92918464454791) (lf 92918464454791)) (node (lf 56628540137479) (lf 139650191573046) (lf 56628540137479) (lf 56628540137479)) (lf 106115691307167) (lf 61029942616103)) (node (node (lf 99516071190675) (lf 3318163) (lf 99516071190675) (lf 99516071190675)) (node (lf 11611185293) (lf 139653412798566) (lf 11611185293) (lf 11611185293)) (lf 4899528713) (lf 9298226494919463764140)) (node (node (lf 120407194820755) (lf 126453501706256) (lf 120407194820755) (lf 120407194820755)) (lf 11363716799950764785700) (lf 679957) (lf 1024117)) (node (node (lf 35736342732817) (lf 12215148598) (lf 35736342732817) (lf 35736342732817)) (lf 16845873339) (lf 139103322218653) (lf 1139548161054572732)))) (node (node (node (node (lf 1335431) (lf 1148555359906676926) (lf 1335431) (lf 1335431)) (node (lf 123705863905425) (lf 16912769148) (lf 123705863905425) (lf 123705863905425)) (lf 68723570810909) (lf 140202833862863)) (node (node (lf 918828892453707908) (lf 3375413) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 10920940888539839889416) (lf 15302418532) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 11806492703664705601568) (lf 57731273498665)) (node (node (lf 87421443301511) (lf 3211631) (lf 87421443301511) (lf 87421443301511)) (lf 16040583343) (lf 14027432133) (lf 15906709713)) (node (node (lf 103914654638221) (lf 10201423896) (lf 103914654638221) (lf 103914654638221)) (lf 93696104730988573316399126) (lf 991319) (lf 7986667575))) (node (node (node (lf 10000375941) (lf 3227907) (lf 10000375941) (lf 10000375941)) (node (lf 55528357437477) (lf 138549740404776) (lf 55528357437477) (lf 55528357437477)) (lf 139100905971869) (lf 123710025212065)) (node (node (lf 7674566190327676371080) (lf 3350935) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8560118005452542083208) (lf 1925192) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 565315) (lf 16712016101)) (node (node (lf 7896026205551422750854) (lf 3219847) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106114751783057) (lf 14966989007) (lf 1007699)) (node (node (lf 88521357615247) (lf 125354795368476) (lf 88521357615247) (lf 88521357615247)) (lf 136901614297269) (lf 8120967193) (lf 1121531563521933496))) (node (node (node (lf 10134610055) (lf 3227927) (lf 10134610055) (lf 10134610055)) (node (lf 6641602578041397330052) (lf 105565330604086) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 34638576148511) (lf 107598382910851810972958756)) (node (node (lf 7748434236364146507923) (lf 3342667) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288703013) (lf 136354475212896) (lf 3288703013) (lf 3288703013)) (lf 125357547602052) (lf 68726792429613)) (node (node (lf 828750302635262088) (lf 86871082516496) (lf 828750302635262088) (lf 828750302635262088)) (lf 3557187603) (lf 123709085556881) (lf 2056403)) (node (node (lf 8191210140077751713934) (lf 123155906297886) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 136901614182553) (lf 68725718605853) (lf 17114816699))) (node (node (node (lf 92919001391241) (lf 3309861) (lf 92919001391241) (lf 92919001391241)) (node (lf 127005338443943) (lf 117660629778496) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866551) (lf 108203214782563847118798886)) (node (node (lf 99516071190661) (lf 3391845) (lf 99516071190661) (lf 99516071190661)) (node (lf 15906218125) (lf 16913358972) (lf 15906218125) (lf 15906218125)) (lf 1695949) (lf 13503516619794991923246)) (node (node (lf 981886983952629915) (lf 139647641436176) (lf 981886983952629915) (lf 981886983952629915)) (lf 11363716799950764670996) (lf 565269) (lf 958517)) (node (node (lf 53330676293649) (lf 1597603) (lf 53330676293649) (lf 53330676293649)) (lf 16845856923) (lf 1135028616763637916) (lf 2089087)))) (node (node (node (node (lf 873787397950718084) (lf 70927023841377) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8265006124671624773776) (lf 100066832859176) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139101174472891) (lf 122610245099679)) (node (node (lf 87420906365063) (lf 3506485) (lf 87420906365063) (lf 87420906365063)) (node (lf 128104984289447) (lf 1925315) (lf 128104984289447) (lf 128104984289447)) (lf 106115691421857) (lf 66527500738633)) (node (node (lf 118207768879239) (lf 3359091) (lf 118207768879239) (lf 118207768879239)) (lf 35737416622121) (lf 14832738501) (lf 130857723297968)) (node (node (lf 8117288054694580748428) (lf 139648178307096) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 105015642841255) (lf 6510272537) (lf 16712130743))) (node (node (node (lf 13221798021) (lf 3318163) (lf 13221798021) (lf 13221798021)) (node (lf 55528894341157) (lf 12080144436) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808194401697948) (lf 1013431976714698912)) (node (node (lf 7674638256168252833928) (lf 3473729) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 10994736881380318609442) (lf 123159664394326) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 1614019) (lf 1117020816129425576)) (node (node (lf 88520954929301) (lf 3441021) (lf 88520954929301) (lf 88520954929301)) (lf 97318390276241) (lf 16040714439) (lf 679987)) (node (node (lf 87421577519247) (lf 138548935098396) (lf 87421577519247) (lf 87421577519247)) (lf 101717107875993) (lf 14967087323) (lf 136905574121656))) (node (node (node (lf 13355901063) (lf 3522841) (lf 13355901063) (lf 13355901063)) (node (lf 8412526040113556504708) (lf 117659958689846) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823216672815) (lf 130307766132901)) (node (node (lf 29139004497941) (lf 3473749) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315234853) (lf 15301697636) (lf 7315234853) (lf 7315234853)) (lf 56630687883271) (lf 15906676941)) (node (node (lf 50029859676187) (lf 100065222246416) (lf 50029859676187) (lf 50029859676187)) (lf 12550840499) (lf 712787) (lf 1728691)) (node (node (lf 35736342749213) (lf 136350046027806) (lf 35736342749213) (lf 35736342749213)) (lf 9150449853405433495704) (lf 68725987057693) (lf 70926889492541))) (node (node (node (lf 756688309946753156) (lf 3408169) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 127005875364007) (lf 12885778496) (lf 127005875364007) (lf 127005875364007)) (lf 140200551833759) (lf 131407277777063)) (node (node (lf 1237015) (lf 3539301) (lf 1237015) (lf 1237015)) (node (lf 4228259887) (lf 139654620758136) (lf 4228259887) (lf 4228259887)) (lf 1695939) (lf 17114718415)) (node (node (lf 51129505521685) (lf 10939990040) (lf 51129505521685) (lf 51129505521685)) (lf 6936804533563976614036) (lf 6376054807) (lf 16980549861)) (node (node (lf 123705863954589) (lf 14362632278) (lf 123705863954589) (lf 123705863954589)) (lf 35738222026781) (lf 53332690001951) (lf 115457138711704186634747966))))) (node (node (node (node (node (lf 155655) (lf 140204578824415) (lf 155655) (lf 155655)) (node (lf 123708011454623) (lf 15435874339) (lf 123708011454623) (lf 123708011454623)) (lf 35738221977629) (lf 105784551419033653416149022)) (node (node (lf 95118293082253) (lf 3195179) (lf 95118293082253) (lf 95118293082253)) (node (lf 8486322021408760414342) (lf 589891) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9371810785588751483038) (lf 8781695141208057757862)) (node (node (lf 30238650327047) (lf 3506535) (lf 30238650327047) (lf 30238650327047)) (lf 7449468943) (lf 1053962173398220994) (lf 131407143362735)) (node (node (lf 88521223397517) (lf 10201096216) (lf 88521223397517) (lf 88521223397517)) (lf 9002857885867424645268) (lf 999917328870719638) (lf 8121147495))) (node (node (node (lf 4630618117) (lf 70926889590881) (lf 4630618117) (lf 4630618117)) (node (lf 811043) (lf 117659019165736) (lf 811043) (lf 811043)) (lf 106115557138589) (lf 8265145767599913156766)) (node (node (lf 113810124955783) (lf 3473719) (lf 113810124955783) (lf 113810124955783)) (node (lf 128104984289445) (lf 17046683715) (lf 128104984289445) (lf 128104984289445)) (lf 106115557171361) (lf 13282196222757367775272)) (node (node (lf 100615985488007) (lf 3375481) (lf 100615985488007) (lf 100615985488007)) (lf 35737416605713) (lf 15906480269) (lf 974965)) (node (node (lf 1302559) (lf 100066027552796) (lf 1302559) (lf 1302559)) (lf 9076653869361651925142) (lf 991329) (lf 16577781943))) (node (node (node (lf 1543626759) (lf 3514795) (lf 1543626759) (lf 1543626759)) (node (lf 99517145063557) (lf 125356405981236) (lf 99517145063557) (lf 99517145063557)) (lf 35738356244535) (lf 6913040483)) (node (node (lf 10134659219) (lf 3424585) (lf 10134659219) (lf 10134659219)) (node (lf 1433763) (lf 136353804124246) (lf 1433763) (lf 1433763)) (lf 6778593349) (lf 1007723)) (node (node (lf 101715094446217) (lf 3408255) (lf 101715094446217) (lf 101715094446217)) (lf 12953460905) (lf 8781650092566125265038) (lf 2007251)) (node (node (lf 105014031999119) (lf 98966650126366) (lf 105014031999119) (lf 105014031999119)) (lf 136902151184565) (lf 14967070875) (lf 8523833435))) (node (node (node (lf 40134926082057) (lf 3522845) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628540153895) (lf 15772074038) (lf 56628540153895) (lf 56628540153895)) (lf 106115691372719) (lf 9003074083391570215076)) (node (node (lf 3557007381) (lf 3490135) (lf 3557007381) (lf 3557007381)) (node (lf 11879686285) (lf 15772467302) (lf 11879686285) (lf 11879686285)) (lf 963883583311200390) (lf 139104127590605)) (node (node (lf 102814874558611) (lf 117657408552976) (lf 102814874558611) (lf 102814874558611)) (lf 6863008549520194945170) (lf 14430134419) (lf 991349)) (node (node (lf 53330676293663) (lf 12080021539) (lf 53330676293663) (lf 53330676293663)) (lf 94905178124558541550665754) (lf 139103053766813) (lf 139104127525053)))) (node (node (node (node (lf 1335429) (lf 1148555360443678942) (lf 1335429) (lf 1335429)) (node (lf 123705863938193) (lf 16643981347) (lf 123705863938193) (lf 123705863938193)) (lf 68723839311901) (lf 123710025162959)) (node (node (lf 112711552966797) (lf 3326251) (lf 112711552966797) (lf 112711552966797)) (node (lf 26940786663433) (lf 15033172035) (lf 26940786663433) (lf 26940786663433)) (lf 35738356260913) (lf 1908841)) (node (node (lf 87421443301523) (lf 3178861) (lf 87421443301523) (lf 87421443301523)) (lf 11745419407) (lf 7315497029) (lf 16040960177)) (node (node (lf 103914386186381) (lf 123155503644696) (lf 103914386186381) (lf 103914386186381)) (lf 11437512784544503578646) (lf 9076798001593970114710) (lf 8523800631))) (node (node (node (lf 10000343173) (lf 3162371) (lf 10000343173) (lf 10000343173)) (node (lf 1859747) (lf 11275165736) (lf 1859747) (lf 1859747)) (lf 139101174472861) (lf 6510321697)) (node (node (lf 1187857) (lf 3391803) (lf 1187857) (lf 1187857)) (node (lf 6789194545579406164104) (lf 15301640264) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 869299194036617376) (lf 16712016103)) (node (node (lf 6715326495144419672198) (lf 3473785) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106114751783081) (lf 7449731143) (lf 1007735)) (node (node (lf 86441664369572614550798350) (lf 10469572636) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 106115288719541) (lf 991257) (lf 136905775456441))) (node (node (node (lf 10134560903) (lf 3211529) (lf 10134560903) (lf 10134560903)) (node (lf 125906229502117) (lf 136351522422836) (lf 125906229502117) (lf 125906229502117)) (lf 69823350956087) (lf 57731139264549)) (node (node (lf 14161207443) (lf 3195211) (lf 14161207443) (lf 14161207443)) (node (lf 1925307) (lf 126458870415456) (lf 1925307) (lf 1925307)) (lf 125907840311429) (lf 2056427)) (node (node (lf 828750302635278484) (lf 3178881) (lf 828750302635278484) (lf 828750302635278484)) (lf 1466419) (lf 123709085573265) (lf 2023635)) (node (node (lf 8191210140627843104918) (lf 13087522846) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288604825) (lf 1810525) (lf 16980599003))) (node (node (node (lf 92919001325703) (lf 3522847) (lf 92919001325703) (lf 92919001325703)) (node (lf 88859811084653856798556166) (lf 12885450816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200686117039) (lf 61029808365639)) (node (node (lf 99516339626131) (lf 3490145) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906218149) (lf 16643981419) (lf 15906218149) (lf 15906218149)) (lf 4899512329) (lf 1957999)) (node (node (lf 120409073901723) (lf 15771762704) (lf 120409073901723) (lf 120409073901723)) (lf 11363716799950764785684) (lf 6241804309) (lf 8389566517)) (node (node (lf 53330676293661) (lf 12885426211) (lf 53330676293661) (lf 53330676293661)) (lf 12819325083) (lf 139103053652125) (lf 1139548160517701820)))) (node (node (node (node (lf 1597575) (lf 1148553160883421374) (lf 1597575) (lf 1597575)) (node (lf 123708011454617) (lf 17046683683) (lf 123708011454617) (lf 123708011454617)) (lf 68723570745373) (lf 123710025097375)) (node (node (lf 17043571204103) (lf 3391797) (lf 17043571204103) (lf 17043571204103)) (node (lf 10920940892388331929608) (lf 15435874371) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 11806492703664705503264) (lf 66527500755017)) (node (node (lf 100615985504407) (lf 3285391) (lf 100615985504407) (lf 100615985504407)) (lf 16040452239) (lf 14832771277) (lf 15906513073)) (node (node (lf 103914386137229) (lf 15771828248) (lf 103914386137229) (lf 103914386137229)) (lf 105015777091751) (lf 712729) (lf 17114800375))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (node (lf 29139809902597) (lf 139649252048936) (lf 29139809902597) (lf 29139809902597)) (lf 139100905906333) (lf 123710025113761)) (node (node (lf 7674638247921714299016) (lf 3375425) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 8560118009301034123400) (lf 16643981384) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 581699) (lf 15638241449)) (node (node (lf 1253401) (lf 3375485) (lf 1253401) (lf 1253401)) (lf 12953460911) (lf 16040730831) (lf 1007667)) (node (node (lf 105014166282395) (lf 126454307012636) (lf 105014166282395) (lf 105014166282395)) (lf 106115288719529) (lf 1794139) (lf 136905708437688))) (node (node (node (lf 11208351879) (lf 3277079) (lf 11208351879) (lf 11208351879)) (node (lf 8412526040113757855906) (lf 12214362166) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 69823216705591) (lf 107598678058756990325784612)) (node (node (lf 1220629) (lf 3375445) (lf 1220629) (lf 1220629)) (node (lf 4094042157) (lf 138553498501216) (lf 4094042157) (lf 4094042157)) (lf 1630279) (lf 13429720636300764741676)) (node (node (lf 1269787) (lf 10939924496) (lf 1269787) (lf 1269787)) (lf 3959873587) (lf 14027432081) (lf 2056371)) (node (node (lf 1318945) (lf 125354929586206) (lf 1318945) (lf 1318945)) (lf 7084382990303170461848) (lf 6510321741) (lf 16846119099))) (node (node (node (lf 756683911430455428) (lf 3211559) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 100616656707719) (lf 123158187999296) (lf 100616656707719) (lf 100616656707719)) (lf 140200551866527) (lf 108203214755541699262988326)) (node (node (lf 99516339626117) (lf 3424613) (lf 99516339626117) (lf 99516339626117)) (node (lf 8707709976289488437388) (lf 17046683755) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1679555) (lf 17114718439)) (node (node (lf 981886983818403986) (lf 85772107743256) (lf 981886983818403986) (lf 981886983818403986)) (lf 103916265447589) (lf 958485) (lf 16980582645)) (node (node (lf 88521357631641) (lf 589859) (lf 88521357631641) (lf 88521357631641)) (lf 9224227824150620029082) (lf 1826911) (lf 70927023825007)))) (node (node (node (node (lf 1089541) (lf 70927023841345) (lf 1089541) (lf 1089541)) (node (lf 1335331) (lf 105564391079976) (lf 1335331) (lf 1335331)) (lf 103916399665309) (lf 140202699612319)) (node (node (lf 113809185431687) (lf 3522869) (lf 113809185431687) (lf 113809185431687)) (node (lf 101716168335497) (lf 16643981379) (lf 101716168335497) (lf 101716168335497)) (lf 106115691389105) (lf 66527500738601)) (node (node (lf 118209782161559) (lf 3391859) (lf 118209782161559) (lf 118209782161559)) (lf 26941189333009) (lf 15906480325) (lf 1071986469257216176)) (node (node (lf 8117414157133615939732) (lf 86871887822876) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 100617327796375) (lf 8120885321) (lf 17114783975))) (node (node (node (lf 7231862348606289805445) (lf 3326211) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 55528894275589) (lf 13087703092) (lf 55528894275589) (lf 55528894275589)) (lf 9298023808194401632412) (lf 123709958095008)) (node (node (lf 1204243) (lf 3506497) (lf 1204243) (lf 1204243)) (node (lf 1433773) (lf 125358687682646) (lf 1433773) (lf 1433773)) (lf 1630403) (lf 1925227)) (node (node (lf 84122774184073) (lf 3506557) (lf 84122774184073) (lf 84122774184073)) (lf 11879686313) (lf 13893165199) (lf 111830139851395718072385586)) (node (node (lf 105014032031895) (lf 139648446742556) (lf 105014032031895) (lf 105014032031895)) (lf 136901614297257) (lf 14832853203) (lf 2056315))) (node (node (node (lf 13356032135) (lf 3277083) (lf 13356032135) (lf 13356032135)) (node (lf 1368103) (lf 123157516910646) (lf 1368103) (lf 1368103)) (lf 69823216672799) (lf 9003074085041039229124)) (node (node (lf 1946361877) (lf 3490133) (lf 1946361877) (lf 1946361877)) (node (lf 7315365933) (lf 15772450916) (lf 7315365933) (lf 7315365933)) (lf 98530627489893313900199942) (lf 15906676909)) (node (node (lf 10404369013426366930962) (lf 105562780467216) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12148170899) (lf 745555) (lf 9224480056518695862450)) (node (node (lf 18144022437905) (lf 138549069316126) (lf 18144022437905) (lf 18144022437905)) (lf 9150449853405299277976) (lf 8389369933) (lf 114852675792889672658419804))) (node (node (node (lf 24740957921293) (lf 3424553) (lf 24740957921293) (lf 24740957921293)) (node (lf 127005875298439) (lf 15772155968) (lf 127005875298439) (lf 127005875298439)) (lf 140200551768223) (lf 128108608413863)) (node (node (lf 30238650343447) (lf 3359079) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449485359) (lf 139654889193596) (lf 7449485359) (lf 7449485359)) (lf 1794255) (lf 17114718383)) (node (node (lf 85837127663781805736280084) (lf 92369177608216) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9002857885867424759972) (lf 5839052823) (lf 16980549813)) (node (node (lf 88521357598865) (lf 15033172003) (lf 88521357598865) (lf 88521357598865)) (lf 68723839311931) (lf 69825498701855) (lf 115457138711704186634616894))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 140204578824383) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88521223381137) (lf 15436374118) (lf 88521223381137) (lf 88521223381137)) (lf 68723839311925) (lf 123710025195735)) (node (node (lf 112710479126669) (lf 3244331) (lf 112710479126669) (lf 112710479126669)) (node (lf 8486322024707295297670) (lf 1597512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9371810785588483047582) (lf 9076843046387410583718)) (node (node (lf 47832447049751) (lf 3539303) (lf 47832447049751) (lf 47832447049751)) (lf 11879702695) (lf 1679437) (lf 9372022478413690945710)) (node (node (lf 103914654638235) (lf 13087473688) (lf 103914654638235) (lf 103914654638235)) (lf 1499191) (lf 1108007568553951382) (lf 8121147447))) (node (node (node (lf 2483200005) (lf 70926889590849) (lf 2483200005) (lf 2483200005)) (node (lf 1351843) (lf 123156577386536) (lf 1351843) (lf 1351843)) (lf 139101174472885) (lf 9371954918371161129118)) (node (node (lf 783713206245908614) (lf 3506487) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 128104447385737) (lf 17047249022) (lf 128104447385737) (lf 128104447385737)) (lf 869299194305118384) (lf 15638257893)) (node (node (lf 118208171532423) (lf 3408249) (lf 118208171532423) (lf 118208171532423)) (lf 35737416572945) (lf 8707854109071898083468) (lf 1007733)) (node (node (lf 52229017165851) (lf 105563585773596) (lf 52229017165851) (lf 52229017165851)) (lf 9076626847213796245654) (lf 794649) (lf 16577650871))) (node (node (node (lf 2617434119) (lf 3547567) (lf 2617434119) (lf 2617434119)) (node (lf 125906229469349) (lf 126455917625396) (lf 125906229469349) (lf 125906229469349)) (lf 69823350956091) (lf 15504023779)) (node (node (lf 10403094675) (lf 3457353) (lf 10403094675) (lf 10403094675)) (node (lf 1532079) (lf 138552827412566) (lf 1532079) (lf 1532079)) (lf 4899512325) (lf 1941739)) (node (node (lf 101715631349897) (lf 3441023) (lf 101715631349897) (lf 101715631349897)) (lf 11879653521) (lf 1712209) (lf 2007219)) (node (node (lf 122608365592727) (lf 100066161770526) (lf 122608365592727) (lf 122608365592727)) (lf 101716973658265) (lf 14698569883) (lf 8523833403))) (node (node (node (lf 79791760533807327459983364) (lf 3359007) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56627600613383) (lf 136351656640566) (lf 56627600613383) (lf 56627600613383)) (lf 106115691372703) (lf 9003074085041038983332)) (node (node (lf 3556941829) (lf 3539287) (lf 3556941829) (lf 3556941829)) (node (lf 15906250925) (lf 136354877866086) (lf 15906250925) (lf 15906250925)) (lf 1035941177349128326) (lf 139104127590573)) (node (node (lf 120407060603027) (lf 123154966773776) (lf 120407060603027) (lf 120407060603027)) (lf 1482805) (lf 14698569875) (lf 8121131061)) (node (node (lf 18143888220177) (lf 12080930868) (lf 18143888220177) (lf 18143888220177)) (lf 12819341499) (lf 139103322218701) (lf 1139548161054703836)))) (node (node (node (node (lf 1597573) (lf 1148555360443678910) (lf 1597573) (lf 1597573)) (node (lf 123708011454621) (lf 16644333688) (lf 123708011454621) (lf 123708011454621)) (lf 33538661785629) (lf 140202833862871)) (node (node (lf 774704907479523460) (lf 3178801) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 57727649128487) (lf 15033983072) (lf 57727649128487) (lf 57727649128487)) (lf 11806208975238779502624) (lf 66527500755045)) (node (node (lf 100615582834835) (lf 3309933) (lf 100615582834835) (lf 100615582834835)) (lf 16040452263) (lf 7315628109) (lf 16040927441)) (node (node (lf 121508719730843) (lf 125354526933016) (lf 121508719730843) (lf 121508719730843)) (lf 11437512780695877238806) (lf 794711) (lf 7986798679))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 15771959336) (lf 1351717) (lf 1351717)) (lf 103915996946589) (lf 106390194929471084095471648)) (node (node (lf 79724190736521) (lf 3506491) (lf 79724190736521) (lf 79724190736521)) (node (lf 8560118009301034123428) (lf 15435874376) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 869298094524989600) (lf 15638257833)) (node (node (lf 7895918115861830975622) (lf 3539321) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 97318524493969) (lf 7449862223) (lf 974899)) (node (node (lf 86441664369572614550765582) (lf 117658213859356) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 101717107974313) (lf 8120967241) (lf 136905641238713))) (node (node (node (lf 11208302727) (lf 3490067) (lf 11208302727) (lf 11208302727)) (node (lf 125905692565637) (lf 138550545711156) (lf 125905692565637) (lf 125905692565637)) (lf 69823350956079) (lf 107598678076773038304280644)) (node (node (lf 12013756563) (lf 3244363) (lf 12013756563) (lf 12013756563)) (node (lf 1053944579064430754) (lf 15033262176) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 125358017388738) (lf 1941613)) (node (node (lf 828746454143238280) (lf 83572547584016) (lf 828746454143238280) (lf 828746454143238280)) (lf 3691421747) (lf 14027448465) (lf 2023603)) (node (node (lf 8191210140627843104910) (lf 10603790366) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 136902151184553) (lf 6510321755) (lf 16980598971))) (node (node (node (lf 84122371432581) (lf 3178789) (lf 84122371432581) (lf 84122371432581)) (node (lf 100617059377319) (lf 13087801408) (lf 100617059377319) (lf 100617059377319)) (lf 140200686117023) (lf 61029808136231)) (node (node (lf 86321931657349) (lf 3514795) (lf 86321931657349) (lf 86321931657349)) (node (lf 12684992653) (lf 16644923512) (lf 12684992653) (lf 12684992653)) (lf 99135754491495030974873608) (lf 69826438291535)) (node (node (lf 837756402579759250) (lf 136349106503696) (lf 837756402579759250) (lf 837756402579759250)) (lf 11363716796102272647188) (lf 761925) (lf 958565)) (node (node (lf 35736342700049) (lf 12886237248) (lf 35736342700049) (lf 35736342700049)) (lf 16845889723) (lf 1135030266232520908) (lf 9335178535360133824700)))) (node (node (node (node (lf 1335443) (lf 9408965512754617893054) (lf 1335443) (lf 1335443)) (node (lf 123708011454609) (lf 17046986878) (lf 123708011454609) (lf 123708011454609)) (lf 106115557187765) (lf 140202833862815)) (node (node (lf 25840603766799) (lf 3424565) (lf 25840603766799) (lf 25840603766799)) (node (lf 10920940892388331913224) (lf 15436636262) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 11806492703664571285536) (lf 66527500754985)) (node (node (lf 118208171548823) (lf 3342703) (lf 118208171548823) (lf 118208171548823)) (lf 8781505959783715618958) (lf 15906513101) (lf 15638077617)) (node (node (lf 121506572181645) (lf 136349643374616) (lf 121506572181645) (lf 121506572181645)) (lf 105015777091735) (lf 6510272585) (lf 16712130791))) (node (node (node (lf 11074183301) (lf 3260675) (lf 11074183301) (lf 11074183301)) (node (lf 55528894308389) (lf 100067638165556) (lf 55528894308389) (lf 55528894308389)) (lf 7084401006900703232156) (lf 123709890896033)) (node (node (lf 7674638256168252850316) (lf 3408193) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8560118009301034107016) (lf 16912449608) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 680003) (lf 136904835899561)) (node (node (lf 1677910037) (lf 3391869) (lf 1677910037) (lf 1677910037)) (lf 11879702673) (lf 14027448463) (lf 811091)) (node (node (lf 105014166282391) (lf 15771861020) (lf 105014166282391) (lf 105014166282391)) (lf 106115288719513) (lf 6376104027) (lf 1121531563521933496))) (node (node (node (lf 13355835527) (lf 3293463) (lf 13355835527) (lf 13355835527)) (node (lf 8412490009117514285188) (lf 13087719478) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216705567) (lf 107598678076773038304034852)) (node (node (lf 29139004465171) (lf 3391829) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288702989) (lf 139653010145376) (lf 3288702989) (lf 3288702989)) (lf 56630687899719) (lf 13429788191944845393964)) (node (node (lf 17044376608787) (lf 92368640737296) (lf 17044376608787) (lf 17044376608787)) (lf 3691405331) (lf 15101206673) (lf 1859795)) (node (node (lf 18144022470681) (lf 126454441230366) (lf 18144022470681) (lf 18144022470681)) (lf 9150449853405433594024) (lf 8389402717) (lf 9372081034554964132026))) (node (node (node (lf 756688309476966532) (lf 3309863) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 127005875314855) (lf 125357211287616) (lf 127005875314855) (lf 127005875314855)) (lf 105015642808479) (lf 108203214782563847118569510)) (node (node (lf 702645114753925252) (lf 3457381) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1433647) (lf 17047576702) (lf 1433647) (lf 1433647)) (lf 1794253) (lf 16040911055)) (node (node (lf 981886983952621714) (lf 86871619387416) (lf 981886983952621714) (lf 981886983952621714)) (lf 101716973625493) (lf 12544308438262308438036) (lf 16712114405)) (node (node (lf 88521357631633) (lf 1335368) (lf 88521357631633) (lf 88521357631633)) (lf 1548349) (lf 69825498701915) (lf 70927023726655)))) (node (node (node (node (lf 1409359877) (lf 70927023808609) (lf 1409359877) (lf 1409359877)) (node (lf 303139) (lf 11274838056) (lf 303139) (lf 303139)) (lf 139100906021045) (lf 140202699579599)) (node (node (lf 96217938927759) (lf 3359031) (lf 96217938927759) (lf 96217938927759)) (node (lf 128105521160359) (lf 16644595832) (lf 128105521160359) (lf 128105521160359)) (lf 106115691389089) (lf 57731139051561)) (node (node (lf 100615985488019) (lf 3424627) (lf 100615985488019) (lf 100615985488019)) (lf 35737416622097) (lf 13758931085) (lf 130857723101360)) (node (node (lf 8117414157133615939724) (lf 10940022812) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 105015642742935) (lf 5839069209) (lf 17114783959))) (node (node (node (lf 1105927) (lf 3350935) (lf 1105927) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 12080185396) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9298010295745849426076) (lf 1013431976714698912)) (node (node (lf 1543675923) (lf 3522881) (lf 1543675923) (lf 1543675923)) (node (lf 1417379) (lf 126458199326806) (lf 1417379) (lf 1417379)) (lf 1728707) (lf 893035)) (node (node (lf 88520954929289) (lf 3539325) (lf 88520954929289) (lf 88520954929289)) (lf 106114751766673) (lf 16040845519) (lf 2023669)) (node (node (lf 122606218076311) (lf 10603487262) (lf 122606218076311) (lf 122606218076311)) (lf 136901614297241) (lf 16846135515) (lf 8523849851))) (node (node (node (lf 1122313) (lf 3326235) (lf 1122313) (lf 1122313)) (node (lf 30239724216359) (lf 125356540198966) (lf 30239724216359) (lf 30239724216359)) (lf 106115691405495) (lf 9003074085041039229092)) (node (node (lf 29138736029701) (lf 3539285) (lf 29138736029701) (lf 29138736029701)) (node (lf 7315234829) (lf 136354743648356) (lf 7315234829) (lf 7315234829)) (lf 127008023109831) (lf 16980484301)) (node (node (lf 87421711769747) (lf 9664225296) (lf 87421711769747) (lf 87421711769747)) (lf 12550856883) (lf 679955) (lf 2007157)) (node (node (lf 35736342749209) (lf 139648580960286) (lf 35736342749209) (lf 35736342749209)) (lf 1531963) (lf 8389369885) (lf 114852675792889672658419772))) (node (node (node (lf 42333143965709) (lf 3457321) (lf 42333143965709) (lf 42333143965709)) (node (lf 6715398561535624495238) (lf 136352327729216) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 7084410014100092207262) (lf 131407143297191)) (node (node (lf 47832447000599) (lf 3408231) (lf 47832447000599) (lf 47832447000599)) (lf 4228243495) (lf 1925327) (lf 16040714415)) (node (node (lf 85837127663781805736280076) (lf 98966247473176) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 9002857885867424759956) (lf 103367511432038389123694614) (lf 16443547829)) (node (node (lf 106113677910169) (lf 15033720928) (lf 106113677910169) (lf 106113677910169)) (lf 33539064504349) (lf 69825364451359) (lf 115457138711704186097745982))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2bfe0ed844b0925 0x1694580c5931575 0xe843a783a89607 0xdec3a383848743) (w 0x3d4125842f06f7 0x2c161ac83a48753 0x2c1e07a824506f5 0x1174584c7bf0ff9)) (q (w 0xbac0cc4b0b8f1a 0x11b41674b0d85d2 0x24e4479446388c6 0x1fc43a087ec91e7) (w 0x1dcc070836c8fdb 0xf0c1bf47f1869e 0x187c2c14b0f884a 0x250c44f4b118f3e))) (q (q (w 0x17f440d8b0a9627 0x2c5e49c8936962b 0x198633087430ccd 0xaec22d825f0715) (w 0x20d44378887047e 0x1c4168833105e 0x1d4c40646678f1a 0xfa40bb4b198e9a)) (q (w 0xe3258dc19b0346 0x251c45387fd0e6a 0x23844728843108a 0x185430585049087) (w 0x2c761a7838c91c3 0x1f2c3f34b1f820e 0x2c8e3cf85869643 0x250c4a04b25822e)))) (q (q (q (w 0x1ff4594c935164f 0x1efc3c586010fc2 0x57c07681989657 0x434089801a965b) (w 0x16143a6858a965f 0x7a406e81388b0b 0x2cc606d836c8b17 0x2cce53f83d31439)) (q (w 0x1eda590c7751641 0x1df457c4b358792 0x1d243f34b378ef2 0x2cee10081509673) (w 0x1186230846b059d 0x2492235c6450ce1 0x1faa59ec9411286 0x24ac4304b3f8f96))) (q (q (w 0x24e445b4b41912e 0x2d161e88b329687 0x2d1e3da87951571 0x1eee3dd873f0f71) (w 0x28c25a4c9331199 0x2cce5998b45079a 0x2d1610a81ff13a5 0x1cf25a5c3cd02a2)) (q (w 0x28c248dc8491236 0x1ff25a6c3c70796 0x8040a54b4f9042 0x225e495889696a3) (w 0x2d2e5138b4b14e9 0x2d2c10a82011391 0x2c4c4494b4b82a2 0x1e8423d83a496a7))))) (q (q (q (q (w 0x235e49c88d696ab 0x2d5e0c08b4106e1 0x23b25acc8491125 0x2d0c44a48ed91de) (w 0xda45aec48f16b7 0x260c1e7899696bf 0x1ed25b0cb3312fa 0x24ac46c4b638eea)) (q (w 0x2d96308858691b3 0x2d3450c83d31499 0x2d9e3e587e8969b 0x22d25b4c44d0ff9) (w 0x1d942bb4b6b9286 0x2dbe58988b496db 0x1cac45c889706e5 0x26825afcb5f091e))) (q (q (w 0xdfa5b8c9b907a6 0x21440854b738e9e 0x2dd619c82ce90a3 0xe2a5bbc345095d) (w 0x2340cf4b79913e 0x2dee1a7836e811b 0xda61b9872b06d1 0xdce3ca87991591)) (q (w 0x2df63bc8775149d 0x215a5bfc6d90fd9 0x2114431483b9076 0x222c47588d0908b) (w 0x1ed242bc2bb09e2 0x2ad455488638f32 0x1df43ba8a4c9703 0x2e1613a83a69707)))) (q (q (q (w 0x28fa5c3c79b0f69 0xdfa5c4cab50ef2 0xd142534b8b86ba 0x2e3e120837a971b) (w 0x22325c8c4430749 0x1622446c2bb107e 0x24e44934b938e8a 0x1e841d24b95912a)) (q (w 0x2e6639c8654972f 0x2e6e219877d0fd5 0x214a592c6231649 0xb8416748539246) (w 0x2e7e49c8894973b 0x2a7e5078a9f0035 0x1fb25d0c7450fd5 0x2e962f68ba38dbe))) (q (q (w 0x2e9e46e88ef1135 0xdfa5d4c5c50c4d 0x9bc1d04bab8866 0x2ebe23982ce975b) (w 0x12545b5cb6b1281 0xdc439d85769763 0x237647788dc9767 0x28e25dac5d71331)) (q (w 0x29ca5dbca43042a 0x29d25dccabb042a 0x274a5ddc20b0412 0x1fb25dec20b03ea) (w 0x24ac4944bbf8d9e 0x1eac5e1c8b91783 0xb3a5e3c495178b 0x18442c24bc985ce)))))) (q (q (q (q (q (w 0x2f364a188fc9797 0x1f143fe4bcf91e2 0x1d343ad83a68f8b 0x2f4e5e7867497a3) (w 0x18e25eac7cd0b95 0xe9a5ebc5510bce 0x222c15d4bd98f42 0x2f6e3ca87b49117)) (q (w 0x2f7610086170c81 0x2f7e51383d315a5 0x14125f0c5eb1735 0x190c29c85bb0a36) (w 0x1d1c3f34be38c82 0x159c0b385ca97cb 0x159e1a284ac82cf 0x22825f3c7411021))) (q (q (w 0xd3c44a838d1082 0x2fa63c3876716f6 0x27364e089cd0035 0x2fae08b811b0222) (w 0x27ec5458b2f13a1 0x1e9c1d34b2f97d6 0x8a411589eb17d7 0xd643be8baa97db)) (q (w 0x82421684ae9757 0x2fc65b7849297df 0x24ea5f9c8971275 0x2fcc3f04bf59256) (w 0xdb25fcc36917ef 0x1e5c3d84bfb96b6 0x2ffe2d18aa897fb 0x28fa600c5a3156d)))) (q (q (q (w 0x2c4c49a4c038b46 0x124c31687e0980b 0x227c4a188b5126a 0x1efc226878d0716) (w 0x1f84602838a8c5b 0x30163df844d0f1a 0x301e4bf83b31301 0x301c1df83cb146d)) (q (w 0x30262d18a58980f 0xe2a605c5a31311 0x2fc41c54c0d889a 0x288a5f8c78d089a) (w 0x2d0c49b4c0f8b46 0x3012608c4931687 0x29c455c8829080e 0xd3c40785a30bae))) (q (q (w 0xf4c13f8c090616 0x300c60583d1077e 0x1d7c3ba87791802 0x169c3dd87b10e82) (w 0x17412e82290f2e 0x21ea609c67f0cfa 0xa4460ac8951272 0x30660778152982f)) (q (w 0x306e43e892b1171 0x22a42bf884711cd 0x1f563ea875c983b 0x176c60fcbf706d5) (w 0x25da2edc76d0826 0x2d244894c2183ca 0x30963798c2389e2 0x309e0f284510929))))) (q (q (q (q (w 0x2032462c92b1189 0x24ac4514c298f96 0x1ff41c588a3928e 0x30b6031894e9857) (w 0x221c491c9231065 0x10c41674c2f800e 0x21f6495887c9863 0x233a618c41f1861)) (q (w 0x248e27880071246 0x1942619c34f06d5 0xd641c04c358e62 0x58c2f285ca986f) (w 0x30ee1a7838a9873 0x30ea61ec0870165 0x10d41674c3f8f1a 0x8dc32a4c418842))) (q (q (w 0x72c1f684809887 0x20fc41e4c4583a2 0x20fe1ae80d2907b 0xdfc23882e9059d) (w 0x311e1ac8b050702 0x2392624c35f0eb9 0x3b45c548e591de 0x312e11b82909717)) (q (w 0x1d7261fc44d187d 0x1a7c32a4c4d8f9a 0x117c2544c4f846e 0x314e49a87e098a3) (w 0x315653b84c514e1 0x1f8262bc3f70955 0x2d6c2494c599822 0x141262ec36d18b7)))) (q (q (q (w 0x1c8438d85310dc6 0xb9c38c4c5f897a 0x1d043d84c618e42 0x1e4c58f4c63901e) (w 0x1c6463086ea963f 0xc1c14c827e98cb 0x31a63e982ce98cf 0x2322635cb430fbd)) (q (w 0x211c42d48c991de 0x31b606e89a290b7 0x24ea59ac7791669 0x20cc00348d991b2) (w 0x21245bc4833906a 0x21263bb865c906b 0x2de61858307094d 0x1c6c39085170dd5))) (q (q (w 0x31c60b081cc98df 0x29123eac5630fa9 0x2962639ca3f098a 0x1f7263aca5f098a) (w 0xd641be4c778a1a 0x31ee1ac8a4a98f3 0x22a2440c8471101 0x9cc16748a9908e)) (q (w 0x31fe0708b7a98fb 0x2ab2423c8471139 0xaea263c4cb098e 0x93463c489d985e) (w 0x30de1d98c36985f 0xe2a443c8870575 0x9dc52c4c818e72 0x1cc43274c839446))))))) (q (q (q (q (q (q (w 0x233e46784f0990b 0xb3a643c417059d 0x197a644c42f083a 0xba412a4c8b8db2) (w 0x3744d64c8d86ea 0x3246479887a991f 0xdfa649c03706fd 0x2d4c6064c9585d2)) (q (w 0x3841b74c978f1a 0x1e346064c998ee6 0x231e48c88c6981b 0x68a636c0e118d9) (w 0xecc63c4c9b8102 0x327e1d98b04993b 0xe42650c6e70cbd 0x1ff2651c78d01fa))) (q (q (w 0x20b40034ca58e6a 0x1174651482d905e 0x21fe48c887e905f 0x31a2651c469101d) (w 0x88c64c4c698d9a 0x58c2824ca7843e 0x1e4c22583909953 0x32b63e5880e9957)) (q (w 0xe22633c22918cd 0x26921c4c3910e5e 0xd3c1c743918bb2 0x11343958c58995f) (w 0xa4a62cc7bf17e2 0x161a658c2370d3e 0x21405b4cb38bea 0x32de39a87e0996b)))) (q (q (q (w 0x225449b8cb986da 0xd341d248419082 0x24de1a180b6912b 0x32e265dc15f01a5) (w 0x24f63b6893d1136 0x21e265ec06f0165 0x227e44f8cbf9286 0x2fee3b980e517f5)) (q (w 0x31ba660c3d30f75 0xe3a661c27f057a 0x31c0e54cc581f6 0x33262258c3a998f) (w 0x1d72665cc5b06d5 0x23a21f8c3f307e2 0x2c2474c4f11692 0x20465e4b49861a))) (q (q (w 0x333e1f48438999b 0x72a668c30d0151 0xc9c24b4cd382be 0xf2c3bc87b699ab) (w 0x321e2118c8699af 0x110266cc2e90879 0x330a21dc43b0582 0xf4c63387750eee)) (q (w 0x2bdc3dd87b1077e 0xf4c13f44418452 0x318c18587b9077e 0x110602e82290882) (w 0x8a413f830b18c5 0x317c6344cc380ba 0x336e11486cd0fa2 0x33764bf85951481))))) (q (q (q (q (w 0xe2266fcb5306d9 0x338e24a8ce196de 0x1ddc16082cd18dd 0x185c3d8847f0eea) (w 0xf3c66d880d101e 0x19f46338cc304e6 0x330e02e867f0f2e 0x330c4c685951575)) (q (w 0x16ac5554cc39826 0x183c672c98d19b7 0x330c3d88741101a 0x304c33f867d0f2e) (w 0x330c1ca8c629987 0x1ee433f867d0f2e 0x2ae23dcc67d0f2e 0x330e4cd8c638b56))) (q (q (w 0x19f433f84410f72 0xecc3d944418f2e 0x14f465447b98ef2 0x12f447081d1039a) (w 0x339e28e865e9953 0x14c431d4ce98cc6 0x180422887fc99d7 0xefc08a83a499db)) (q (w 0xdbc39c865099df 0x1c8428b871a99e3 0x33d618680aa99e7 0x33de00b8013025d) (w 0x12b42548333190d 0x1fa432d837c99f3 0x1eec3da87490e9e 0x1acc3d9465b8ef2)))) (q (q (q (w 0x1d54170837c99f7 0x12b2173c2e70fd2 0x27c05c4cfd866a 0x5640ad885699ff) (w 0x340e49589469a03 0x34163cb86ad0f65 0x341e15e82c10909 0x1e5c35486470d0d)) (q (w 0x2c004812e9a13 0x34363bc88629a17 0x160a687cbf511e9 0x324c64e4d118c1a) (w 0x181c2c14c9386b2 0x15942c44d138ac6 0x23268ac7a70246 0xb841bd408d8bd2))) (q (q (w 0x19ec3914d17895e 0x183c4084d198e3e 0x258a68dc7a708d2 0x321a68ec06500c2) (w 0xb3a68fc42715e6 0x204220cc4190852 0xd0416744298c2e 0x348e1a084ae9a43)) (q (w 0xb041ad825706f9 0x349e10784ae9a4b 0x34a602d805d074d 0x34ae37786f110ad) (w 0x1a0a696c6ad0f75 0xc2c1414d2f8c8e 0x1d6c5e883a51a63 0x34d602781509a67)))))) (q (q (q (q (q (w 0xe9c1d28d291a61 0xe02698c11d0b12 0x34de0798153005e 0x238c1c9873b0afd) (w 0x1cd41c94d39914a 0x24644a388a51006 0xe4e48089031256 0x39420985df1765)) (q (w 0x12bc23284189767 0x10646284d3b895a 0x34ec1a08335059e 0x348e2118d2298a3) (w 0x117408386011a71 0xe4e1c986729a73 0x34ee2bb88d90fc5 0x34f63b484c90da2))) (q (q (w 0x194247ac92b11e9 0x1b4c11987e31a1e 0x2d644a04d3f8ed2 0x2d6636787e89283) (w 0x297a681cd031201 0x23844e24d418d66 0x1182470ca3d1496 0x350e25484af0682)) (q (w 0x1902481c9191205 0x18443204d458a96 0x34fe20a8d3e9a8f 0x34c46a4c11d17d9) (w 0x152c30686409a63 0x35362f486429a97 0x178c31e4d4f8aa2 0x32fc47e4d518c0e)))) (q (q (q (w 0xc1c08c828291fb 0x32fe1d183a50452 0x55c04a80971139 0x7640d581af02b2) (w 0x203c33d83a2812b 0x343c3f1467b88d2 0x22645d94d538cae 0x2e9c2bb48db91b6)) (q (w 0x162433e83a6974f 0xe9a6aac11d1767 0x23da6abc25d01f6 0xb40a648f79232) (w 0x1ddc3db491982a2 0x356e3cb86a91ab3 0xe041bf83e719b1 0x3576078837a99b3))) (q (q (w 0x34826afc3070959 0x12a4257845f08ca 0x358613d83a29a43 0xb3a494cbf51251) (w 0x5841fa4bf588be 0xb4017837a9ac7 0x1a8434b8aae9acb 0x35a636c87e89acf)) (q (w 0x2e726b5c7e915e5 0x1443434b9d8612 0xe141ad8b9c9adb 0x203a1c2c4af06fe) (w 0x1e743458d6f8ea2 0x1d0c3ac837c9ae3 0x35d637a880c9ae7 0x35de3a187590701))))) (q (q (q (q (w 0x1a6bcc5170c85 0x1f4680483d907a 0x35ee0ec817d0302 0x1c7a6bec6070b09) (w 0x35fe19a84ad0626 0x35ea6c0c60f0b09 0x26404b8d01082a 0x218443481af0356)) (q (w 0x1e8c343409783b2 0x328a20ac6470d4e 0x2b0a430c7410e7e 0x9f41d348698b26) (w 0x360e04f81d09947 0xa0a6c2c3e70909 0x203c1d186fd0dea 0x11445954d878f42))) (q (q (w 0x11e45d74d89903a 0x362e2ef87e0975f 0xe026c6c2c70879 0xe9a6c7c77f04a2) (w 0x36461ac8b050616 0x35826c9c6450ce5 0x1e945824d618f4a 0x2c146c88d849b2b)) (q (w 0x325664a83809b2f 0x4ca6ccc60f1645 0x1d726cdc00b0012 0x10346c44d9d87d6) (w 0x230445f4d9f8bbe 0x36865d78b04917f 0x19d26d1c5570175 0x365a6d2c4d70c8a)))) (q (q (q (w 0xd641bf8d91188e 0x36863d08da0988f 0x1f826d2c78f1b49 0x203a6d3c7bf103a) (w 0x1de45c34da998d2 0x13c02a80b09b57 0x81423084ac9b5b 0x4400480f69b5f)) (q (w 0x36ce02c83a29b63 0x3522480c92b1201 0x119467e4d49870e 0x33f6215841b059e) (w 0xb3a6dac5f50c79 0x10fa6dbc42b0836 0x1a026dcc2bd058e 0x23044364dbb8c8e))) (q (q (w 0x36f62e68db490db 0x33b26dfc7bf0ff5 0x1bf46344ced8f7e 0x26b26e0c8151022) (w 0x2ec26e1cab7081a 0x2d526e2cced08a2 0x19926e3c359022a 0x11d44084dc98ea2)) (q (w 0x1fa26e5cc69059e 0xdfc1c287550d8e 0x20521c2c4270952 0x2b82409c8130e92) (w 0x4ca40acab7098a 0x95a6e6c35906ba 0x33d201ac03505d6 0x1546684cf580aa)))))))) (q (q (q (q (q (q (q (w 0xd6113803499a3 0xa02142c2290509 0x8ac1b242818452 0x1f5e36687d686cb) (w 0x139a383c6c90e0d 0x130432444e7897a 0x139625e84e48c93 0x15a2267c4bb099d)) (q (w 0x12ec2684569897e 0x134e25d84d289a3 0xa1a13fc22904fd 0x8a414142878452) (w 0x1bae36386ea8507 0x94a12bc22704ad 0x89c12c4253844e 0x96e113825a84b3))) (q (q (w 0x327212ac22704a9 0x1e6c64f4c9d8ef2 0x32361138c8c993f 0x1ee261bc779186d) (w 0xec46e34dcf8f36 0x2e761138b9c9b8f 0x1b5a587c0f1161d 0x1afc36a46d78d7e)) (q (w 0x9b6110826c8dab 0x1bca26ec4b509b9 0x87c11f46f38d82 0x2dee3b38b7a847f) (w 0x328263fc77318fd 0xecc6494ca18ef6 0x33be3cd8cee9927 0x36aa666c2071999)))) (q (q (q (w 0x1a446d24dd1878a 0x2d3e3c18b4e9b4b 0x313a5b4c78d16d1 0x41c6554c4f8ee2) (w 0x33b63c58cec9957 0xb9a46dc76b11b5 0x1e3469c42e78862 0x210e3c688429a73)) (q (w 0x317a5f1c4bb17c5 0x7ec6544c5f8586 0x34961658d249953 0x34f2699c74d1a65) (w 0x1e346154d3d8bba 0x316640e8c589857 0x354a6aac7a31aa9 0x1e8433d4d538ed2))) (q (q (w 0x37163c58dc48cf7 0x3012695c6c11a55 0x1e441c94c05903a 0x34c61c38d308727) (w 0x1a333c21f0ccd 0x20c400348399072 0x1e41b80069063 0xaea061c84f0185)) (q (w 0x221415d48379106 0xaee44482ba909f 0xf92441c8ab07c9 0x22bc1f24885915a) (w 0xf9645883e49113 0x13c2455c8cb09e1 0x234427848ad919a 0x13c646984f0915f))))) (q (q (q (q (w 0x1cf2458c91d0e79 0x248439e48cb923e 0x219e4a188668e7b 0x2212441c9431105) (w 0x24e445848859272 0x232e49588ca9163 0x21aa42cc8ef10b1 0x23bc061486b91de)) (q (w 0x219646088648187 0x20da1f2c8c107c9 0x24c445548379262 0x20c649988309157) (w 0x22b2427c933109d 0x245443848ad9266 0x230648a890890e3 0xaea003c915000d))) (q (q (w 0x23ac41c42bb922a 0x22be47588ae9073 0x6a42fc8b310bd 0x13ec00d48b39536) (w 0x12fe25f801a89f7 0x6a25dc4bb0035 0x12f400d44b18962 0x1306260801a897b)) (q (w 0x6a27ac4f50035 0x288400d45018a02 0x2346549801a919b 0x6a469ca870035) (w 0x2a8c00d48eb94de 0x2426553801a91df 0x6a48aca8b0035 0x2a5c00d491d94ae)))) (q (q (q (w 0x24864c3801a923f 0x6a495ca8f0035 0x258400d4931947a 0x6e4d5801a9267) (w 0x141200cc0190a09 0x3c282493993e6 0x5600a8504801f 0x22ca282ca0b1271)) (q (w 0x8b432448b39416 0x12c64f884b08c93 0x324a260c22d0981 0x278c46649398ef2) (w 0x234650188d0919b 0x23aa4a1c9f711a5 0x284c47748eb93de 0x242650b890891df))) (q (q (w 0x247248ac9fb1229 0x281c48f491d93d6 0x24864bd8920923f 0x24c2495c9ff1255) (w 0x2554499493193ce 0x6e4cf801a9267 0xb9a4aac81d19d9 0x20746e242e78efa)) (q (w 0x261e3d38d3092c3 0x125a4d5c23719e1 0x2dbc24749ef978a 0xdaa4f9c44b163e) (w 0x2f1a505c2371732 0x26ea510c82108a2 0x2ab251ec405080e 0x227252bc6a10d3a)))))) (q (q (q (q (q (w 0xdb411a835306a2 0xbc12b4a6f86d2 0x282a543c381192a 0x282e3b88b9f11e6) (w 0x3c00a8019153d 0x43c54f4a8b95de 0x41c1c64a8f8232 0x1e943434a938896)) (q (w 0x1b6c2a88718952f 0x182430980149537 0x2a9e22e8b1e9547 0x124a5cbcbaf172d) (w 0x10144f74b999786 0x2e665cc87aa978f 0x33b64108c9388a2 0x1afc16c850d10ad))) (q (q (w 0x291a678c6510caa 0x11fa698ca3f09ae 0x1f2c61488110626 0x2b8c2628ab89b8b) (w 0x11442258a6a9ba7 0x2f165e28afe9bab 0x2b8a6ebc2450701 0x273a6eccab90d36)) (q (w 0x29626edc9d50d36 0x268a6eeca5f0d36 0x18e26efc407081a 0x378e3098de18a96) (w 0x37964e7844b14b1 0x379e3b187671489 0x37a6570869b156d 0x2c7a4f9c40513e5)))) (q (q (q (w 0x337e225834f19be 0x37ae08c810f1261 0x37b637a82770d05 0x2fd26f7c46d0959) (w 0x12bc2548333067e 0x37c66d683a697eb 0x2c26f9c7a70256 0xdf26fac3090622)) (q (w 0x34941ad8df7806e 0xb9c18482cf1a4b 0xb9e1c284af0952 0x37e61bd80350345) (w 0x248e2af855d1245 0x98613082671139 0xb9a133c7cb1021 0xdfa173c4270efa))) (q (q (w 0xb3a692c35b1a4a 0x1f12199c33f0666 0x1d4c2c4433f8bee 0x1f161328d928bef) (w 0xa426fdc35b1ac5 0x30e26fec221043e 0x30e63e6861b0ac6 0x37fe2b2812101a5)) (q (w 0x3806076815f06ba 0x99a701c3570719 0x18645454e058f3e 0x38263e787ea9c0f) (w 0x19d2705c2e104ad 0x383e3228e0d84ca 0x3c00a801911d5 0x384e39a838a9c23))))) (q (q (q (q (w 0x2bdc00780151211 0x26c04280b09c2b 0x38661d683a49c2f 0x280270dc4570ff9) (w 0x3f41c64e1d8ca2 0x388643681aa9c3f 0x1afc36287df15e1 0x389631085849c47)) (q (w 0x1fea713c79f102d 0x1b5a714c2fb05fa 0x22ae35f88ab121a 0xcae1958837111d) (w 0x1b5a447c4550715 0xd5444746d785b2 0x38ae3618650911f 0x8a4364830f1861))) (q (q (w 0x129c2118dc09c5b 0x19d21d6c3ad08d2 0xbec1c54e2f8e72 0x88410f82929c63) (w 0x38d602486749c67 0x38de17e82f91b25 0xe2a71ac0471c69 0x1bd43904e398886)) (q (w 0x38f6322864e9c77 0x1faa71fc0650525 0x39063be83830eaa 0x38aa721c6f51025) (w 0xb543ef4e2b8d7e 0x111c2494e458da6 0x321664287de9c8f 0x391270cc3591c31)))) (q (q (q (w 0x95a61ac6d3186a 0x9c1494e458dc2 0x6400a88d09c93 0x1bd440b4e4b801e) (w 0x38663d38e189c9b 0x347e2138a131a3d 0x1612727c1290755 0x29f47084e518bea)) (q (w 0x394626a8e509c23 0x193a729c34912e5 0x1fea72ac6bf0d86 0x3f41c74e578f8e) (w 0x396e37d8c289cb3 0x2d9a72ec9031259 0x397e3be84310dc2 0x3986050854f016d))) (q (q (w 0x153c37b84df0a89 0x1b52731c6210142 0x1bca732c8af121e 0xff47234917922e) (w 0xc6c190888a9c8f 0x1be413d86829ccf 0xeb41a08dc09cd3 0x24521d6c7a108d2)) (q (w 0x2b0c00c800f002a 0x125460d82949cd7 0x39be45f84929cdb 0x1ffe400872d0ffd) (w 0x1fba400c49516d6 0x4a44ed4e718f9e 0xe3439a8b689ce7 0x1f1273acb13164e))))))) (q (q (q (q (q (q (w 0x118c6e04e778f22 0x23f647e82949cf3 0xd0419a84631b51 0x195464882929b53) (w 0x1ff273dc64504ca 0x16c455a4e7d964e 0x14b433a45b38b66 0x1e4432286930f8a)) (q (w 0x13542c2452d84ca 0x228c58a47c581f6 0x30466088da6962b 0x372a73fc7cf0fd1) (w 0x397c7028c290626 0x31e449c82569cbf 0x1fa2740c3b30ef2 0x3a0e1678c310dc2))) (q (q (w 0x3a162c1805b0259 0x8cc20586d31aa5 0x3a1e1d98d0c9aa7 0x327c6cb8d071d01) (w 0x20343a886829b2f 0x1a02744c6ad0dea 0x1bd4609880d0ea2 0x241a744c6ad1d12)) (q (w 0x3a361c58e8b9152 0x194a635cc6b0925 0x20d443c46538e52 0x20d660d848e8e53) (w 0x6470a4c1b852a 0x1e343fd4e1595ee 0x2ae431189ce9d1f 0x3a4e37687fe9d23)))) (q (q (q (w 0x3a5655286231395 0x19d274bc4331749 0x19143c8826511fa 0x216409c48fd8d26) (w 0x2d5274dc8a71d33 0x6dc0594e9d8252 0xcd416741b7838a 0x89c1be4e9f8682)) (q (w 0x1d541c04ea18456 0x16343ab86869d47 0x3a9e1a484ae9d4b 0x3832754c34912d9) (w 0xd40cc4eab8f22 0xcdc05b4ead8706 0x22d4589838c9d5f 0x39d63c68e749d63))) (q (q (w 0x39d2759cb43092d 0xc3c13f4e75889a 0x192275ac6870d02 0x99473646498d96) (w 0x37de6fb837e9d6f 0xe22742ce851645 0x3aee2c28eb981f6 0x12fa5acc3f716b1)) (q (w 0x1efc3fc4ebd8aca 0x3a761ac8e9c9d7f 0x68a760c6fb18c9 0x27c05b4ec3810e) (w 0x1e543d84ec5866e 0x3b261e287ba9d8f 0x1fa46fb8e4506f9 0xe32722c7490e9e))))) (q (q (q (q (w 0xe2a765c0fd0896 0x3b363c8844904d2 0x2da767c26b071d 0x160a768c0b90056) (w 0x1abc6f64ed38c32 0x3f422583889bdb 0x1a0422086829dab 0x1f7a220c7950fe6)) (q (w 0x14ec2734ed7880e 0x139233cc6791db3 0x3b6e02d85390b02 0x1f5a76ec0cb02ed) (w 0xc440544edf87de 0x2512770c1cd0396 0xb1c2434ee39162 0x65c04944838906))) (q (q (w 0x2e417280330a46 0x3cc0a941978166 0x118c2118d16890f 0xe163be83849a2f) (w 0x2d8a772c7a11959 0x1b643f34ee78f36 0x4403a4ee98ef6 0x24640a6815101f2)) (q (w 0x33f667e8d209dd7 0x261a776c7130fcd 0x2a1c0a94eef9766 0x328e3d28ca29de3) (w 0x34ea46cc8d90aed 0x15da69dc7310e6e 0x1ccc47c8ef391ba 0x1da469d87e30c9e)))) (q (q (q (w 0x3bd608e814c9a77 0x3bde3ce86f51b51 0x139a77cc6791019 0x16243068efb80a2) (w 0x45c5b24efd8b0e 0x5400780749dff 0x35b2780c5570aa2 0x1b6c3304d6d809e)) (q (w 0x3c1636d87229e07 0x53a783c77717b5 0x161a784c3a7009e 0x1c345b34f0b823a) (w 0x32b437e8db7094e 0x3c3e37087ec9e1b 0x3bc788c06f02a5 0x4745e885889e27))) (q (q (w 0x3c5e29c84e69e2b 0x159478cc5890b0e 0x44c0a84f1b8f32 0x1eea78ec06903fa) (w 0x1e645b14f1f8d66 0x53402681529e43 0xe0464a82569e47 0x3c9e04280ba9e4b)) (q (w 0x19da054c0a903a1 0x93432f4f29979a 0x304c3414f2b8dba 0x11dc6774f2d8d02) (w 0x3cc6323865e9e5f 0x3cce35486471091 0x3cd604f83070161 0xd643cd8db3193d)))))) (q (q (q (q (q (w 0x3cde02c82829b67 0x3cb279cc77719f5 0x3cee3cb86a90c8e 0x1ddc36c8b3919f5) (w 0x3cf63ca826699f7 0x95a79fc3070505 0x340c3fd4f418d66 0x30be2178c2e9e87)) (q (w 0x365a7a2c0f51b1d 0x34a409585850c22 0x66a7a3c79b06b2 0xe2a0dcc1b9037e) (w 0x2dda0dfc2210446 0x2c4c49243c18782 0x1ddc323875c9e93 0x3d362d18a849e97))) (q (q (w 0x2a127a7c63d1519 0x3d4e4c28f518b56 0x161c0a08f4d1e9d 0x17142e38f530f32) (w 0x169c5464f558b82 0x4b40d8863d1eaf 0x17142c380cb026a 0x3d662e385c10f32)) (q (w 0x2a94608c81d1821 0x3d6e225840d1022 0x3d6a7aec2150c79 0x177c0b783ed03b6) (w 0x272c2e285c902f2 0x82c31e4f5b8ed6 0x29b47ad89a91ebf 0x17145b18aa11eba)))) (q (q (q (w 0x3d345464f618b82 0x261408b8f611ec7 0x29542c380cb1eb2 0x3d543cc85c50b8e) (w 0x3d6635884e69eab 0x3d86544859f1509 0x210e30088430afd 0x3d967aa858f1511)) (q (w 0x26a44af832713e5 0x80410582131396 0x29b451d8a1f03aa 0xf441e583d30c7a) (w 0x17147b287b5151a 0x3d844c28a890b82 0x2a324f9ca551eaa 0x39466f4f678b1e))) (q (q (w 0x59c0b589a91396 0x5ae2e085c50b92 0x3d6c7b4c2010c79 0x17047ae8a6d1352) (w 0x101c0b58f5f0b8a 0x1de43ba8a3b1542 0x3d7453689f30ebe 0x3d844c28f65151a)) (q (w 0x2a242e085c514aa 0x3da44c2416b9eaa 0x27ce2c78a8d0b2a 0x27ca7adc5951309) (w 0x3d3a4f9c5c10b8a 0x21b40d581d503ca 0x41c300857f11ce 0x12dc25a89f31396))))) (q (q (q (q (w 0x1e4c2e085c502aa 0x167c4c249f3889a 0x26147ae8f669ecb 0x2a944f98a6d0b2a) (w 0x3d54544816b0f2a 0x5ae2e085c514aa 0x2a124f9c0f30961 0x155c31f4f558b52)) (q (w 0x3dae7aa8a9c8c7f 0x177c608416b82d6 0x82c4d48f6d881a 0x1e747264f6f83aa) (w 0x35d63ce8d749c9b 0x314a710ce2111cd 0x12dc1a784071236 0x18346754c538972))) (q (q (w 0x22e0458b1a99d7 0x3dc6105820102e1 0x41c25b84b51085 0x12d4710857e9087) (w 0x184c4094e21896e 0x3c2584f738df6 0x3dde2a58f758032 0x7427bcca990a2a)) (q (w 0x1dec6b44f7b8a6e 0x3df6072836c9ad3 0x5cc7bfc1ff0299 0x8240ff81709f03) (w 0x3e163d185889f07 0x1fb27c3c2ed04a5 0x57c4d44f89885a 0x12e425a8e0c9f17)))) (q (q (q (w 0x3dde2a88f769c1b 0x272a4f9c0c713e5 0x169c4c24f8b9f16 0x12e42598c429f1b) (w 0x68c015814a9887 0x11f42144f8f81de 0x3a23ec7950f96 0x3e4632186150a2e)) (q (w 0x165454486110c79 0x18542a8800e9f27 0x3e4c4c28f690c86 0x5dc0ba81fb0bd6) (w 0x18f27b4ca9907d2 0x1f3c0bb81fb1f22 0x2a642f587ed0fd6 0x19027c8cf690eea))) (q (q (w 0x3d4a7bcc6151ef2 0x179c0078f790402 0x5d40b883f30fd6 0x3d345468f691f22) (w 0x2a743ba816b1532 0x37da258c4b11eaa 0x15343204f69878a 0x3e4642388fa9ef3)) (q (w 0x14e42c44f9386de 0x8542544f958b0e 0x17c47a8898507a2 0x17c629083ed02ca) (w 0x3d461e882150299 0x12a425783091791 0x5ca5e4ca9913e2 0xf445e4820903fe))))))))) (q (q (q (q (q (q (q (q (w 0x2a243cc8f949793 0x17c45e489850b2a 0x1fac3f485210032 0x32c06887751532) (w 0x2f263ba87ea8be3 0x34454c8f950031 0x28ea7cbc7990196 0x14843f44f998796)) (q (w 0x3e5e7cb87751792 0x3d9a7cdc1d50345 0xdfa5e4cbc90bce 0x7b47c54f9d8796) (w 0x18547bc4f8b83ca 0x76c0f589cb12be 0x2d040be4f9f83aa 0x1dcc0728b4186da))) (q (q (w 0x3e7451d834f080a 0x26a47cf8595130a 0x17342c78a8d0bd6 0x1dd406380cf02aa) (w 0x2f2400c87750fd6 0x17c45368f971512 0x224c1b645f19532 0x1dcc0728bc99236)) (q (w 0x12e425b834f080a 0x28ec7ce8f5a9f2f 0x3e863ba8f9f9f2e 0x257c7d1c5570c85) (w 0x180471081d503c2 0x57c2f589cb020e 0x1e340aa8fa11352 0x388622680c7019e)))) (q (q (q (w 0x184400c8ba502e5 0x388454485870c1a 0x388606580d11532 0x161c2c485390c4d) (w 0x1e344e588431512 0x3e747c64627954a 0x22fc24984051476 0x1dd42fa87fd1296)) (q (w 0x1e3454485871046 0x57c4d48f9f089a 0x2a347c588230c4e 0x31c3ba844d1c42) (w 0x1e3406780cb01a2 0x166c4c24627954a 0xdfa421cb6307a2 0x3d447ad4e21878a))) (q (q (w 0x210e3a48843151a 0x2a345b183d11f19 0x210c544874916ca 0x29b406580d102e6) (w 0x1ef43e787cb0c4e 0x387a421c0c70e92 0xf444314e1f869e 0x22843b988b09f17)) (q (w 0x12dc7c589851c3e 0x3e7e1a787750972 0x15fc47388a9163d 0x3e7c54481070c02) (w 0x210c0af89cb08ba 0x189c5368e211476 0x1f3c3e58aa50f1a 0x12d42f887490f7a))))) (q (q (q (q (w 0x33c0638775096e 0x10b41e88f80819f 0x8047b345f187d2 0x189e06580c7029a) (w 0x1f9c46e85cd0aed 0x3e5c1b687bd1136 0x12cc25b877301ca 0xd3c3c983f70eea)) (q (w 0xdb2421c3cb1476 0x12dc3b980e5174e 0xbc44214ba78966 0x26a431383cb086e) (w 0x189e53683e902be 0x15fc2fa85fb1e9d 0xd3c54988a711ca 0x10cc0c3818f1476))) (q (q (w 0x189c4e58173020e 0xfa425b84b50f26 0x1ab478d45fb94da 0x32c3cc87750f62) (w 0x31c2f885fb1512 0x3d5a2f8c0cf0196 0x17ee3cc817316ca 0x1fc40d5886b1135)) (q (w 0x28ec22580fd03be 0x17ec0af84331396 0x3440aa85870bea 0x1e641f483f70196) (w 0x17645d345fb9ec2 0x2a243cc8b65151a 0x5cc51d834f0b2a 0x29b421684271352)))) (q (q (q (w 0xfa42f889850bf6 0x34406580cf07ee 0x2a740b58a550962 0x36c5a040cf9eaa) (w 0x12c61a7876d0826 0x287a2f8cec71549 0x1a6470645fb9c1a 0x3ac424946278f22)) (q (w 0x2d061f688109087 0x17ee34686b90bf5 0xf2c4d480e51475 0x3540a5814f03ea) (w 0x3ac619384949c43 0x29b451d82651991 0xf4c1e883cb143e 0x1de47ce4f4f8f22))) (q (q (w 0x19c637686709ec3 0x37027b3ca991eed 0x82c0b982c107da 0x27c47b3864117ba) (w 0xfce1f98b4093e3 0x2d063df881d16d1 0x314c2e68f670c71 0xf2c51d8c538eda)) (q (w 0x3dde40e87bf0f1a 0x20743df878d18a5 0x3e061e887ba98a7 0x2a944f8c79513e1) (w 0x2c7c3c98c1c9f2f 0x272c544844b020e 0x12dc25a86170c1e 0x3b8c5a04b1f8bea)))))) (q (q (q (q (q (w 0x2a943c68ee38f7e 0x12e425b85f5163e 0x3e5a7cfc76d069e 0xf2c51d8f9f1eee) (w 0x2a744f88f629eef 0x18f24f8c16b1eaa 0xfa421e820b031e 0x1ed43a78f9d192a)) (q (w 0x314c51d89f30ef2 0x3ddc24589f1154a 0x2a740678aa11ec6 0x27c652a816b1eaa) (w 0x34b43dd85fb1529 0x20745b489471202 0x3d8c7bb878d0f7e 0x3d5454e80cf1542))) (q (q (w 0x27c42fa8a5502d6 0x1de47cf8a3a8bf7 0x27c42fd8aa517b6 0x2a840b58a551eee) (w 0x3d5454e8f63019e 0x2a242c88a848bf7 0x3d424f9c60f13e3 0x11bc76e8177018e)) (q (w 0x1d044f9881107e6 0x31e1e8879517b6 0x38324f9cf8b13e1 0x22c454a8a1f11fe) (w 0x28ec1a78d2d0d72 0x1efc4f9875f0ef2 0x1a340638aa50f1a 0x17ec53683d11f02)))) (q (q (q (w 0x5ac52a84b9096e 0x33c5508f55153a 0x184454440c79ec6 0x22a441789cb0b3e) (w 0x287c7068265120e 0x33e3c686b9150a 0x28ec1a7876d1161 0x25245a08a6d078a)) (q (w 0x12e425b88ff1206 0x29b20b5c7bf0f1a 0xf241e78a3b1f3e 0x1e340b58e0d143e) (w 0x33c3dd816b8bea 0xf3c6218a1e819f 0x3e7c48d8a6d11e2 0x1ddc51d8a91069e))) (q (q (w 0x34b43d8875f0ef2 0x33c54a87970d5a 0x1efc3c684b9096e 0x17ee35687b0819f) (w 0x99454a89498f2e 0x287c536840d18b2 0x28ec3bc83c9078a 0x6242e689a90962)) (q (w 0x554320863903aa 0x12c63548bfc8313 0x12dc25a80ff0afd 0x2ff622e8e1e93e7) (w 0x3e4a629cbcf1c19 0x287a7a8cc43046e 0x1acc3d84f778d72 0x31e0638f529f27))))) (q (q (q (q (w 0x155c4e582030c81 0xc9c454895f1daa 0x383413288fd120e 0x3e5e548868d096a) (w 0x3e5c7cec6ad1529 0x3e8630780650d66 0x158c408846f02ed 0x3a121f9c3f30ea6)) (q (w 0x29b41f98d99024e 0x29543078a851f42 0x4d43cc80c70022 0x160c02d858687e7) (w 0x15442a580149d0b 0x218c0c4ca990312 0x1e6474287450ac6 0x2a8434680cf1542))) (q (q (w 0x295406383f3154a 0x18f2067cf771eae 0xf2c07c83f38bd2 0x2a347b881510296) (w 0x138454280150b46 0x3a142c2856300a2 0x1e6400480111532 0x3c043214f778236)) (q (w 0x5ac2f4815100da 0x18345528171002a 0x2a643078f710c22 0x3d8c2e2811b0022) (w 0x3e745508f770d1a 0x31c52a80cf130a 0x1dd41f487e8819f 0xe0c0c587ee82d7)))) (q (q (q (w 0x158c0b581750866 0x8bc36787530eb6 0x19543278e851476 0x12cc548876f1886) (w 0x1a343cc80110972 0x16120b5ca1f0eea 0x1386093818b89c2 0x26120b5c6b302d5)) (q (w 0x2a944e5882f1e9e 0x1e64307861116c6 0x3d3c5b1482f84ca 0x28ec61f8a6c9ec7) (w 0x3a545b183cb07a2 0x3e3413287991ec6 0x23cc0b5882f151a 0x383448388ff1152))) (q (q (w 0x2a5435c868d143e 0x31c52a80cf0d5a 0x5ae3cc87b0819f 0x1dd43d8482f8eea) (w 0x3d8e20387f09c1b 0x3a142b181891ead 0x1d143db85f10f32 0x20bc55087991d0a)) (q (w 0xdb471089ca8313 0x241c45488471e9e 0xd3c2038a850c4e 0x28ec50f8a6d00a2) (w 0x335c1e983d10b0a 0x1edc0c489850236 0x2a843b58e850e8a 0x229a0c4c799105e))))))) (q (q (q (q (q (q (w 0x112c0d58e2190d6 0x3f476a81df1e9f 0x272c3088f569ee3 0x310a7abc5f51ee2) (w 0x1ddc548869318a6 0x261466b816b1476 0x9943cc876b1eae 0x3f47a78eca9887)) (q (w 0x314c7718e9498a7 0x1db47cf8a8d03e2 0x17d425c84b7069e 0x314c59a8a3a98a7) (w 0x60c07c4c538f32 0xf4c036814f02a2 0x314c4c2811b19ae 0x440aa8c43143e))) (q (q (w 0x310e0c487990012 0x5443a280510b11 0x46c1e88f830f6e 0x3d42629c7990022) (w 0x1ddc54880e10d26 0x28ec1a7876d0f62 0x1eec1e783c5143e 0x29b462989850f32)) (q (w 0x6260c485c51886 0x29540c48e0d1541 0x6260678799018e 0x5aa621c74302d5) (w 0x1a1c02c85890e8a 0x198a629c79909c6 0x168c5464e9589a2 0x2a546218c529dc7)))) (q (q (q (w 0x33e06380cf0312 0x1a1c0c4c0590b11 0x1e6476387430e8a 0x2a5455286ad09c6) (w 0x295406787910f1a 0x154432140c7818e 0x310e3cb8e88819f 0x1102744c1fb0c79)) (q (w 0x3d3e3a184418dea 0x3d463dd83cb1eb5 0x27c27abc5911511 0x17e45a040c7818e) (w 0xd3c3b6836c9eb7 0x3dde202836c9ee3 0x2e827c1c41306d9 0x1c342554ba18ea6))) (q (q (w 0x1d243a98e849f1b 0x6ac710838c9f3b 0x35e66bc87ec9c43 0x22c2063c0c71ed5) (w 0xd3c1b64f6b869e 0x3e960ef84929f43 0x3d9a1e0c4270781 0x15940694f67802a)) (q (w 0x3e9e08880eb06ba 0x3dd27d4c60f0c71 0x1b6473f4f75802a 0x152c54c8f669cff) (w 0x15fa7d5c5151ecf 0x185454489cb020e 0x17d425b84b51a96 0x3dd654c8f749f5b))))) (q (q (q (q (w 0x3eac7ba8fad0c81 0x3eb6184871e9f57 0x62a7d7c44d1821 0x3ec6306818b8236) (w 0x3dd25eac60717a9 0x12427d9c6070c1a 0x1f442e54fb5889a 0x2e7c1b64fb78c12)) (q (w 0x3eee45888a09f73 0x26a47dec413174d 0x41c60e8aa69f7f 0x29b46cf89ca954f) (w 0x218c10a82011512 0xf2c5ed8aa50c82 0x3076550876b0ef2 0x28ec6cfc34f1f79))) (q (q (w 0x17a455089a9183a 0x307631c85cd0bce 0x2a827dec6b90f75 0x218c4f84d9f9b3e) (w 0x367c51d87790796 0x17342f385e91352 0x218c10086289f83 0x2f6c27b84f30c86)) (q (w 0x30747e083cb0ef2 0xc9c5fd848e9f87 0x1dd443183d3143e 0x3e7c58f8aa10c52) (w 0x257c4d4844b080a 0x84c1058a6d1396 0x190c0ea82150402 0x3f047e18a3b069e)))) (q (q (q (w 0x2c7e27b84f3183a 0x2fee3cc86b90f61 0x2a5258fcb1f1ea5 0x30763568a850c4e) (w 0x3d5454e8b1f14a9 0x82c10783d4963f 0x3e7e226838c9ea7 0x3efe2e685e31f7d)) (q (w 0x182c401845d1395 0x251c7df86390bea 0x2a943c687bf1196 0x1bb437b86f51eea) (w 0x28ec5508c65069e 0x1d7c3bc87750eee 0x2a643cb86ad0f62 0x272a465c4b9096e))) (q (q (w 0x182c553caa5154e 0x17d425b84b50c12 0x18543098aa69f83 0x12dc25a8fc11eea) (w 0x2a9e7d98a890bea 0xe2460e844d0be1 0x239c47188a91206 0x29b413280ff13e6)) (q (w 0xf2c1e28a1f130a 0x2a9c51d87790792 0x1e442fa8fb31512 0x3e5c0328a848be3) (w 0x2a224f9c7910d66 0x29b44f9816b1ea2 0xf2c1e28a1f130a 0x3a6a4f9c7790792)))))) (q (q (q (q (q (w 0x36c0308e5901fa 0x8144d4895f1396 0xf547a98265042e 0xd3c0ea8791143e) (w 0x257e4c28a551476 0xdb43ba84071541 0x237c544884702d6 0x1dcc07085770b2a)) (q (w 0x26144af83cf14da 0x3d5454e84b3096e 0x295451d834f0b9a 0x26a42028ba692bf) (w 0x257c1e8820b14da 0xd3c2e68f55153a 0x313a4afca551476 0x2a4450f8627179e))) (q (q (w 0x257c35986b9150a 0x18e432089f31476 0x2a5425c84b30be2 0x3d5454e8b1f1196) (w 0x8047b245f194aa 0x190c3058faa92bf 0x34e44e5895f0c82 0x218c5ed8a89154a)) (q (w 0x23946278a3b0ef2 0x23fc482890311e6 0x2a4450f862704ca 0x1eec35986b9150a) (w 0x232c54a87910be2 0x295425c84b3096a 0x12ce58f8f55153a 0x3e622f8c5631d09)))) (q (q (q (w 0x178c4d487b51b3e 0x3dbc31e46278b9a 0x29547db8aa5089a 0x3d74536876b018e) (w 0x232c2b18f569197 0x2a142d589850c4e 0x1f647aa8a9d14aa 0x27c2313c4b31ece)) (q (w 0x232e7aa8a9d0f32 0x28ec472c34f1f7d 0x1d043a287790b96 0x29547b388cb0c4e) (w 0x12cc7aa8a9d018e 0x232e2f08f668c4f 0x232c7b387cd1dd9 0x2a843ba84b30f62))) (q (q (w 0x24167aa8a9d0c4e 0x232c06385cb1ecd 0x2a8448287490e9a 0x1ec2313c4b30c4e) (w 0x99454a8797183a 0x238c45489030712 0x41c22e857f11ce 0x28ec55289cb0ef2)) (q (w 0x1e4c7e086090c16 0x3ecc2998a891eea 0x12dc25a86270bea 0x12cc7aa8a9d14aa) (w 0xf247e08a3a8aff 0x2a24465cfbd0f26 0x239455048e39f66 0x1d143ba8a3b0b96))))) (q (q (q (q (w 0x1ae43d88b350e82 0x3d5454e80c714aa 0x239635887b6818f 0x2a7452a88e3018d) (w 0x3d9c2bf8a1f1eaa 0x232c7ba40c78966 0x1e6454486270a66 0x29542bf8a1f018e)) (q (w 0x31e2598f55153a 0x15fe27788c51171 0x31e2598551018d 0xdaa259c3d310c5) (w 0x1f2c6b44627880e 0x2a140638ee29197 0x155404380ba818f 0x239e2198b7e91c7))) (q (q (w 0x1aea482c6ff0e35 0x7b4249495f8512 0x272e27385829353 0x35624f9c3b91e71) (w 0x110c1d54a55877e 0x2a462b1858694db 0x53254ac1191e11 0x1e9c1d54aa58416)) (q (w 0x2c7e7a787b2954f 0x31c5d3c3bf0f75 0x2f3c7ac8eee979f 0x161c2c4860d1a52) (w 0xefc3cd87450e8e 0x31c08e8f4d151a 0x2f3e1df879b0f6a 0xe925c3c3bf170d)))) (q (q (q (w 0x1b3c3f34c1d8eb6 0x367e13b83a69a73 0x3a6e0188039029d 0x1e9c02780511e29) (w 0x3d545e78a9c9dc7 0x2d8a4f8c9f1018e 0x123a5e7c79b077e 0x183c4064eed864e)) (q (w 0x396e3098e5a9ddf 0xeaa784c6dd0cbd 0x124a7a6c7a108f6 0x16445634f4f880e) (w 0x152c7604f51956e 0x11d46fd4ec189e6 0xb3c6348c8908eb 0x3af26fdc343066e))) (q (q (w 0x1e8c2c2858709c6 0x17a4043819a9d7b 0x1e9c3598a549ea7 0x2dd61968b7494ab) (w 0x13927aac79d0d01 0x3d5e34186850f46 0x3d9628785b709e1 0x1a22624c7a51891)) (q (w 0x94a7b3c6f50f3a 0x21241748f6f8076 0x2dfc3f387510cbe 0x7944a94f758db2) (w 0x7c46104f9783e6 0xb3c6208e709843 0x364073883c9ce3 0x5400c89209f33)))))))) (q (q (q (q (q (q (q (w 0x331a7d5c995001e 0x158c5ea4cc7818a 0xfb40ba4bd58bc2 0x3b965d78ee49f67) (w 0x1f9c17883e7059d 0x20f47b24fb78fd6 0x1f841b687df004e 0xb41564fbf86d6)) (q (w 0x158c7694037806e 0x3ecc0e54ed38f3e 0x3f0e08e85849f83 0x10e615e82c70871) (w 0x189e10f82230c4d 0x27943b6840718b6 0x189e3b6862698b7 0x27e2773c3b31dcd))) (q (q (w 0xecc6d54fc58b2a 0x1e3c26b86749b57 0x19527e3c2250442 0x87c4798fc9898a) (w 0x218c4fc4fcb844a 0x1da47e588ff1f8e 0x1a343598a0113ea 0x3b9c50883b30ef2)) (q (w 0x1e6c3bc87b7140a 0x1ab46e74ee78766 0x4742c44ee79dce 0x35566aa89869f97) (w 0x38fa7e6c59313f1 0x2e1271fc21f0442 0x76c5cc4b858256 0x16b44bc4fcf881a)))) (q (q (q (w 0x3f4e3078fc29fa3 0x3f56112821f1f91 0xa0a7ebc5a913e9 0x1d943d5467b8cf6) (w 0x1eac72e86729fb3 0x3f6e2c98a0c9cbb 0xaca7eec74501a5 0x124a7efc245005a)) (q (w 0x9ec6974fe183b6 0x155c10980b89a5f 0x3f967eb8a0c9fc7 0x3b8c0a84ee79dce) (w 0x3fa636f8b669fcf 0x1df47eb88631419 0x3f5c1e58fe49faf 0x3fae36c8f309faf))) (q (q (w 0x99e3cf860f04cd 0x1a347f6cfc713e9 0x27d43b78fd49fdf 0x23cc34686b31402) (w 0x1e5c5028fef11fe 0x3f5c4fc8b630f76 0x3d267a487aa9fe3 0x3fc45068fd71f99)) (q (w 0x3f341e58fda9f9b 0x3f447e6cfd713f2 0x179c12884d09fa3 0x2dfc36c865f0cba) (w 0x1a7c5028a010c8e 0xf244f089f50d32 0x28343be868d0f76 0x3fac5004fd79fa2))))) (q (q (q (q (w 0x27d434c869f140a 0xf244f08fd706ea 0x28343be868d0f76 0x3b1c50a4fd79fa2) (w 0x1ec43cc8fc49fb7 0x3fae7e689790efa 0x1b3c37387251c39 0x372c2218b67037e)) (q (w 0x11f43ca8f3d1862 0x30344df8a150c2e 0x282410e82231daa 0x3f44506877d044a) (w 0x21e4589887b11e6 0x3f5c4fa80650526 0x3f344bc821f0442 0xe3a10ecee713d2))) (q (q (w 0x218c4fc879301fe 0x2c4c10e89ed078a 0x27d4032829310f2 0x27a410f82230442) (w 0x3f344bc877d1dce 0x8767eb8fd1141a 0x27841e488631f89 0x25e47e88a0d043a)) (q (w 0x3ef210ec77d1f9a 0x1944fa447d8792 0x21fc6e5c2931413 0x88407f838f114a) (w 0x11f44f0821f0446 0x27a43c98feb0d1a 0x3fb4502447d9dce 0x1a3445289030d5a)))) (q (q (q (w 0x2f6c50a4e1d9fd6 0x3b561118221181a 0x27b421381ff0951 0x41c22189bf1daa) (w 0x88470e838f037e 0x27a43c9877d0446 0x11f44bc83cb1dce 0x27e43be886288fb)) (q (w 0x169c4bc447d88fa 0x8744fe847d0796 0x8747e88a0c843b 0x1de41e58862843b) (w 0x1e442fd8a0488fb 0x1de477389e90f02 0x2836356816a8bf7 0x13546c04e1d8ef2))) (q (q (w 0x303433a80fb142a 0x8845898bcd071e 0x372a79ec2250446 0x1ec43468f3d10f2) (w 0x87c1108e1d140a 0x17ec3bc8ee713d2 0x27b41e489e10f32 0x372e1e58979078a)) (q (w 0x25e46e585a713f9 0x228c3fd4dcb8796 0x3cf628e84d09c3b 0x34327e2c7530b0d) (w 0x8542564dcb9b96 0x19418c89791f9b 0x6fc7198dfd0886 0x278448388a91102)))))) (q (q (q (q (q (w 0x1eec34686b91f8e 0x27a468289f5140a 0x27e42fd87791dce 0x3b544f44d059b96) (w 0x34144f687791dce 0x1ab47f78a049a0b 0x341445289030f76 0x22c2682cdcb13f2)) (q (w 0x894111876b0ab6 0x228410e8a110f7e 0xf2c4bc80ff071e 0x17ec6828dcb13f2) (w 0x88c1108ee713d2 0x38ca10ec7791fb6 0x21fc10e868d1412 0x25e407f838f114a))) (q (q (w 0x34141e483cb13c2 0x3b9c4f482230442 0x8766e589f90bf6 0x8744fe859713e9) (w 0x1fe210ecdcb13f2 0x3f92112c7bf0bf2 0x14c47ab421d843a 0x11a42b345f98d0a)) (q (w 0x17ee29d84e48acf 0x1fe610e862713c9 0x1eda504c7430d05 0x2efa682c79b077a) (w 0xfdc2534bbf87ee 0x27d47ea8a009b97 0x110c18c8dca9c67 0x211c0df8dfd06d6)))) (q (q (q (w 0x87c11188a91102 0x1faa0dfc21d13ca 0x16444fa4dcb8bd6 0x3b9e37e8db69dab) (w 0x124a7abc5330c85 0x34ba7e3c82108a2 0x1ab458f4d2f8f4a 0x3f463568ec6963f)) (q (w 0x316a220c6ad0881 0x2e9c4bc4c5b843a 0x27f422585a713d2 0x2044311860f137e) (w 0x27e43cc8c5b0886 0x1dd450887411daa 0x110c1c489e898b7 0x1eec40880fb072e))) (q (q (w 0x1e64110860f1b32 0x1d143a08ed513f2 0x25e459289be9faf 0x20a462d81f103ca) (w 0x224c5898fd713fa 0x27e410e89e50c4e 0x1dd450887451daa 0x3f547c887f8937f)) (q (w 0x28043af868d13ea 0x1fe63ba8a110eee 0x1a7c7ea49bf937e 0x278462dc9f513fb) (w 0x30fc4f487bb077a 0x224c44c8b1311ee 0x28043af82210c4e 0x1fe410e89e50eee))))) (q (q (q (q (w 0x1dd450889bf142a 0x3b545fd89f88c4f 0x1acc71947f98c4e 0x226447b87b10d1a) (w 0x189c76a89f90f32 0x26fe10e89e50ee6 0x220461d848d1bf9 0x27f43c888fb1152)) (q (w 0x27a450089f5140a 0xefc34686b30d5a 0x329c4bc88630f62 0x88c11089bf06d6) (w 0x3b544fc8799043e 0x1fe44f087730c4e 0x1eea110c21d13ca 0x27b4111c6b9079e))) (q (q (w 0x316c500448d8442 0x226447b87b10eee 0xf444f4897918fe 0x1e6410f87bb0772) (w 0x8844f68ed513f2 0x27943b9848d13c2 0x38fc4bc421f843a 0x1a3411089ed07a2)) (q (w 0x27d44fe88fb1102 0x1acc500848d13c2 0x8744f28773043e 0x6fe3c881be8c4f) (w 0x1fe610e8ca713c9 0x26fe3a28747130d 0x27a43fc897910c6 0x23ec4238627037e)))) (q (q (q (w 0x28044fa8a0513fa 0x87c34686b30d5a 0x27e410e89e50ee6 0x278411089ed1daa) (w 0xf445b141bf891a 0xf340388152843b 0x6fe0df8fe4843f 0x351a110c7f70f55)) (q (w 0xec268448d8aae 0x1b7c2a887228c4f 0x25e62f38d788ff3 0x278610985570c81) (w 0x31424f2c42d1749 0xfdc25749e9876e 0x26124fac31913db 0x1dd45b3498593e2))) (q (q (w 0x27e61d98db293e3 0x2c7a4fec79516c5 0x1e5c7964a018f3a 0x28463ce8dec940b) (w 0x2d9250ac77f185d 0x1e544084b1f8f32 0x2d9e3bd8e7e96cb 0x3d2a617c7791ed1)) (q (w 0x1e9c5c24c5b8f2e 0x31fe1068f52970b 0x2a4a653c6bf1ec9 0x20747234a938f26) (w 0x36ce3d38f149af3 0x3b026f6c0111e35 0x206c1124dfd89fe 0x38ce2a58f00844b))))))) (q (q (q (q (q (q (w 0x3dd271fc73f1c89 0x1d9c5e34e458eee 0x33b63c18cec978f 0x26aa5e2c7871789) (w 0x1e0c51049ab8ee2 0x2ece3d28bb29443 0x3212723c77d1d05 0x1a4c73d4c858ed2)) (q (w 0x30d61698c349cf7 0x3d1a6cbc3b31b2d 0x208c3164e7f9ba2 0x1e4004807a8c5b) (w 0x1a143a5868880f3 0x1a163498e7680f7 0x3912112c78b0449 0x1da461a46898d66))) (q (q (w 0x39163cf8e5e986b 0x39fa6cbc79b1b2d 0x1a7456c4e5f8766 0x1dc432a4e778d2e) (w 0x239a73fc645046e 0x30b44c448e78bd6 0x38d444e4c2d9a3a 0xdac17d83e1017e)) (q (w 0x30ec1c7829106de 0xd3c4548881108e 0xbee0df82650f22 0xbec14882d506d5) (w 0x9941a78881108e 0xc0c394829085ab 0x9943c886931c6e 0x2fc41c42fb8d0a)))) (q (q (q (w 0x19541c780291c6a 0x2e7c4798b1306de 0xd3c3b8887b10f2 0x1e443228387018e) (w 0x6fc1328693046e 0xb5400f836e8607 0xe1c063834f108e 0x1f042af873c85ab)) (q (w 0x8c28686d71072 0x23ec32a865119e2 0xa4c148804305aa 0x222c41b890d0606) (w 0x14b41c380c70ee2 0x1e4413286930cea 0x8dc1a782fb0c8a 0x1b5e0df86850d82))) (q (q (w 0x22ac3e189230e79 0x1cf2286c1bf0a1a 0x1b5c28687c90aba 0x23ec32a865105b2) (w 0xe1c063877105aa 0xa4434286c10a5a 0x1a4c33a82930086 0x1436322879104ca)) (q (w 0x68c00581fb02ed 0x68601a82570342 0x17963e685e51735 0x29c2394c5ab14e1) (w 0x164453947c98b46 0x29c42d5898308fa 0x22ae28d8626913b 0x33ec491c65d0cbe))))) (q (q (q (q (w 0x248c7744b9b8db2 0x1b643ba87490e96 0x248e3ba86b30f62 0x1952678c6b91a09) (w 0x33ee3b8836f1f22 0xf861f083e30715 0x392a1f1cc810ce5 0x10c43f64c8195ba)) (q (w 0x183c4f04e378dc2 0x46c08889089c97 0x161c29c8ba89213 0x2407c4ba98b12) (w 0x158c2c64e838022 0x7d40ba4ec18f3e 0xe3a76ac1d103a6 0x3c42780c10306ae))) (q (q (w 0x3ac0a64f1181e6 0x1e1c5354f158222 0x1db43164f1b8f06 0x24ca316c34f080e) (w 0x25b400a800f0032 0x3d1e7ab863c9e5b 0x16323f7c5eb0fdd 0x10a27a5c79f0c1e)) (q (w 0x11c0854f5388de 0x16127abc38d0716 0x16127b2c05900ba 0x1eaa7b4c04d00a2) (w 0x1e0c5858b3d967a 0x18440908ebc9eeb 0xe227eac0170016 0x3a7ebc45d020e)))) (q (q (q (w 0x2527edc5530a9a 0x6fc6804095837e 0x25e0df80969a03 0x34aa6bdc1bf1af5) (w 0x6fc5374d2b837e 0x9860df826094df 0x1a416c1bf1059 0x6fc4184007837e)) (q (w 0x20f60df883c9063 0x20e2419c1bf1065 0x6fc4454839837e 0x22360df888c9117) (w 0x20da443c1bf110d 0x6fc4274837837e 0xaee0df82ba909f 0x399a42bc1bf10ad))) (q (q (w 0x6fc1954e67837e 0x3efe0df8fbe8657 0x18920dfc1bf1f31 0x11447d24f998b76) (w 0x32963978ca49f4b 0x29827f2c5a31569 0x3fae68287b70f2e 0x3fb607480ef153d)) (q (w 0x1c9c65281e518b9 0x114441185fd0ffa 0x20e443b826c9fdf 0x3fc62d28fe490ef) (w 0x1160d580450359 0x222a7f9c1bf02ba 0xf4c7904ff59072 0x248c55e4ff79816)))))) (q (q (q (q (q (w 0x6aa491cc0f1fee 0xa52060c0bf0182 0x193a0d5c23f0d46 0xbf40d582370d4a) (w 0x248a0d5c2b90de2 0x6ba327c23b0462 0xc0418281ab0082 0x217443888c10576)) (q (w 0x116360804502ba 0x213418080670355 0x20c444388731216 0x193c02288331072) (w 0x1b042fe85090a92 0x217c7f940458f52 0x18bc295804509e2 0x163c2b8857301ca))) (q (q (w 0x1c9c3608c010b46 0x1f1c07080270e62 0x1ffc584833f0ffa 0x79443380c11046) (w 0x3844c284510bfa 0x22f4479887d11da 0x124c45a88b71172 0x3fbc228882303ca)) (q (w 0x32940f28ccb1fe2 0x208c2fe87fd0e4e 0x16cc4cb404588a2 0x317407089808183) (w 0x1d0c6828feb07a6 0x57641186b1140a 0x5740d5c5a3155d 0x1e243c1878d1fca)))) (q (q (q (w 0x1ffc37680450e4a 0x208c0f285fd194a 0x8dc512415d88a2 0x168c55641af957a) (w 0x3cec60782370577 0x3f940ae8ccb0356 0x11439287890f06 0x11443ff8ca50dda)) (q (w 0x1160f285fd1046 0x252a0aec7070e39 0x208c22880451cde 0x20b4425404583ca) (w 0x8fc41c8872860b 0x14263ca8c28867f 0x6400780151255 0x20f4278452b95a2))) (q (q (w 0x15ce20c8d268a93 0x19ca2d9c5931315 0x18be5e6838f0e72 0x30ea327c6131f55) (w 0x9a4378845b1c3a 0x1e9c09185868d47 0x8dc1b746a58aca 0x20f67738cac8e4b)) (q (w 0x212e15a802f055d 0x288a426c75517c9 0x1e14575485d8b56 0x854321485f8f06) (w 0x21ce1148c7c90e3 0x52a45ec3b11b21 0x1612460c11b1ed2 0xcfa476cebd09ce))))) (q (q (q (q (w 0xcfe1b5836d004e 0x1bc19980830161 0xaf416384369217 0x2f961d78c789247) (w 0x32e263ec2fd0de5 0x2c5c5cf85df01ca 0x3cc1d88d8e9973 0x38765d788169a4f)) (q (w 0x3df2048c2f30121 0x2aa2737c773080a 0x3fae2c98ee78b52 0x367a7f7c5a91565) (w 0x12746964d9f8f4a 0x3fde1a28a2e9fe7 0x2acc7f985a915dd 0x1b343bd87e89fe7))) (q (q (w 0x11a457b4ff98d8e 0x16bc5594ffb94ca 0x1a0c02e86809ffb 0x121e6b284869fff) (w 0x3d02800c11d074d 0x1ed43a7837d054a 0x121c16187790f76 0xa9624e84a10932)) (q (w 0xa94243cfef15dd 0x54408d8868854b 0x229443f829500be 0x1e141a782650716) (w 0x16745614f418d2e 0x46455981511dc6 0x3fdc2218f4114ca 0x2b94250849d0632)))) (q (q (q (w 0x3d061528a4b1fe6 0xd845e8898710d1 0x3140a94987821e 0xa5402f900382a2) (w 0x99461d88a510fe 0xa0c34b898714ca 0x3d044598345145e 0x110c16483190f0a)) (q (w 0x3fcc57284a1093a 0xa524c3c2a51496 0x99461d889f913e 0xc6402f82ab145e) (w 0xe327a0c7910d1a 0x1e441a78265113e 0x40162c88ab2913f 0x22cc08d90079586))) (q (q (w 0x110c7a081512006 0x292c7f98ae50942 0x261c57787bb054a 0x4644595009893a) (w 0xaac141500b821e 0x402c0a883a7009e 0x29943cd87b50e8e 0x261c57787bb2012)) (q (w 0x3fcc250849d0592 0x40262c98aee930f 0x261c48c811d200d 0x1fa2805c49d0942) (w 0x3e0c579500d8eea 0x2b744db8ff90ee6 0x54c11b80d501de 0xc643468f410522)))))))))) (q (q (q (q (q (w 0x21fc4508b9f04ca 0x1e441a7838d114a 0x19827a0c91901f6 0x8dc0a98add0072) (w 0x227c148805f045e 0x3d043dd8aef0d2e 0x9941c688a510fe 0xd3c3c88345145e)) (q (w 0x246407d900b14ca 0x110c3638319130e 0x2b9424c84a1093a 0xa961528a4b1fe6) (w 0xd3c1328c1706dd 0x227e1328c3a8943 0x261e13280fd0711 0x3eaa60bc0611d51))) (q (q (w 0x140c1528ea98b5a 0x3fea7a0c4f909fe 0x40327c1c7910f12 0xdf27fdc6c70d9a) (w 0xd345258c2f04ae 0x21e4589838b113e 0x28bc1618265052a 0x402e2628e7e985f)) (q (w 0x8dc14b887b11e6 0x3a045258ab3201b 0x110c1618c2f14ca 0x28bc030864b1f06) (w 0x2c242ff8d2a985f 0x1f6c2648e818ff6 0x276439a835105ba 0xda473f865115ee)))) (q (q (q (w 0x2c9c23484671932 0x21e45328b9f11e6 0x38414b84a110f6 0x30bc3bc8a4b046e) (w 0xd147968a2f00c2 0x110c54c83190692 0x140c1528fab093a 0x19147c184f909fe)) (q (w 0x2bcc3b48ff315ca 0x12647a08aef1ff6 0xa943498ff6854b 0x2b72152cff315ca) (w 0x3d0457782a51e3e 0x3b247b742a5893a 0x1ddc35988490cbe 0x126636586c70586))) (q (q (w 0x299224ec5af15dd 0x1f6e12e82650746 0x22ca24cc499090d 0x22ce80181510236) (w 0x2b7254cc3650eb9 0x1e5440744998932 0x21a264ccaf7185f 0x30bc577880f0f3e)) (q (w 0x21a636686c9054a 0x2994132845d0711 0x3ec08b811d13b2 0x3b261328294985f) (w 0x1f6e3d383590fb5 0x292c3ed8ec914c9 0x1a4c14b8295046e 0x3b2660b8a2e8fb7))))) (q (q (w 0x299452582370941 0x22cc08e80d501e6 0x265410a815102a6 0x1a4c18c805f1d92) (w 0x128624c8763145e 0x354525823706d1 0x12a40a683f71a3e 0x3aa41648215185e)) (q (w 0x2c4c49687ab1032 0x21ec43c887f173e 0x169456884a10fb6 0x28bc34982a50632) (w 0x39ac4348af70f12 0x1d8c27c84ff0a06 0x4a18932 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(26,125355601207437),(27,6789194545579406041221),(34,4685909879624235917343),(60,92369178460297),(61,1071984270166769830),(69,4462669916623847844076646281920645),(70,68009641365164960433545370),(72,1067465272343003277),(74,389300641935207681905832873525591345864708),(75,38365811920806453636391324482660539411576364630033),(84,4503205020737253030085446568378502),(96,136349643374689),(97,129660319644891343849947155),(99,1491011),(103,123709823754400),(174,628944875140655635248625090734),(179,9224371956933029240979),(181,136905574121687),(196,9076766473646993891463),(197,999917328669024391),(203,66800826099900788803485832),(208,310374907631947240924395466014091417723028),(213,15435874401),(215,8412679160296561352741),(219,62871189992352237745176712),(220,67405731727066671241920652),(223,1842008535035191302),(270,1139547611432755353),(271,7121204408760111628421),(272,930969297402022285573303894079),(273,16711688361),(274,14093884498193632993367),(287,10773348923201055662084),(297,810742502202318980),(298,1026919682631073957),(299,1026915284316102788),(300,1026919682362613892),(301,1026919682631049348),(304,2150190453584585897409895756611588),(307,1148557008301646014),(310,10847144907794660253702),(319,819750800968704134),(320,1035927981531660455),(321,1035923583082487942),(322,1035927981128999046),(323,1035927981531652230),(338,129205569839281),(349,15301640289),(362,4828598639107266825844091419660092787478790153),(371,5132029054578151165235470724776096),(381,886396201694677381888801579044),(385,1002839641639843438053548269609),(386,1193490186344906756),(405,32038895664264827462058000),(409,8633945523490613641361),(415,419247151880939454853230208444748456411142),(434,837769598330101906),(436,1387141674136010772),(441,136905774579798),(445,846777897163456660),(450,76471679362599595298521236),(452,1396149973036613654),(456,819740900598718518),(457,21103725755664602793293956060455157782),(464,855785096552431766),(468,828761848849604741),(470,9408839382824302059682),(480,1139516820744904864),(496,11437512783995016241190),(497,7261870196599025378302320429162534),(498,130870721258093759498174490),(504,9076897086833086128283),(505,1013431975707672733),(522,1040457422433992870),(524,8633945525139679756445),(532,9408965512753745215647),(540,1135012671898681519),(541,1135012671898681500),(544,140204444541154),(560,8633945526239057166495),(561,9408893426020367302818),(565,108203214782563847118823494),(570,77078245219249011094184093),(574,136903627546777),(577,1144019871287656606),(579,2031851),(582,1013428124397068433),(588,129205569650788),(590,136355213221961),(592,581890155924124183686525280342),(600,136905574113509),(601,1121530462063632537),(605,887298196832829572),(606,896305396087570564),(607,950348591616016516),(608,124804368744580),(611,15301386245),(615,15302492357),(616,13691822212),(617,15302434948),(622,12027664488512367419398),(624,999917328669073543),(626,117661570228358),(627,126457663250566),(632,15053020595190753755202),(634,923326993851793540),(637,932334193106534532),(640,986377388634980484),(642,119860593524899),(644,1148557009912447198),(646,59488956659663841706005026728650768388),(661,1008926177124515936),(662,13208332683068297371689),(676,262470492037476332790507159556),(691,9408708773487305892000),(692,119861130453138),(697,579423947584183263095891968157),(703,97020134307169429919137800),(706,122060220711062),(709,10330469431197724491784),(729,117657945710616),(749,316950433490362739825284775965),(754,139102919237789),(760,1108007568822427783),(763,1130538760830238870),(764,71939646596776409890603142),(765,131406002446470),(787,13691822245),(790,38388006895667805359087654),(791,8377402724799867251619418779992086),(799,1013431976714305681),(804,15436906723),(807,77077323039688356548247576),(809,107598714970261185723138084),(813,9335174023510947725493),(816,1062977070777794724),(819,28318010464902690997973752619012672195767316824068),(824,108207678930658481849253958),(828,131407277514886),(829,347129557360504849477013721457180139643014),(834,13208364209366676987945),(836,9335174023513095176360),(849,316951037953367150220173287471),(850,122060220588179),(874,1639370194458083372),(875,886396201694690895436865437737),(885,1135037413527748780),(889,1648378493358686254),(899,1144045712428351662),(914,93091568209844249846685716),(916,12885426201),(926,130568490055422470280331314),(988,1121531562716225717),(989,16712007864),(994,122060219670551),(996,12885696576),(1002,74357940935341591244529842),(1003,1144052860663316666),(1014,139104060407996),(1015,76473782561670216627486877),(1016,1387141674270367769),(1020,1139538264174731440),(1023,14093889002892771967038),(1024,316951037510537185169835950112),(1033,140203706269886),(1034,138553766936645),(1046,1751936540138848260),(1047,139104932921559),(1048,1769950938648330244),(1049,1787965337157812228),(1050,10957658747848140128288),(1051,1751958533056086060),(1052,1823994134176776196),(1053,3318039),(1054,631425893670486598187381924002),(1055,7748447747163028619411),(1056,1032480683002443303965184925716),(1057,2596440602764017399259205999001622),(1058,3514653),(1059,3547445),(1060,9187541525778134745284),(1061,8560118009301034123397),(1062,139104060407987),(1063,1769972931565568044),(1064,118477903297335521668382726),(1065,3252503),(1067,262470492037476332793191841836),(1068,3514649),(1069,3547417),(1070,11274616857),(1071,139653412757623),(1072,1148552611127369911),(1073,136905573982392),(1074,3547421),(1075,3383583),(1076,140203504705713),(1077,3514655),(1078,3547423),(1080,1013430876397641881),(1081,8634116660276118233255),(1083,252559716987521837668862312452),(1086,3449129),(1087,3481897),(1088,3547433),(1089,124826092160020613624643610),(1090,126035017979635242799349786),(1091,1783483730447679532),(1092,129359563983575473029791770),(1093,1819512527466643500),(1094,1842030525603495980),(1095,11437553347727743967270),(1098,9076653869361651695667),(1099,3449141),(1102,136902084042816),(1103,93696104915640006664953897),(1105,3137847),(1108,3547447),(1109,14832672933),(1110,14499618272979467206722),(1111,14942340130748496445506),(1112,126035018231867610875183154),(1118,9076622342514455814294),(1119,3547457),(1120,8191322730618124664967),(1122,3449161),(1123,3481929),(1124,3514697),(1125,140204712960188),(1126,756685010740740136),(1127,14610298737421724516418),(1128,1026900988382969956),(1129,729663412976517192),(1131,3416405),(1132,14056941452306491670548),(1133,15643401961846073491485),(1134,3514709),(1136,8302039248048467902494),(1137,7563957791726800871560),(1138,9187586568371612090537),(1139,1139536614907093149),(1140,12950091770787864870978),(1141,864771401797632064),(1142,67103316016394208050987140),(1143,1134987379439861884),(1145,3416421),(1146,3449189),(1147,3481957),(1150,31133566412661804285370376),(1152,3449191),(1153,3481959),(1154,1062977069301235887),(1156,9371914347487110922366),(1157,38883833842328280688153713251624009861),(1162,963850593599782998),(1163,1837529677708247086),(1164,828750302635278469),(1165,124826092412252981700476978),(1166,819735405523927094),(1167,1035908187637710950),(1168,684627416702812184),(1169,864795044384989340),(1172,3121529),(1173,1008886589873487968),(1176,810728206269186100),(1177,657604719426961424),(1179,7674624745369370738828),(1180,1121499673590669445),(1182,129359785628248726321930260),(1184,3137845),(1185,80273342496840),(1188,16712106215),(1194,14093884498192089227295),(1199,1117020816129425449),(1200,38388006850631808615448607),(1212,1139534414541717664),(1218,548888),(1219,93695551328666361425813529),(1236,96718788372538105765789725),(1237,881506399244266231986032812052),(1247,74055192922045030581207193),(1253,74357424408490929508958342),(1254,711649014467035166),(1264,123709957546129),(1266,139101979811997),(1268,70729281714916061596590233),(1270,869295894964731965),(1271,2596448046424512667958534423838752),(1272,1148557009912430780),(1273,1121531562514981047),(1274,869295893890179121),(1276,1121500773102297223),(1278,140204713124024),(1280,140204444541112),(1282,9187550532977523703905),(1284,9076901597031260020902),(1285,126034354072493372836585513),(1286,136905574113495),(1288,1148544913740587177),(1290,8449437548707872874653),(1296,314473344264642967556124311583),(1310,1134992872366907445),(1322,1121522215726538905),(1323,125352446599209),(1334,9076622340864584368191),(1335,419247152002633912475140212974033521770502),(1347,604183654732200676539210301577),(1349,1117012568181407864),(1351,9150409303414520447096),(1352,1108007568822427798),(1353,11437373174605322534943),(1354,74355727132375417971966087),(1355,8560329705973257527462),(1356,5071211541165059883753948109504658),(1357,1071984270032773325),(1359,1116972980930379896),(1361,9408893443614701092999),(1362,8301863581822666064020),(1363,7932955736241568268438),(1407,96718788228420168440864797),(1408,123159664599136),(1409,15034138745),(1410,9076653869361651949718),(1411,6936804533563372576901),(1412,115457138711705835902058558),(1413,115457138711705834291126303),(1414,6383316631413488566420),(1415,9002880402216092672153),(1416,1148536116574019782),(1417,3383607),(1418,11474446839726003904543),(1419,3416445),(1420,140203706269907),(1421,544759509646406076895413289100),(1422,11437512784544503603222),(1423,9187491976835109216406),(1424,1148557009912430812),(1425,1148539965200285846),(1426,1148536116573626521),(1427,3383679),(1428,3137917),(1429,2596462903820604222816333502840863),(1430,56826191963905616159858828),(1431,689133764974657566),(1432,93091568025196665124397081),(1433,833250051756654632),(1434,1121531562716209321),(1435,134702322122872),(1436,1139546511787262172),(1437,8301863582922177691784),(1438,14130782487742193238120),(1439,1148557009576755388),(1440,14093884498192558989367),(1441,3121473),(1442,869283249036984350),(1443,1121530459982905416),(1444,53199193175658590463164552),(1445,455608181404255965171851526174),(1446,833250051756556328),(1447,115457101795697489711996990),(1448,8301750989632757203080),(1449,2548021),(1450,9408668240540568117398),(1451,19275672069133640936976286897315938316),(1452,1139548161053663293),(1453,2629941),(1454,11400380605617169367072),(1455,160950945671151468505186172948),(1456,833231906056503320),(1457,139104933036216),(1458,1148555360644874430),(1459,139103590383803),(1460,115457138711704185023766583),(1461,3137857),(1462,12544330956260445290516),(1463,2629943),(1464,6825997952935096811548),(1465,9113790554088039424148),(1466,8633945523490613698722),(1467,869298094524932256),(1468,869298094524981415),(1469,11363739315200122454036),(1470,136905640345652),(1471,139103590645948),(1472,1098979472201924680),(1473,139104663568436),(1474,7932928714643804070023),(1475,136905573720217),(1476,134698228056116),(1477,9002857885867424587923),(1478,869299194305118377),(1479,6936804533563641110676),(1480,9076626847213796114495),(1481,1108020212937572502),(1482,3088693),(1483,631420148985217471730276384918),(1484,2596448046424512667958534558154784),(1485,76473745668179870453874872),(1486,1053947328648847525),(1487,3416373),(1488,139102986592444),(1489,139102986543292),(1490,139101979771037),(1491,136904768413849),(1492,628947897159989213744088703126),(1493,9334881264245931221140),(1494,7010591510958125162646),(1495,9408893424920318804130),(1496,14130782456952109006880),(1497,576949881706115761722038304918),(1498,1134990675491397656),(1499,6641553030194527731764),(1500,7895931627206777421888),(1501,725165861937872960),(1502,725165861937872926),(1503,139102985756733),(1504,3449209),(1505,3088705),(1506,2596448045819606860650316225044509),(1507,2596448046424069770453782051946525),(1508,2474746160557239841457292339200020),(1509,1013428126947205270),(1510,3383655),(1511,139104932520089),(1512,950360688727212182),(1513,107900983300638041969311782),(1514,1139534415481462938),(1515,139103322226893),(1516,9408668240540568174742),(1517,140204444647608),(1518,1148541613997547673),(1519,8264974595073636040744),(1520,1139548159779184797),(1521,8634089650774794084512),(1522,9002857885317668872356),(1523,1148553161353183422),(1524,36572293687334791498874900),(1525,7932928714643804045462),(1526,968375085894385718),(1527,9334921797191997825177),(1528,316951035850177090650282180640),(1529,3121461),(1530,579414275993158909172884177041),(1531,93394242494730004807254076),(1532,2596457951153752716569418014162964),(1533,136905573982377),(1534,93696437024583479422345241),(1535,14362091606),(1536,16912449633),(1537,12080390196),(1538,2576175539735826751410799137669158),(1539,1121498015665127448),(1540,12214607926),(1541,10201341976),(1542,11437553318590417354790),(1543,11275083816),(1544,314474553190408538990710325280),(1545,1121523314164293729),(1546,2531625),(1547,8670839006681102491657),(1548,6789122481387425824901),(1549,2109531549725444853037173026586632),(1550,9076748448252428738710),(1551,2596457951153752716569418014277668),(1552,711652310518341665),(1553,13540387581146570522690),(1554,274854729019115366590001463342),(1555,96718788507663686974177311),(1556,1148557009711120606),(1557,316951037953259041289128001574),(1558,83572547723273),(1560,9335106447525834768546),(1561,11363716799950899028004),(1562,940942028977764200924332826669),(1563,1121496924677243028),(1564,1139531116677685405),(1565,11437512784544503603238),(1566,62871706505693199774892168),(1567,11437553318590417379366),(1568,9335106447525364908189),(1569,1148554809681100897),(1570,5152281742740121736583994464714894),(1571,345767763502031222306502102209136212230292),(1572,75566866777478066511241399),(1573,89464348029142593159110694),(1574,76473634987712128990462130),(1575,107598124629397786098835497),(1576,70729281719431206230294685),(1577,9187523510829668032647),(1578,125357211033664),(1579,869299193499615293),(1580,314474552304843223513463832608),(1581,9224493560170953719986),(1582,2596435651003860257737006890876948),(1583,8781695134059420057773),(1584,130857454665901),(1585,17046683673),(1586,76171108339870595209101516),(1587,833265998501306502),(1588,1148555905367113890),(1589,2596457951153752788629761435336736),(1590,98966515687445),(1591,76171108339870595208839340),(1592,67102393593621030745907350),(1593,125356405727284),(1594,125356539945014),(1595,940873120095352198416701169733),(1596,9002857885867559002276),(1597,129204898652212),(1598,1648378493358686257),(1599,8301958157414907936913),(1600,1026940575633997924),(1601,1040423327975784488),(1602,7708197101385844351988185782845500),(1603,8633945525140149616802),(1604,8633927506343123763357),(1605,9335151507164830122148),(1606,1026924631305814181),(1607,85766739009557),(1608,2924841),(1609,21270224098195474827458447551657934879),(1610,9002839869819446468756),(1611,11400659830442998251558),(1612,9224493564019646906494),(1613,66497856775238581375606917),(1614,1121499673590669476),(1615,1121500773102297238),(1616,9335097462319832473764),(1617,8523224525002509566087),(1618,14093889002891697963059),(1619,15053034108739421585474),(1620,579423947990079194407487381654),(1621,11437373174605322436639),(1622,1148557009711120574),(1623,11437512780696078565398),(1624,89464237222577360865640456),(1625,1108003719927218271),(1626,62870636653085369849487502),(1627,114852675792886372512530483),(1628,126035239624321690231021597),(1629,63475173286816934754680979),(1630,62870046267194771252543621),(1631,4990042272347147856988088550359193),(1632,136904768299161),(1633,17046896766),(1634,11437661434118532382758),(1635,8191075032088595030158),(1636,93696104744499372399837215),(1637,2596435651003860257737006890909728),(1638,7674552683927042113669),(1639,9298023808193998979227),(1640,113260906021007),(1641,67101286662874168734933134),(1642,96718788228420167501348881),(1643,1121531562716209305),(1644,5111771392894879038909064716451988),(1645,15033171993),(1646,117659825012788),(1647,287228385649131817761157406740),(1648,1445689568937689110),(1649,316932297389270077608584019990),(1650,15033630816),(1651,73753035317191154129739940),(1652,9003056068993060806820),(1653,8302025743298712887456),(1654,314473344264642967556929617951),(1655,9187334333253817720985),(1656,136905573720233),(1657,130857454641328),(1658,113260906135695),(1659,963859941059395735),(1660,579414276066945884368210755729),(1661,257522057164172478927826354196),(1662,76473192036147686804832416),(1663,62870636662092569238446216),(1664,2150128559605231334346751075393563),(1665,3137895),(1666,1121530463204597929),(1667,1144019871287582878),(1668,1121523316177813670),(1669,963857191877664901),(1670,136903627571381),(1671,3121509),(1672,9076811512392852299974),(1673,1108009218089869510),(1674,118210789040275),(1675,5172593863207279797479064707793044),(1676,1062976519612530855),(1677,9408965501208202059959),(1678,79167588868105),(1680,70729281737446155904893088),(1681,869295895300382880),(1682,73752887558569537844977832),(1683,8449433044008532385925),(1684,9076694401758298259591),(1685,314470321470415540720478142508),(1686,16711999672),(1687,8781695141208258961583),(1688,1035926876180766772),(1689,569516195697485668369336287366),(1690,6789154008234084974727),(1691,73751264213560904599675013),(1692,1139548161054572653),(1693,7707625167042290613445144036737044),(1694,37783433323419794349195284),(1695,2535603289261842429467073706270749),(1696,1121524412534521910),(1697,70729281737446154495590559),(1698,123709957988512),(1699,1013428127618302111),(1700,968375087236669593),(1701,123709488226464),(1702,1013424279126278301),(1703,123708816752797),(1704,1013430327111319709),(1705,2535603289261842402432283144724521),(1706,576945045818252768327840891033),(1707,9076626847213795205143),(1708,1121531562716602552),(1709,136904701681848),(1710,6936804533563037032601),(1711,7121298997547902492832),(1712,8523251547150365376687),(1713,75564874335441879278280861),(1714,846777897163235461),(1715,126451958226985),(1716,139105000005820),(1717,9224471044921998409852),(1718,9076843046387410083975),(1719,1148553160883462334),(1720,9408911461310067622054),(1721,1022420481855627428),(1722,140204511650014),(1723,1022418282630906004),(1724,11806488233050628382752),(1725,3166850113202627131669033295454382120826470417),(1726,1013430327111630998),(1727,8707800057628622971040),(1728,1148541614467629206),(1729,67102393539577835217404049),(1730,9371810785588952809630),(1731,5172633476381584306014609172873350),(1732,314474553190408551085539557407),(1733,114852675792889672658026525),(1734,9298023808193663434908),(1735,8449437547608159715461),(1736,9076626847213997645974),(1737,108203214782563847118823462),(1738,8523251547150365401238),(1739,5152348602382944499075917903282326),(1740,1148541614467727510),(1741,963870386419851397),(1742,74357940935336641697374386),(1743,8523224525002509721750),(1744,631420148985217473379543826582),(1745,8301827554674377588872),(1746,13208332683068834390054),(1747,114852638899398225093468220),(1748,77078097870502242115002530),(1749,16711606453),(1750,6494006103054195196039),(1751,579423947584183263095757750431),(1752,85772108734599),(1753,7932991765588678590617),(1754,123709823385695),(1755,9335106449725394895010),(1756,1135011022027219100),(1757,9076870068535266418886),(1758,123705796321373),(1759,115457138711705835902189630),(1760,9408947485158747242658),(1761,1134992872836702269),(1762,631425893670432554441829171358),(1763,1148518522441425049),(1764,9261364533069014925476),(1765,9335178535359395365021),(1766,7896021713497137275014),(1767,136904768413877),(1768,136902151168181),(1769,139653278580805),(1770,1144014365272825887),(1771,73751264213560905203613829),(1772,1144039658134380649),(1773,1026907584580100126),(1774,1026920778719633462),(1775,810733703222796349),(1776,123709958095055),(1777,140202833838287),(1778,819741998432395327),(1779,125356406153333),(1780,1135032458745421929),(1781,6752319063033396625460),(1782,1121522765482082451),(1783,9408708773486836179104),(1784,40877493286893093070546677368456577159),(1785,4361173682034490242070852326752391),(1786,7047444454062500708488),(1787,9002857885867424759941),(1788,4624934140076169162931527503552660),(1789,631420148874509976893289373841),(1790,9408974512256620175567),(1791,7932901679850289528979),(1792,968373436358566035),(1793,11437512784544503349267),(1794,1148557008100319422),(1795,77078171589914098054824056),(1796,1139544860908814523),(1797,1026918033095172228),(1798,139104933036264),(1799,886400735277397602011667947561),(1800,981897982156210240),(1801,11437535333329435811878),(1802,1144034165945630846),(1803,435807185773826451725500874887),(1804,7932969250889076744342),(1805,945824880326280696910781571103),(1806,5172633493308538258687149508755618),(1807,93696104730988573517668377),(1808,2393557084698662332589892580884502),(1809,14020660473501886275644),(1810,968387732626989206),(1811,9408965508355497582782),(1812,115457138711704186634248239),(1813,13134604256868827963428),(1814,1139542110049312935),(1815,108203214755541697383784486),(1816,93696104699460627078701094),(1817,8634089656273023074441),(1818,108203214755541699262603271),(1819,139102986346669),(1820,11437841578103627202598),(1821,1148545463832150192),(1822,107598678076773038438522948),(1823,76473671809121789301661864),(1824,9335043396581295685780),(1825,140203236507838),(1826,631425893227710709316847943839),(1827,76473782516606729610182818),(1828,89464347758918367367462917),(1829,1148541614467260561),(1830,1148555359436914878),(1831,74356870862035935812698271),(1832,118207567093831),(1833,1144020420103487504),(1834,13134604256868827963460),(1835,115457138711701987074228283),(1836,93696104699460626340372505),(1837,1148557009711014095),(1838,2596448046424512695001575550894118),(1839,5152348602384162128301071193669767),(1840,7637744768021773295756),(1841,1040449725315408017),(1842,269902968788186869195566759980),(1843,14905446628855839596585),(1844,9076843046387410460847),(1845,981902380337037398),(1846,2596405940442917354560615908376584),(1847,1387144422915194909),(1848,5132053815798301307210009802981533),(1849,9150553435095270621214),(1850,124826313813702166018711574),(1851,1035953266741813289),(1852,77078097852481246535712930),(1853,287233222680611878381157646344),(1854,124826313813717562738589758),(1855,107598235332395619655786537),(1856,34894779011852227190011069044398328064087014342687),(1857,98966516703367),(1858,1108007568553951367),(1859,136903627563189),(1860,1013431976714297501),(1861,2941239),(1862,13245293703768039637030),(1863,115457138711704186097483831),(1864,1004420922859913246),(1865,14094388903002306756670),(1866,73753035317191154062360708),(1867,139101979713693),(1868,15827450544176243048456),(1869,887310291930628229),(1870,9408807852679108141215),(1871,1053948428160475298),(1872,1098981675520925859),(1873,9261364504478491115668),(1874,609136625549340423124380074134),(1875,869298094524858513),(1877,108202698242201285109932073),(1878,40546078726349731936860903593536077972),(1879,7674633752568625479820),(1880,96718788228421267012976657),(1881,14056995480657136582688),(1882,609136625549358428175966994566),(1883,21269757558192729165186067342448394248),(1884,1396198901773951014),(1885,93699942342885263777652774),(1886,8523395679379461947524),(1887,115457138711705835902189662),(1888,9408839397120100843670),(1889,66498484090639526938181777),(1890,7674633752569565028492),(1891,140204444647656),(1893,93696104744499372198453273),(1894,11437445232199360462895),(1895,93696104915636158038458375),(1896,7674638256168252850309),(1897,140202431144134),(1898,4503234731298638596562915014361230),(1899,940873120095352198417774813237),(1900,131407076188294),(1901,14966907031),(1902,981886983952621719),(1903,1144052860663316671),(1904,549707643026093256057979797638),(1905,7932928714642126086279),(1906,77078356124919273377595554),(1907,14362288214),(1908,139105000005852),(1909,455616342317729269954703966352),(1910,96716463925156081215733777),(1911,9408965512754617917655),(1912,4949472499566187942209211595956372),(1913,15827828883382608625684),(1914,7932928714642595979412),(1915,9408893446911222489250),(1916,77078245480483081000902790),(1917,126457663250569),(1918,74357424422001728390611081),(1919,9076811512392851906713),(1920,11437512798288398827539),(1921,1044961021390258340),(1922,1044961021591658672),(1923,140204444524728),(1924,9003056068993060544676),(1925,9076798001593969991833),(1926,5172640920948995331881740969377954),(1927,139102986404013),(1928,6789217058628868120709),(1929,6789122481387425898629),(1930,7932928713543084351635),(1931,126458804101254),(1932,9076834030390988685446),(1933,139650191532151),(1934,828749752879423623),(1935,16711983288),(1936,139104932782264),(1937,828750302635262087),(1938,604183654732200676539210301572),(1939,62870636653085369849487496),(1940,124825944802264998270779430),(1941,9003056068993060610221),(1943,9187302805307445731481),(1944,9003074085041173471396),(1945,1121526065091354820),(1946,52896666541324006669254792),(1947,1035923583082487959),(1948,136905708314808),(1949,1121527164602982497),(1950,15906414724),(1951,1035925232349929606),(1953,108505815248920068880187454),(1954,8449437547608159789189),(1955,123709823770784),(1956,11474451341128017805416),(1957,9408852905719624155286),(1958,9408663734191356371094),(1959,96718788498638895332106272),(1960,16913186940),(1961,9408965512753745240223),(1962,9408911461862038323398),(1963,51513223638715148703515830934464299026),(1964,9187528000683587739782),(1965,115457101809195093984813111),(1966,1013431976714576025),(1967,1013431976714281113),(1968,9187325324955051303060),(1969,11363757335096324431897),(1970,122060220457095),(1971,1148545463832068262),(1972,122060220211335),(1973,1032478869355459468289500438581),(1974,38388006981236198748717085),(1975,887308094182588581),(1976,11363757332347545362452),(1977,140202833731774),(1978,2596462903820788798352809651527711),(1979,93091568047714663261249556),(1980,1013431975841890449),(1981,67103094659984316997820566),(1982,11363716799950764785693),(1983,7121271962204766388372),(1984,136904768495769),(1986,1040449725517054102),(1987,1067452079008948356),(1988,1139540462862344349),(1989,1121530462063829145),(1990,8818611126460476784800),(1991,66497856775238581711192197),(1992,2924853),(1993,136905708437733),(1994,1108003719927685270),(1995,711647912471830561),(1996,8265145769249180598430),(1997,8117414155483744403489),(1998,138003609215111),(1999,93696437024588977114857494),(2000,11363716799950899027988),(2001,123709823385745),(2002,96718788507646094452449305),(2003,968373436022988947),(2004,1148541614803312848),(2005,981897982155882520),(2006,1071986467646464175),(2007,314474553190408538990576066592),(2008,1013428127551135879),(2009,981889732597473426),(2010,96718788507646094452645936),(2011,626473226745193404664540151970),(2012,15385107008019447037972),(2013,93998484012079937745469490),(2014,16711614633),(2015,2329623706771758660070479052655176251503779575332002217990),(2016,4503234731599910820776388678795406),(2017,999917328065290393),(2018,1130538761300140182),(2019,96718751587136349269131295),(2020,107598678058756990325825572),(2021,9076766473646994022553),(2022,8301904132363334844569),(2023,21270183533376267524117599657289572381),(2024,140204444647655),(2025,9408852905718818726041),(2026,1040455223410417811),(2027,11437553330685045162015),(2028,1693423836756623464),(2029,8634089656273022886021),(2030,9039706321523815121043),(2031,70124486754712069675851909),(2032,96718788228421268288036893),(2033,8301827550826086908040),(2034,16643981409),(2035,64986552030352146263359623),(2036,1148557009576632508),(2037,1753209),(2038,9150292209824074612856),(2039,1925241),(2040,2031713),(2042,262463237744553761983627837444),(2044,139103993372860),(2045,139104932946108),(2046,15771574369),(2047,9076870068535266394247),(2048,74356870835014338048475289),(2049,828750302635253896),(2050,1925207),(2051,1925334),(2052,16644923479),(2053,107598235332395619991330857),(2054,257522661737785268682673692680)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755182,get4 s2755182 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755182 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24b444f82210d09 0x21e443f8b13179a 0x292c13282370522 0x26541db83c314ca) (w 0xc643b184a10b5a 0x1e2451784990d26 0x222a110c86915ee 0xc0c17d82dd0802)) (q (w 0x23cc5e6836b0ca2 0xa4443d8879173e 0xd3c5798771046e 0x29947fd8a4b04ca) (w 0xc641dc84a3078a 0x126434986450d7a 0xb7436b42fb945e 0xd3c44f836b08aa))) (q (q (w 0x2f345898b9f0f12 0x21ec479865110f2 0xb763498645046e 0x82429585a71f55) (w 0x104c4db84a9041e 0x13e41fb8ffb15e6 0xc0e152850309fe 0x12861d18f370749)) (q (w 0x2994181836b069a 0xb2443d8b9f05ba 0x21a457b8669054a 0x13fc2818e6b0f32) (w 0x88457782fb09f2 0xc0e24c8a2f046e 0xe8408e8c171f55 0xa4412e826514ca)))) (q (q (q (w 0xc6411b8303052e 0x28bc24c8693054a 0x13e427f85031cd6 0xa961108aef05f6) (w 0x13fc2818d0d1cd5 0x1dc4152430389f2 0xbec24c83031496 0x886802822115de)) (q (w 0x882152c2dd0521 0x16ac5594221868a 0xa5c60a836a85f7 0xc0e3b88237069e) (w 0x245a24cc79d101d 0xbec7d544a3911a 0x13e627c84ff0a06 0x1b1c36687750fcd))) (q (q (w 0x197c7b7865c8d7b 0x16c02b8ed48fb7 0x15476a48698022 0x18f2459c01100b2) (w 0xf4469649178be6 0x2acc2d48aef125b 0x8861108ae509f2 0x3bd227cc0591a69)) (q (w 0x76c5104c15876e 0x1a0c14c8d2c982f 0x1e5c36586c90d62 0x155c38c4c2f890e) (w 0x1ab45028ad11a3f 0xb0c2438c2f0696 0x1b2c36382c90d92 0x4740a84c2f8442))))) (q (q (q (q (w 0x16c02b8c449a6b 0x74c0fb81749d53 0x4402d80571d52 0xb2416684810a06) (w 0x3bc07484bc82eb 0x2bca0e9c2070296 0x20847da4481880e 0x7cc1a3896c9d53)) (q (w 0x2c9c652838a9d93 0x3b5649789251152 0x101457987ef136d 0x161a3f7ca4b080e) (w 0x45459d4bd197a2 0x2c241fb8d6a9deb 0xc6436386cd0922 0x3cb62fa822114fa))) (q (q (w 0x88453e8ec915a1 0x2bcc2038a4a9d93 0x3d062f587ec9e6f 0x3dbe57b8623102d) (w 0x27627c1c3590745 0x110c225844d1ede 0x2bda7b7c6c90d9a 0x16b44ca4fb58f3e)) (q (w 0x3dbc2268fb49fe7 0x1b343cf8eee9edf 0x1e547064eef8d92 0x185c1de847e9f6b) (w 0x1b34407880d0f76 0x1e5416682c90d92 0x2c4c09b838c9fef 0x125c7b788b518ba)))) (q (q (q (w 0xd3c3b684071586 0x2994525859b03e2 0xf4c1de83c9132a 0x88453e88290632) (w 0x8847fb8ad10f76 0x3fbc5778fb515e6 0xe9c08e89949edf 0x341456887470b4e)) (q (w 0x29941de87951fee 0x3dbc3c787911586 0x2bbc6178ae50442 0x4a41d04f6f9fde) (w 0x403e5ad84909fef 0x1af47fd85eb086d 0x1eec5688af30792 0xb341618823103a))) (q (q (w 0x6fc65346bd94fa 0x1f7c6d3826b0dde 0x30ec3fd8b6906da 0x2c4c5938b9f162e) (w 0xd3c24888b5116e 0x1efc3b98789089a 0x3c421e41bf880e 0x1eea653c37d0702)) (q (w 0x3fee7f78aef0792 0x40467f78cc115dd 0x4dc417848106d9 0xd3c2ca838d1586) (w 0x29f46178ae50f12 0x169c56841378442 0x404e1de87ba8903 0x2c4c5cf813714ca)))))) (q (q (q (q (q (w 0x7bc24a88b5116e 0xd1c4b69011132a 0x2bdc35e8a7d0632 0x8847f78aef1ede) (w 0x4de7fd8a4b0ee2 0x341435ec7470745 0x113453283bd0f36 0xa8c3dd4d058886)) (q (w 0x4dc56e87770cbe 0x2bbc7b78af71a0a 0x29f436586c71fde 0x1dc415241378442) (w 0xa8e3498265046e 0x3032152ce851395 0x22a43c482651c5e 0x34164928bcd125e))) (q (q (w 0x110c5e38c7b154d 0x7540fb8495136e 0x4a41108a7d0632 0xd5c4188850936f) (w 0x45408e862490a3 0x347a5e3c50309fe 0x19a63dc6c70d92 0x165c5614067860a)) (q (w 0xb34164847f0c46 0x168c55943058442 0xd2c63d8ad11a3f 0x88416482c3026e) (w 0x31ee3a38862826f 0x11ec5e383a70c4a 0x203c28184ff077e 0x1b243668795101a)))) (q (q (q (w 0x2034407862b060a 0x2f1e36486cd0f2a 0x189411b8e871495 0xc1443e847b052e) (w 0xc6428184ff1172 0xc160328add0c56 0xfdc41489f115e5 0x7c4182848f092a)) (q (w 0x88453e83190d8e 0x2f1c4ca43058886 0x1acc407880d060a 0x1a3436486cd0f2a) (w 0xc16559849d026e 0x28bc7fe86b915dd 0x1f72182c137060a 0x10a224ec7c10ba2))) (q (q (w 0x401a312c7a108f6 0xc161828ad11dde 0x29941df811d0741 0x292c30882a3090a) (w 0xc64166847d13c2 0xc1457b8c2f15ca 0x1acc56e834b145e 0xb241618d1f15a2)) (q (w 0x40145618221026e 0x2b9418c900c978f 0x1acc56e868d185e 0x28bc5e3899500ca) (w 0x2f2a717c1371566 0x261c1c489d901f6 0xa5426a88791626 0x2994132844d11fa))))) (q (q (q (q (w 0x292c3bc87b50766 0x2f1c4ca80651c5e 0x2b0c3cc8d1f15a2 0x1acc5598add200a) (w 0x88453e8319145e 0x4dc3468c2f15ca 0x2992032c30515ee 0x114422689d91fee)) (q (w 0x45c2c24bc78886 0x4dc35c80649c5f 0x2bbc59d8ff280cb 0x16945774e8780ca) (w 0x3a1c5684eef80ca 0xaae09b82ab1dde 0x30bc27f817509cd 0xb0c1a58387060a))) (q (q (w 0xdf20bac2c90442 0x1612743c73f0e9e 0x3bbe155817582ea 0x1eac39587271855) (w 0x3bbc7b7c5f51daa 0x1a341558a2f04ca 0x30bc5728789026e 0xc1457b844d1042)) (q (w 0x88453e806515de 0xaac08b8ff28557 0x3b52155c06515de 0x190451785f504ca) (w 0x2b444b68717068e 0x125461381d503c2 0x4dc18c892f117e 0x20846178ae50f12)))) (q (q (q (w 0x2bbc1828af7089a 0x3f641108a7d00ca 0x2b943c481370d1a 0xc1457b8821185e) (w 0x88453e806515de 0x30ac2fa8174984f 0x1a343d5872b0e4e 0x2bdc22688210f12)) (q (w 0x45c53e8aef060a 0xe1c110806507b6 0xaac1548a2f04ca 0x2b9409b8c2713b2) (w 0x394476a4175985e 0x45c13281751a0a 0xaac15483db145e 0xe1c2268c2713b2))) (q (q (w 0x2b943c481370d1a 0x1945778821185e 0xc1457b822114fa 0xec43f48f3682eb) (w 0x1b342c38bd10e8a 0xaae1fb87a70d8e 0x2c245798ff90d75 0x7c44ca82ab0bea)) (q (w 0x1e240948d4715a2 0x5d45328c2f15ca 0x4dc38b8925164e 0x12441fb849503aa) (w 0x19457788210632 0xc1457b822114fa 0x3cb238bc92f117e 0x47415583ab0e8e))))))) (q (q (q (q (q (q (w 0x276424281df132a 0xb3424a84910e2e 0x30bc57287890632 0x29f40328aef1042) (w 0x29943d3830515ee 0x2c9c49788bf02ea 0xaae1648221124a 0x1b341fb84071ad5)) (q (w 0x3bec0a547178d8e 0x1c5c1b680d50b12 0xd6452583dd0ece 0xeac1a687470eb6) (w 0x2f1c4ec8129136e 0xd2c155844308a2 0x1a3427f82c90586 0x30bc5728789026e))) (q (q (w 0x29f40328aef1042 0x1e9c1828af70442 0x211c45f817514ca 0x1fbc76442ab925e) (w 0x1b1c366874706b2 0xf761fb822114fa 0xe9c1d181290909 0x2f1c24a849107ba)) (q (w 0x24bc45f82ab0552 0x4dc18c82cd0592 0x29f40328aef1042 0x1e9c1828af70442) (w 0x1a343d5817514ca 0x30bc5728789026e 0x2bdc1108a7d1042 0x1945778765060a)))) (q (q (q (w 0x2b0c0329008826f 0x1740c44065826e 0x5d602e84e6826f 0xa6c7f787bb15dd) (w 0x312a0c4c0650532 0x2acc56e900b1922 0x2b9418c868d0d66 0x2bbc032825d185e)) (q (w 0xa6e0c48a2f1fde 0x1b2438c85570901 0xb24110834b0d8e 0x88614d82c30312) (w 0xa6c1108ba71329 0x19416481890502 0x8867f78aef185e 0x1d742b483b310c5))) (q (q (w 0x1e6c36586cd06b2 0x88452587790502 0xa0c0088fef15de 0x30bc03282c90312) (w 0x113464c40658a06 0x62636486cd0886 0x1c6a110c7bf0fbd 0xa0603286c70d92)) (q (w 0x29944ca8db31585 0x16ac26a84d704ba 0x23242778cb11cf6 0x23ec47c80631102) (w 0x155c73f823712da 0x1c7c2628a2f0a8e 0x1b1c3648ab30d72 0x292c140868d00ca))))) (q (q (q (q (w 0x347c56888630ef2 0x1ab457290070ede 0x19614086b315ba 0x80408b89191d79) (w 0xaa65a9836a8537 0xaae11b877106d5 0x139a161c44d1d6d 0x1dc4154405780ae)) (q (w 0x227c38b834f046e 0x299452581890f22 0xf441df83cb14fa 0x2b9456e82fb132a) (w 0x1ae435686b3145e 0x19614080650f5e 0xdaa0c4c22f0cc9 0xd541c5428186a2))) (q (q (w 0xb2641b890c8553 0x399a166c2610ce9 0x132c32a42fb9072 0x111c72b43058472) (w 0x221c131883287bb 0x12061d78b04888f 0x1d843c18b3d1611 0x196032848689ff)) (q (w 0x3bfa243c3270921 0x1d142c345038e8a 0x19962ab871e8cab 0x30ea363c7310ce5) (w 0x3932145c4910516 0x1c42a46c98c46 0xc426846cb9eae 0x1c5e35a825a8d9b)))) (q (q (q (w 0x8dc32282d50525 0x1cae1b08cba85ab 0xa0a3f7c1f31d61 0x23260e88055061a) (w 0x23e60fd8f4d08f6 0x26944de8f4d1339 0x23e630b88f8921b 0x204a4b6c6170c7d)) (q (w 0x265637a861708f6 0x3afa4dbc6d30fbd 0x17a470849d99032 0x10141b44a2f8bc6) (w 0x102c4db4a4b846e 0x29966e389d2936f 0x29f652c8dc7139d 0x2eaa559c3551115))) (q (q (w 0x1ea561c0f10762 0x299452e4ad19d26 0x2b761d88bd894cb 0xe92572c427095d) (w 0x1a1a577c3b708d2 0x8a41674af384fa 0xe941d3845f08ca 0x7c7244af780ca)) (q (w 0x309e1ac8adc978f 0x2b9218ec31d110d 0xda2572c3c3042a 0x386a617c2310806) (w 0x8c43334c4b8f8e 0x2bba333c237069e 0x1e841d54aef8f42 0x17742e888ce9923)))))) (q (q (q (q (q (w 0xc76191831c9933 0xc8e55585eb1359 0x27a2140c4010501 0x285c4de8a6b0412) (w 0xdea4f4c0651336 0x1541414cbb8786 0x35ae100899c9a3f 0xe8a130c2610ce5)) (q (w 0x246a339c22b0452 0x11a44084e1b86a2 0x99433b4e498f42 0x2996532898c9ca3) (w 0x380a72bc6a70cb9 0x191c72b41038206 0x118e03284629c07 0x2f8a167c065059d))) (q (q (w 0x1942304be380ca 0x31be0328c6e88c3 0x3222620c0651881 0x1946434c8980ca) (w 0x10660328418990f 0x3192654c0651951 0x1946a14c6580ca 0x2e760328b9c9a87)) (q (w 0x34825d7c065175d 0x1946d74d2180ca 0x36de0328db69b5f 0x311a618c0651861) (w 0x1946d04c4780ca 0x33e60328cf89b43 0x3a5cbc065172d 0x194173400f80ca)))) (q (q (q (w 0x2fd60328bf485cf 0x52199c0650665 0x19400c401580ca 0x2a8e0328aa28033) (w 0x36a2722c0651c89 0x1947234da980ca 0x395e0328e789c8f 0x38ca68bc0651a2d)) (q (w 0x1947864e3380ca 0x3a4e0328e9e9cf3 0x33f274fc0651ded 0x1946284cfd80ca) (w 0x3ade0328fb698a3 0x2dd275fc0651dc9 0x1946fd4b7580ca 0x39c60328e709bf7))) (q (q (w 0x15ca764c0651fb5 0x19470e457380ca 0x242e032890a9c3b 0x20f2439c06510e5) (w 0x223c18e406580ca 0x26144198067051a 0xa361d6898080cf 0xc7610482151361)) (q (w 0xeb65218a6515ad 0xe8241ec00f1261 0x371c4de488f824a 0x222a532c9a5133a) (w 0x25ec1464ed58892 0xb9e75082e6851b 0x2472772c4270efa 0x23ba777c00f0032))))) (q (q (q (q (w 0x5448f4ef78032 0x3d9a786c00f0032 0x5441e4f2d8d5e 0x118a79bc019107b) (w 0xce625484af0672 0x11ec5aa87551021 0x23327abc7a1022a 0x12b27b3c00f0032)) (q (w 0x10ac20d846316ea 0x194219cc2150672 0xd6c6e24b758c8a 0x3f040e84fb78e9e) (w 0x2dca052c113014a 0x5477b4b738e7e 0xb4c2484ef7801e 0x222a169c36b067e))) (q (q (w 0x268219fc3f90806 0x7bc4a84fd9881a 0x8ac11383809fb7 0x25d4072897e9fdf) (w 0x3844c74c6d98da 0x3fde37688129fe7 0x2ef65de8d6b1361 0x11e45d78c89171d)) (q (w 0x35ae0f0894e971f 0x24aa56ec27515b9 0xb3a7fcc0e901de 0x269a7fdc331067a) (w 0x2f927fec2150416 0xb3a802c77f048e 0x2032803c47708e2 0xba43f650098a76)))) (q (q (q (w 0x8a45ec89eaa01b 0x3d44904bd98456 0x2b72808c97501da 0x8ec1b54add86b2) (w 0x84c4a850158806 0x547b350178416 0x3bbe00a8eee9ecf 0x26f280cc45f059d)) (q (w 0xd646cf501b8bb2 0xbfe17f826ca03b 0x4062447c275111d 0x1c5c15a446588ca) (w 0x4944954717855a 0x11dc5d65019823e 0x1fec63e8490975b 0x401c63882ce98fb))) (q (q (w 0x38a6714849098e3 0x3fd606c80e71fe9 0x314280fce930955 0x8040a65021841e) (w 0x30dc5075023822a 0x2a7a812c22713ce 0x2eba813c125023e 0x1e841d182ad05c6)) (q (w 0x40ae08f801aa053 0x311a816ca8f1b41 0x40be1ac8c9515ee 0x314004811901ed) (w 0xdfc6188cd881ef 0x40ce1218ca0a063 0x2a2a81ac6f90d05 0x154c54550378bc6)))))))) (q (q (q (q (q (q (q (w 0x31a423a50398a9a 0x3f741bf4475859e 0x3f761ae80ed02be 0x1c7a81dc6151515) (w 0x1ac70b503d8dfe 0x1b6435a865e9c2f 0x35762198d5ca07f 0xf02820c30903a1)) (q (w 0x164455a5043842a 0xdea823c593208b 0x411a824c0f11912 0x1e5c472504b9f7a) (w 0x197c01c8f3c91cb 0x1d3c1c080398cc6 0xcec70b504d8e96 0x413e2c889889c2f))) (q (q (w 0x41462f185e90031 0x265a5b2c46f16c9 0x412c5a683c90b2a 0x18fa829c2890b26) (w 0xc4c75b463f841a 0x1f2c2144eb79852 0x415e2f58e88a0ab 0x337282cc6e113e1)) (q (w 0x15e48258b4d20a6 0x11aa66ec2890b26 0x17a481b446b979a 0x412e2c88a3ea06f) (w 0x20f62f190511079 0x3cda829c7771d8d 0x118282dc5e10bce 0x41763f484a90dce)))) (q (q (q (w 0x1f82714c44f1c51 0x2a7a82fc36d0ae2 0x211c169506182be 0x3d0c6c95063917e) (w 0x419669484bc9b27 0x215a833c307050d 0x3562834c5dd0ba2 0xb2436a4d598d6e)) (q (w 0x3d5e30b8f568593 0xeaa835c5511515 0xf4c7de506d88ee 0x41c62f48faaa0df) (w 0x2a4a839cb9f1cdd 0x1e4c5305075869e 0x185c74450778f1e 0x82420c84ae9d13))) (q (q (w 0x41e635b87ba8833 0x136626d84d90a91 0x22822a4c7430881 0x179c5455073a0e6) (w 0xd3c7cf507b8bc2 0x41f637082ce9f3f 0xb3a76ac4451da9 0x3944de507fa06a)) (q (w 0x40fe113903ea103 0x132c841cbcd0a19 0xb741b78cfb1126 0xd3c3b982370c8a) (w 0x199e11a8666a10b 0xa4c2868e8b00cd 0xd3c11b82a305ba 0x10b46e5406784ca))))) (q (q (q (q (w 0x42263a88d68a10f 0x422e35686b315b1 0x23ec47888812105 0xd3c32282370ca2) (w 0x42362168b3ea107 0x28e26d4c7111b51 0x17ec75a489d913a 0x421e3ba9086a11f)) (q (w 0x26ae1b48bbf1355 0xb9a7b5c7731ed5 0x1dd410a90430cb6 0x1faa173c427078a) (w 0xbac05b465b8f9a 0x2e6e3ba8b9a85d7 0x410e2558d631d25 0x322a848c0590d0d))) (q (q (w 0xc142864c8b8ef6 0x2294479887f1206 0x8dc322876f1142 0x1fc6bd5093869e) (w 0x1dec56f4d7b8302 0x3c00a8942a12b 0x1be46db50978032 0x2d9c74950998e36)) (q (w 0x33fe19b8cfea137 0x1a4c84ed093113d 0x2abc52c909f889a 0x1bf475f50a1955a) (w 0x2dd221acc41086a 0x1bfc38c4b758d26 0x3afe5b58ca48dff 0x428e2268bf10926)))) (q (q (q (w 0x197a852c32716bd 0x1d2c6b487db05d2 0x1acc36c877b0e92 0x429e0f489b085d3) (w 0x1f6e3ed82e10cbd 0x1ce41a983510599 0x2cfe2f58b3e86a7 0x31b2854ce69059d)) (q (w 0x10d64cd897b086a 0x4212798c6a71e61 0x20e419f50858d26 0x1b942f687e6a157) (w 0x112c21489c4a15b 0x1cbc7dc50af8886 0x42c610586429f73 0x182400c85691531))) (q (q (w 0x3a247a38dc50cb2 0x1e545e7820b1d8e 0x372c21085eb0fce 0x19663ba87cb215a) (w 0x41b221bc3e7086d 0x40346504a9984f6 0xd3c73746e78dce 0x3a26118836a9943)) (q (w 0x317264dc0ef1935 0x1e9454c4ebf9d7e 0x40362e281769533 0x34606885c70ad1) (w 0x2c9c5cf8ca506d9 0x171e24888b5116e 0xd7c62480d107e9 0x31260348a9e81a3)))))) (q (q (q (q (q (w 0x3b02048c5250121 0xd646934ec18c32 0x40761d7901c9a4f 0x39fa258c7770961) (w 0x1e4c7804e7f8d26 0x27663c189d89e03 0x40a4b6c20312d9 0x1dd46e541038f26)) (q (w 0x3e7e3c68f9e9b97 0x3e8281fc22d207d 0x1e947344fa18ece 0x41b63bd90ac9cd3) (w 0x3872722c6231c89 0x1a7c8054e1d8f42 0x3a963d18ea4a017 0x227a5e8c7a717a1))) (q (q (w 0x206427f489f8f22 0x39463c88e5089ff 0x4052182c76f0609 0x322423a50158ee2) (w 0x3b5e3b68ed688eb 0x32e2485c00d1215 0x1e343514cb98eda 0xa6e308829a8d47)) (q (w 0x2927dbc3591f6d 0xebc5c740a58022 0x413639f904c971f 0x2e6a25ac4b509b1) (w 0x3fbc62344d98d66 0x311e3b38f749737 0x40c20dfc81d037d 0x1a4c8414f759fde)))) (q (q (q (w 0x143611b850ca063 0x3efa82ec77b20b9 0x1dec81f4fbf8eda 0xed61da8566a07f) (w 0x242a2b3c1f71c2d 0x104c65c490b8422 0xb763b882dc9973 0x424a052c4fd0149)) (q (w 0x20646234e178d26 0x40c63b89030988f 0x420e21980f116e5 0x136679c874b09b1) (w 0x306a3a5c1d51b69 0x258c02f81eb064e 0x250c0898f1d1676 0x34dc12b838101d6))) (q (q (w 0x1f3c83e41138402 0x310662087eb0fda 0x29626dac595209d 0x179c84b507d979e) (w 0x142431e85350bc2 0x273c1008bdd0c2e 0xdbc4498b131526 0x28fc55c8237069e)) (q (w 0x1dbc6da907d1446 0x110c44f4a938b22 0x224c4e78b130852 0x2abc2028e6f19be) (w 0xd3c32c84b1135a 0x288c51f8aad0ee6 0x296455c87950f96 0x2aac5498989179e))))) (q (q (q (q (w 0x163c2ca85910af2 0xefc3db46598916 0x164455547b78f36 0x428283ec58f1527) (w 0x2f3c5118a3f1292 0x16443ba864b1b6a 0x227a3c5c6590f16 0x1f3484b509396a6)) (q (w 0x82c7a38dcb12f2 0xdb44d6832307ee 0x227c4508b9f1cde 0xd3c22684b1155e) (w 0x28fc52c8aad0ee6 0x1e2c4c48bcf1446 0x16542c8865920fa 0x21fc28646598b1e))) (q (q (w 0xf445ed478b979a 0x1dd453889891572 0x428632c85950b22 0x42b63cd83b916c5) (w 0x2aba859c5951311 0x2964842821d0f2e 0x42845118a71147e 0x164432c8db5179e)) (q (w 0x2ab4174821ca143 0x19646da90a114e2 0x22d4247421d8b22 0xe242be86748cb3) (w 0x42863c788a111fe 0xd541ab84db05f5 0x22d439e8675091e 0x2c4c45487f51206)))) (q (q (q (w 0x32ac1c990a3114a 0xc14083860103b6 0x428408988f3139e 0x1dbc32283f70862) (w 0x26142ad8aad1c7e 0x2ac43c0874f0b2a 0x9942269083135a 0x2abc26c85911446)) (q (w 0x16443ba8ab914b2 0x2d8c3cb8bcf13fa 0xf2c83e87bb0d1a 0x44c1738a708227) (w 0x164410e8db520fa 0x8768378db48227 0x182c81d41138226 0x401c6c18c7085f7))) (q (q (w 0x1cf67f6814c8863 0x124a3fac3b719f9 0x44c8224c719d7e 0x7b40f889748227) (w 0x360e2c78ad299fb 0xd646938c952059 0x52a75fca0f0762 0xbb40d0502d80de)) (q (w 0x17943f68e410f9e 0x6862f58be10866 0x53c12b82011b35 0x2a1c1c08c9502a6) (w 0xf2c5e78b630e9e 0x323c4c445e58eea 0x25f406e89a0991f 0x13661e584d881bb))))))) (q (q (q (q (q (q (w 0xe3a720c7751291 0x385c13280670212 0x1a4c06c80e7069e 0x2ac45568a3f155e) (w 0x15d42c885951572 0x390483b8a591446 0x16542c88989179e 0x26b40728a3e80cf)) (q (w 0x19e03381128aeb 0x2f6c3f9843507a9 0x1dd459f87cb210e 0x10d438990b0886b) (w 0x3b1c3e585eb0fce 0x41f403385750eea 0x19e08985910b2a 0x19c0d085e5191d))) (q (q (w 0x164483e80d50af2 0x17ac34440678226 0x19c08985910aea 0x13644c44113a0fa) (w 0x16542c880670226 0x44e8208c4480cf 0x68610a83c31dc9 0x411410e80672089)) (q (w 0x87652b8a2280cf 0x39dc514868f1455 0x13662c98066886b 0x295c10e869b1451) (w 0x179628984d0843b 0x1a264ba90111755 0x1df46188e09059d 0x1a6c3478aae967f)))) (q (q (q (w 0x2ab434a8ad89757 0x644e64bab9756 0x193e304864e9c13 0x39de3a887430fd5) (w 0x2912772c20b1d05 0x26aa81dca190d3e 0x26ae11b8b9f11e6 0x10b462083350955)) (q (w 0x8ac11483a68957 0xdb42218894a083 0xcce19980b6912b 0x58c0dd8ec90165) (w 0x185405081d08377 0x212c176825aa107 0xc24167484b855e 0x2040fd81baa10f))) (q (q (w 0xffc207888a8377 0x42d62288c70881f 0x1c9285bc35106d9 0x3fec3fc47258ee2) (w 0x42ee1938296a173 0x30ea85ec34f1d95 0x2ca85fc45b04be 0x154477750c18136)) (q (w 0x35c0718838a187 0x1dec798440f881e 0x403e80782aaa18b 0x28e2863c34f0555) (w 0x1432864c3d10796 0x21fc481872501c6 0xd3c45088a5173e 0x1d343ad83a2a197))))) (q (q (q (q (w 0x1c6c36c884aa19b 0x212e3578873079a 0x21ce15e82c10911 0x196215846300c9) (w 0x1e54032905908c5 0x1b84171871ea0b3 0xaf4160847ea19f 0x211c5e38724a1a3)) (q (w 0x40c45ba88fb1102 0xd3c3b88693046e 0xba43d8503184ca 0x40c45ac82aaa1a7) (w 0x11045034b59869e 0x3a2c34250d5845a 0x167455550d78712 0x436e7c88368a1b3))) (q (q (w 0x106c6db8e932079 0x43763048d748837 0xb3a86fc2651b49 0x1f3c8198ffb120a) (w 0x241635a86d90ea2 0x1ed27fdc5510c71 0x123a819c79b0772 0x12fa870c327116e)) (q (w 0x211c5ac50e38a0a 0x8543fa50e5920e 0x2cfe71b8b3e8feb 0xb5219cc3cd0671) (w 0x2d6216ac88104ca 0x166486c4b59a126 0x8dc71582d49c6f 0x436618d84949c57)))) (q (q (q (w 0x436285dc0632175 0xcdc16750d9889e 0x3a8675089e6a1cf 0x28fa874c06f1285) (w 0x11144274a7d94fa 0x29dc34d8a70a1d7 0x43be34d89b2a1db 0x43c653c869514e1)) (q (w 0x43ce57586951571 0xeaa87ac2130c75 0x10147f050f7824a 0x18040838e749fc3) (w 0x43e62a88faa9ceb 0x1242754c3191d51 0x35b40a550fb889e 0x43de13e90f6a1fb))) (q (q (w 0x43fe16582c7167d 0x9dc1d787a51f05 0x39e682c8e789f07 0x2542880c59f1555) (w 0xdaa881c1ed03e6 0x21d411e884f07f2 0x40543b8826d10ee 0x30ec081838d0212)) (q (w 0x40e1a788a9108e 0x41241978b490559 0x81c0068081048a 0x2042084c3c700e6) (w 0x1e9c30787bb072e 0x2bbc3a38bda84db 0x2bbe2a48fd0865f 0x2d2657685a91561)))))) (q (q (q (q (q (w 0x3be2494c9290f55 0x1d043a285831d0a 0x1e9c3078bdb0f76 0x292476b8a7a9fa3) (w 0x307660e8586a20b 0x4dc29c867d09cd 0x1d6c3db85870b12 0x4743d383a50e8e)) (q (w 0x14e47ac467d877e 0x35542c38589026e 0xe6c43187bb0e8a 0xefc08e87a70cfa) (w 0x4dc63d83a6826f 0x4de08e87a7077e 0x1b0c36086971cb9 0x298c09b8b488737))) (q (q (w 0x19f62b28efc826f 0x2b0409b85ab1325 0x131472a41379562 0x1ede37b8dba8d87) (w 0x111a4c9c7450b05 0x1bb4400444784be 0x26144198c989003 0x2d260ac888494c7)) (q (w 0x31ee30a8f7b0c75 0x139a6ddc11d0755 0x39562c385890c42 0x1e3422d82691b25) (w 0x1a0402e827e84d3 0x1d3c6b1445b8d06 0x2fcc3f14d638e92 0x1db407285df06da)))) (q (q (q (w 0x1e345fe4d938826 0x397620b8e9297fb 0x36be6918d431b5e 0x5ba6afc30b1abd) (w 0x6c406583e9030e 0x3dee2d58ab49eb3 0x18f41009107932e 0x16ac4c551098bc2)) (q (w 0x1c4c417910b9552 0x1f342f087750fce 0x18e48848067221b 0x44262f0863d0402) (w 0x139c18b8013059d 0x2a442c287a302ea 0x1c543858feb09fa 0x5b40d881b50366))) (q (q (w 0xbc431c863d2212 0x1f342f087e70fd6 0x5b45ea8fea82db 0x161c7f5416da212) (w 0x1cfc3a285cb0362 0x18f43e6910902da 0x44273416d8bc2 0xfa47ac816f0b0a)) (q (w 0x6ce74284e68363 0x6c43f5873f0549 0x15d45f48a3e8363 0x16a45388de51906) (w 0x17e401e8289045e 0x1c4c385850108b6 0xb2c16390ff0122 0x4fc0b78e770fda))))) (q (q (q (q (w 0x32c7ac811d0276 0x1e8c5488e8501f6 0x5b42b18bd50362 0x3ba4267820b1eba) (w 0x13f431c863d0426 0x3fac27b85e10f9a 0x39a411482ce8123 0x3a1409684e70bf2)) (q (w 0x1c4c3858a910b06 0x1fac3f6873f0dc2 0x2f540b481871cee 0x18e431e84fd0ac6) (w 0x17843e6816702da 0x59e2d48988827f 0xe6434141878b5a 0x1c54389870b094e))) (q (q (w 0x5bc73b87ed08be 0x3a140658f59025a 0x2f540d887a31522 0x18e43e684fd0ac6) (w 0x178431e820f02da 0x246048818682df 0x18f42ab816f0431 0x4fc0b685e10c72)) (q (w 0x4fc8868ac4827f 0x24426c85e10c72 0x5be5a987f0827f 0x40c43dd83cb1481) (w 0x289455f86cf0e26 0x41bc4a487e714b6 0x2b1455e8775170e 0x41cc7cf41b59dd2)))) (q (q (q (w 0x2bec152ca67069e 0x34b45c18a7f1372 0x3d6408e81410fd6 0x1e8c6ba8a9101f6) (w 0x6d42b18bd50362 0x24409f8f5d0416 0x18f43e684fd09b2 0x2460b685e10c72)) (q (w 0x254a09fc40519d9 0x25720b6c1ef03be 0x6c60b689c903ba 0x3c3a0dac05d0755) (w 0x181c04841dd8856 0x117e26c8a408857 0x2b122fcc73f0d79 0x16b4562406780ce))) (q (q (w 0x1c56856898b0d7b 0x27ea3e6c6091c91 0x12943f6495d89b2 0x2e0e1dc8862894b) (w 0x38f25f4c5ad1ef5 0x16b45074c83898a 0x1c5626c87149bcb 0x2fa45c1c7751705)) (q (w 0x1c545c189970e2a 0x1fd63fa8715830e 0x39aa5c1c7a71f95 0x35244ae4e4989b2) (w 0x1c5638a83b70fea 0x1fd607c807502a5 0x1e8c2c187570d15 0x30a63cf8c2892bb))))))))) (q (q (q (q (q (q (q (q (w 0x3a734c2371cf5 0x46c08887f51a96 0x17ac2f382151dd6 0x39484247f58bc2) (w 0x6c48f890911a2 0x46c466891d1262 0x542734e778222 0x16a484b4eeb8a62)) (q (w 0x17842f38f0fa0f6 0x8541e88d4b1eb3 0x154484b47f58fea 0x3e2a7e5cf470b52) (w 0x3f2c83550ff8eea 0x181c7a3887121fe 0x1fd47e5c2150c7a 0x3d662a68f588feb))) (q (q (w 0x854320860d1e1d 0x3c3e2f085e721fe 0x3f2c87f8f590fe9 0x3de23facfcb1e1e) (w 0x3a8484d4f0f8c1a 0x2b940d083c3084e 0x6863fa83670efa 0x4f42738d7d0031)) (q (w 0x1c5c4258e8301f2 0x357c16382bd0782 0xcb4256831317de 0x4f610a81a1079a) (w 0x21c238bc73f1671 0x212e2f387f58aa2 0x2e7c7d0413d827a 0xd3c1c688a101ca)))) (q (q (q (w 0x2a7c00d89310f1a 0x3ec0888909123a 0x1c5409e814d1e46 0xb1419c83c121fe) (w 0x110c25783f717de 0x6841e6832d095a 0xdc10f413d842a 0x8541968d5f027a)) (q (w 0x2dda01bc1a1079a 0xdc42585051b6e 0x68410a83cd0856 0x4f639f8992806f) (w 0xde10a8d4b006d 0x4b62c486110259 0x17da0d0c5ad1335 0x2e4c3f3432d8e92))) (q (q (w 0x3d5219cc32d0e2e 0x29321e0c70109be 0x43487445f7a192 0x53479189cf12c6) (w 0xedc810410d82a6 0x212e2088e888e2f 0x63e0c783e90879 0xfa62158bd7212d)) (q (w 0x21c63a7875b0b05 0x264e25e84bf0b05 0x2482572c5f509fd 0x123259cc3d10b56) (w 0x25043fd448d8406 0xd3c226823706d6 0xf4c48e88cd0f1a 0x101c2d58921077e))))) (q (q (q (q (w 0x250c59c88eb103a 0x234437687bf1262 0x1a0c477875f0ef2 0x20bc4a48d2d0962) (w 0x25063d184c10d5a 0x22d259cc59314e5 0x1aa43314b779cfa 0x35f620380449abf)) (q (w 0xc9c0318835052d 0xefc1048c50906b 0x3a261af8e929cfb 0x13e2750c4a1095a) (w 0xc2c1418a951dca 0x2e1c3a383a5074e 0xc2e1df879b20de 0x2a563cd85f90f69))) (q (q (w 0x572772c1ef19a9 0x1a1a0aec4f30a26 0x2122289c229045a 0x1acc3bb86631f0e) (w 0x14162f185049eab 0x8ac15f8779194d 0x3f2215fc2cb044e 0x1a4c11b82ab1f22)) (q (w 0x435446688d10c8a 0x3400b8fbd1e0e 0x27f4509876d0026 0x284c498834f080e) (w 0x35244fe82bf123a 0x4c006894311d6 0x19e42c24ca7802e 0x188c08b85091eb3)))) (q (q (q (w 0x1acc50145099f6a 0x27342258b591ef3 0x1f2c3ba8fb50a12 0x24c41e988cd11d6) (w 0x329c1df891d0796 0x435400b8013001a 0x2e7c1558f788a13 0x101c1a78cc91142)) (q (w 0x1d4c7ac880c96b3 0x27045978b250c46 0x23343cc857916b2 0x24741e5893107a6) (w 0x5c009800d077e 0x2c943a28ec6965f 0xaac8298a0296b3 0x273466488a1173e))) (q (q (w 0x284c2038b2f16b2 0x435413287910a12 0x2334498891d069e 0x329c1e983cb077e) (w 0x4c006801711d6 0x280e84f88d08a13 0x5ac8378777119a 0x1e6466b89310f1a)) (q (w 0x2cbe00b800d0026 0x2cbc4a0c941140d 0x8ac2428dbb123a 0x285c16582c50452) (w 0x5c47587990a12 0x2fb2115c013001a 0x3400b891d077e 0x5c4a042c58026)))))) (q (q (q (q (q (w 0x285c1148013001a 0x8ac08b82c5165e 0x4c006801711d6 0x30ca115c509142e) (w 0xb12165c44d2126 0x3400b891d023a 0x8dc16542c58026 0x1acc35c88d1119a)) (q (w 0x1db4009800d002e 0x1ab450342cb880e 0xf2c15f42cb8596 0x1f6411582cb13ce) (w 0x4c006801711d6 0x8ae1628509142e 0xafe3cc83cb16c5 0x25243598a03123d))) (q (q (w 0x3c841e988cd105e 0x284c3ba82bf1262 0x285c162878d0456 0x3400b88eb0a12) (w 0x16444a1422b8026 0x5c0068013057f 0x8ae507822b13f6 0x25ea162c7771f25)) (q (w 0x1b6486242cb8456 0x14262d48942890b 0x25060098017001a 0x1fea282c5e90a09) (w 0x1efc3c18a03967a 0x23a43024b2f8ec2 0x23a63078c288c0b 0x1812165c9410595)))) (q (q (q (w 0x39c3654b3d8dde 0xca25acc34f01b2 0x2c7a194c1e11122 0x14f40e548918e8a) (w 0x3ef25f6c5851dc2 0x139c2c64ca787a2 0x3b8629884e69b77 0x13b467d80d502a5)) (q (w 0xb74658823700be 0x233446882650c8a 0x1a344a186b90d66 0x3400b8f81042a) (w 0xb2c1e8834f0026 0x168c4fb44ed92f6 0x13b650b84ed13fe 0x183c3208ee10279))) (q (q (w 0x16444ff8915042a 0x13b45ed89430b46 0x5c4a08a0f07a2 0xb2c4bd8013001a) (w 0x16444fd44ed8cd2 0x25ec16583b71a92 0x4c006891d13ee 0x27ea276c4ed002e)) (q (w 0x3400b847d057e 0x279c4a08a0f0026 0x1902276c97b09da 0x89c67448cd8c1e) (w 0x1e2c44c4a17845a 0x41e23c5c34f1126 0x8146a34cb1879e 0x352628a863c99d3))))) (q (q (q (q (w 0x160a7acc1290861 0x45c5e54f798f32 0x3e1e2e887e09797 0x3e461a784071085) (w 0x2927c9c60f1ef1 0x3a12052c6150402 0x7844b046158c0e 0xebc13a82ac92c3)) (q (w 0x3ac07989149f93 0x2b7608c8adc9f97 0x414e08781191229 0x41ae03780691229) (w 0x2e7c58b8cb70555 0x33560f98cd4996f 0x125e19381e1092d 0x41e62a685531c29))) (q (q (w 0x2ae23dbc4df0f6d 0x994657459f8b3e 0x27ce3cd89f2995f 0x332a862c61b1521) (w 0xb3a86ac76d080e 0x160a874caf706be 0x44263d186810a7e 0x14fe29d853f0b09)) (q (w 0x3442848d0911d69 0x33ea688c7a309be 0x191c54b510d8c8a 0x3140658198a21f) (w 0x36c2098368a223 0x17062e08176a227 0x333e0cd8ccf0345 0x44327f3c3b71fcd)))) (q (q (q (w 0x181c548510d846e 0x1ddc3238d5ea22b 0x445e2d28ad69abf 0x2f4a88cc5a31571) (w 0x1a4c3228e7f04ca 0x434e35990d2a237 0x317284ac7752129 0x44761a781e901b6)) (q (w 0x298c5a0852f0ff5 0x9c06b8047164e 0x435462e8843116a 0xd3c5f88faf0926) (w 0x113488e878d0f7e 0x9e206876d103a 0x3ac2531c61111d9 0x16ac51f511d83c2))) (q (q (w 0x1d141368d98a23f 0x3cda136cec70e82 0x44862dd85330a2a 0x140e3cc850310c5) (w 0x18f4321855111c1 0x448e2c88a4091c3 0x22d2281ca3f0a06 0x135c34c82651e52)) (q (w 0x291c83b848f0dda 0x35d4857880d1482 0x3ebc5288795164a 0x301c0f583271bbe) (w 0x268c28183bf2192 0x16fc2de85e30ed6 0x3cdc4ac8a3f149e 0x44842a5855720b6))))))) (q (q (q (q (q (q (w 0x41bc50c81350aa2 0x69410088e10b9a 0x2d045948da689af 0x4d48648c071bbe) (w 0x16fe8258a408a07 0x135e10084d71a8e 0x3f5a35bc6b71981 0x294452089551146)) (q (w 0x1acc4e28ec702d6 0x1adc50c826509ae 0x291c3bb8b87146e 0x43fc22f48e18962) (w 0x117a794ca4f1472 0x161283bca4f1e42 0x3d1c31c81410a62 0x18c16150af8c1a))) (q (q (w 0x3e044708a38a24b 0x434c52748e18d66 0x1ade3bb86b711c2 0x22a470c75b1dfd) (w 0x15fa045c4f70bd2 0x25642a3911d00c6 0x31cc4f086412076 0x207426a8581147e)) (q (w 0x29442258eb50266 0x27141df8c070282 0x135c69684411432 0x2c35b813520de) (w 0x1e5c7c08a390012 0x4ce4a48b7d0e86 0x39d45a08cb31481 0x140a2bfc81d164e)))) (q (q (q (w 0x190c2fa81d30b9a 0x155c10989e100de 0x15fc45a911d12b2 0x29442258eb5103a) (w 0x28644e283bf180e 0x41bc26b8d2d0882 0x28e4004813513ce 0x1d143a187971f02)) (q (w 0x4cc4a48b7d0ebe 0x74e077814a8267 0x229448190df147d 0x9945208cab0aff) (w 0x139c7c94581948e 0xc5618a80aa93cf 0x37f44e289e70b01 0x1d145a68c0709ae))) (q (q (w 0x1ea409a8ec70f76 0x28e400486b7148a 0x16063ec81331f02 0x3f8c39085410629) (w 0x25642ab89e100de 0x279e0048319064e 0x31ce3c48f430d09 0x190c0a1c1430079)) (q (w 0x95428e85210a4a 0x9566328c610e32 0x256451f81e12249 0x51c3214cab8aae) (w 0x319438c82550a42 0x135c4e289e71956 0x1bb434983d30fb2 0x4d4603844d18e6))))) (q (q (q (q (w 0x28e440e87a9169a 0x160452887bf1f02 0x1adc5228133148e 0x1e6422f41338f76) (w 0x4cc5278b7d0f62 0x190c0a381428267 0x323428e85250a2e 0x139a0a1c7eb0fce)) (q (w 0x190c0a085890d5a 0x1d4c09987ad0012 0x42bc2158f370286 0x1adc83b83d308be) (w 0x3cdc2a88b7d149e 0x41dc22f90af0856 0x23f45234143949e 0xc9c03184d509be))) (q (q (w 0x84c0a089590b0a 0x28fc0a3cd4b0c1a 0x2d340a1905b08be 0x2f3c83b8f29146e) (w 0x1adc52287a9149e 0x1adc0a38a448287 0x301c86487a9169a 0x184c6a24147826a)) (q (w 0x27144b08a5104ab 0x2904864814309ae 0x15040cb4581828e 0x1bc764814b0c82) (w 0xc9c2c047eb89fa 0x1ea45a687eb12b2 0x135c0a38d9b2192 0x437c5234581877e)))) (q (q (q (w 0x123c45a8bcd1292 0x82c4ac8ddf064e 0x29042c081d50426 0x1ea45a68a45028e) (w 0x135c4e2844b0f5e 0x301c0a186b70266 0x291a0a3d0c9026a 0x21f44a4829504ca)) (q (w 0xc9c031848f1172 0x84c10589591bbe 0x1ea45a6868d03aa 0x135c4e2844b0f5e) (w 0x4d460381430266 0x3ae46c04581a192 0x21e45208a511626 0x39b414a8d31103a))) (q (q (w 0x291c273826511fa 0xc9c03181e10d5a 0x1fae2258a3f0d1a 0x2c077808b1079) (w 0x291c86f8a40907b 0x22d44a48bcd1c96 0x112c35b8a45091e 0x268c0ed81431bbe)) (q (w 0x2ec2918f3693cf 0xc644f085570c12 0x76c6088a5113ce 0x1bc41e89a31bbe) (w 0x51c2c087eb12b2 0x1ebc26b89c50896 0x4d45a690c9180e 0x1da409980090f52)))))) (q (q (q (q (q (w 0x173435b8a450286 0xcc05d4147947e 0x84c037855702a6 0x41bc50c832712b2) (w 0x4f452040338632 0x1d0440685910cf2 0x4cc004879517b6 0x11446084581947e)) (q (w 0x377c2c08a5113cf 0x1da40ea820b0c66 0x173435b8a450286 0x2d3626b89c5028e) (w 0x20f40f08ddf1821 0x19044f0854b12b2 0x1adc52281430ed2 0x135c4e284510b9a))) (q (q (w 0x25647898dde991b 0x252c45f911d0922 0x1e2464685f50ffa 0x50c3df881d08a2) (w 0x135c4e2906f1432 0x448a3fecd2d148e 0x16062c08c8d8c1e 0xcc5a687fd14a2)) (q (w 0x28fa019c147147e 0x2544ac45818b02 0x229c055886b197a 0x14841c48d3f1afe) (w 0x99422e89a30a46 0x183451b883d1e6e 0x292451d8863137e 0x4cc346801d0012)))) (q (q (q (w 0x18ac5db891901f6 0x286451c84d7138a 0x34b4523864520de 0x29443df86b7148a) (w 0x17340a380330b02 0x16ec89085f50286 0x2543a289ca812b 0x448c3cc88631a96)) (q (w 0x2edc51f80091a5a 0xce0a3862b0066 0x279a04ac3e70911 0x2edc0a3c5df081a) (w 0x42c432189a303aa 0x18343038f370aa2 0x1da4315904b1482 0xcc35b8a450286))) (q (q (w 0x2902244c4d7138a 0xc9c51b89611f86 0x28e427389590fd6 0x12247ae8de113c2) (w 0x50c00486b7148a 0x286409986ad0066 0x50e26b89c520de 0x1c3c79b87d11019)) (q (w 0x32346f186390aa2 0x28fc0a18a510f2a 0xc2a019c1330066 0x18c47e8a371bd6) (w 0x1ab45238d31147e 0x286401986b7148a 0x183c2df4133a0de 0x15fc7eb414394a2))))) (q (q (q (q (w 0x117c527448984ca 0x160677e81508aff 0x1e6483786ad1cee 0x18cc3f98033070e) (w 0x140c3da87450f76 0x50c35b8a450ed2 0x416c52785cd0bea 0x16ec3068f370bd2)) (q (w 0x16fe8258a410f32 0x28dc08e8bb30b01 0x1ed43a287470b7e 0x17a43b485030f76) (w 0x183482d8f37149e 0x18cc8258a410f32 0x1adc52285cd0b76 0x3e8a281c1430bea))) (q (q (w 0xc9c4b045818426 0x34b42448a468b7f 0x181c52085bf0bee 0x190c7a385511e6e) (w 0x50c35b8a450f52 0x135c4e2906f1432 0x1226281858112b2 0x20745a08b6b2239)) (q (w 0x18ac22e8489176e 0x41bc50c81430bea 0x16044ac84d7138a 0x34b418541438a06) (w 0x28dc6038deb0913 0x50e01981350286 0x42c43f682ef011d 0x134c2a886df0a4e)))) (q (q (q (w 0x117c215860d1e6e 0x293c2c080330d6e 0x24c2047c5030286 0x1d142c38e850222) (w 0x23c019879910c6 0x435a019ca3f2246 0x203452386ed04ca 0x4cc76387411aea)) (q (w 0xc9c35b8a450f2a 0x286404789e112b2 0x41c864844b20de 0xcc60384d7138a) (w 0x25842bf4133826a 0x27142bc813314a2 0xcc864832709ae 0x286404789e112b2))) (q (q (w 0x2c4c75c4133a0de 0xa5426a88790b0a 0x994031814391fa 0x20bc523868d147e) (w 0x117e5278b7d1292 0x291c3568a091291 0x18c73682c304ba 0x28fc50c83272076)) (q (w 0x22d459387fb0dda 0x1e343df881d092a 0x139a281ca19064e 0x4f46ba8e851bfa) (w 0x1e643a087450f5e 0x291c13281428aff 0x40ec031857f1292 0x1f642818a51147e)))))))) (q (q (q (q (q (q (q (w 0x4cc520879908be 0x301c0f083270896 0x27144ac80332192 0x41bc26b89e11432) (w 0x23c35b8a45026a 0x3c042b08fba8067 0x384c639408f86ae 0x241c45482650f1a)) (q (w 0x4844c941338d0a 0xf8a090cebd024e 0x25fa093c8a91202 0x290c019c033223e) (w 0x834321445f9806 0x3e7433c8f9289af 0x3b1a281c60f0ea6 0xb122b0c7770d66))) (q (q (w 0xcd438345f78f32 0x16a451f46b78e32 0x1e546b78a048f5f 0x1ff61aa84468fd7) (w 0x10661048def0831 0x293401985a31485 0x1adc3914033947e 0x20f626a8e508d6f)) (q (w 0x1fec4a58127128d 0x4a460e41278f1a 0x174633486b88ce 0x1f5a480c6810d06) (w 0x17261f8875d0b92 0x426a019c7af0065 0x28823d7c3351b6e 0xd8c069493183c2)))) (q (q (q (w 0xd8e3d187b681a7 0x139a3dbc6db1c05 0x16324a3ced30be2 0xc522c6c1290f4e) (w 0x1e9c78543158a86 0x14c458c8b108a87 0x113474745358a6a 0x1e6408b8a9092b3)) (q (w 0x17be27e85ee92c3 0x1d843c189291b4d 0x25fe71a8ece9253 0x30a24d1c3551105) (w 0xd8a4e2c6fb0c3e 0x1a486043638d4e 0x28660fb8f589413 0x3e1251bc79f1cad))) (q (q (w 0x48c1d34a3989c6 0x199251dc7a706c2 0xd2405d46658692 0x1d841104a418422) (w 0x1f2c75b88108443 0x291618880aa9487 0x421a3f7c44d0fdd 0x2c5c6424a4987da)) (q (w 0x3bc0454a4d91e6 0x2622528c20b0016 0x2c4651f89ad01e2 0x2d3651983d31331) (w 0x2ece1f382e3210d 0x2ede7ca8efb0b11 0xd641bf8399107d 0x34bc18983aa907f))))) (q (q (q (q (w 0x2a5a601c7a504f6 0x159400886470bf6 0xf9c1ca837e8bf7 0x3cf432f439586b2) (w 0x3446ca83750cc6 0x1d4c005877f0c8e 0x1a0a066c0cd0aca 0x32406683950bf6)) (q (w 0x3263bf86470f4a 0xeac29d812309c9 0xfbc0088a970d06 0x191c1ac80c90eba) (w 0xe2066c77f0f4a 0x20fc0628d9506ee 0xfc41f583ef019a 0x191c3d280c90eba))) (q (q (w 0xb3a064c77f06b2 0x1dfc323827b1e56 0x3c22066c0c9002e 0x300c1d382cf06ee) (w 0x5c3bf8359018a 0x1e9432380cd0192 0x197c178838281a3 0x2b121bac77f049a)) (q (w 0x41fa1bbcad30b1e 0x32406680d106ea 0xd6432387a5002e 0x94401c8d8e8193) (w 0x3fac1bb40cd8efe 0xb3c2b48d9c81a3 0xe436e84fd0706 0x24128865f09ca)))) (q (q (q (w 0x164c54f43778efe 0x9f41bb84bc872b 0x1a0c3408d2f0452 0x3241ac86470f4a) (w 0x93401c837486ef 0xdd63bf83590c8e 0x134432e870b0c71 0x15a42e185bd09ee)) (q (w 0xeac06883ef0eba 0x2a5c694805b0766 0xd6432387a504fa 0x9f61bb80c90efe) (w 0x9f448a8dcf0729 0x9f61ba82cf0192 0x3c2e185bd0c71 0xfac37b870b0eba))) (q (q (w 0xecc266838301a2 0x334331865f0072 0x1e94167827d04a2 0xddc3bf83590c8e) (w 0x16c27240cd86ea 0x1c146018a9701a3 0xd6432380cd04f6 0x164c50740cd86ee)) (q (w 0x33606689fb1b9e 0x2bca13ec77f1e55 0x3a1bbc7a509c6 0xe5625d84cd0dee) (w 0x2a7a1f7c5f51325 0x9446e783f18a12 0xb3c3ea83950cc6 0x1a04289827b06ea)))))) (q (q (q (q (q (w 0x1dfc1ac87a50d0e 0x191c06683770192 0x3c3ea90a8872b 0x12f41288663099a) (w 0x1dfc1ac87a506ea 0x137c32383770192 0x3a52064c0cd072a 0x3240068227142e)) (q (w 0x3132064c77f0c8e 0x1a9c06440cd8ac6 0x273c4aa8ab88193 0x43da1bacab71552) (w 0x77c4ce43958f4a 0x16f608c8ca28a27 0xd6464a8b971735 0x17ee26c898a8b87))) (q (q (w 0x1c164b381e113a5 0x213c25b84b91c35 0xb643798913115a 0x14bc2db82fd0a1e) (w 0x12446d38ed71c46 0x22dc49f8b4f0ff6 0x224c5cf8847164e 0x1d843ec87831042)) (q (w 0x309225bc4070f7e 0x1fec17e852f0b6e 0x22fc3c18491169e 0x388c4928b27125e) (w 0x1efc76b850f0fb2 0x1d842038da71032 0x2e7217ec927162e 0x85c78744b986be)))) (q (q (q (w 0x380c45584848de7 0x3d24606483f8db2 0x1e0c41087350e4e 0x31f42878c228e4f) (w 0x1e0c3b089290fbe 0x1f842db87bf1032 0x2c5c49788bf0f7e 0x1eac4928b27124e)) (q (w 0x13fc29787610f06 0x118a427c827165e 0x183c31f44639282 0xe3417f838e9157) (w 0x367c273858885ff 0x3b22456cb850f4e 0xb643ef4913a22a 0x19024c9c40b0922))) (q (q (w 0x2d0c6d34af38c0e 0x2074226840d0922 0x2e160b081ce9687 0x360a115c9410455) (w 0x1e6466b49419c6e 0x300e08e90529737 0x258260ec3c51a19 0xb0448549618c36)) (q (w 0x308e1038c9a9217 0x18fa614c2032105 0x1dbc3614c4d8bd6 0x233610a88cc8d87) (w 0x18523e6c7d10f99 0x187c29a46158ac6 0x319e3d38e4e8a6b 0x1272110c8190441))))) (q (q (q (q (w 0x40fc482449d8ed6 0x31ce3b78c82920b 0x212a197c3b7065d 0x2064597484b8eda) (w 0x22e005808a965f 0x48263ec4df2211 0x1e4488d41218f46 0x321608c8fe69907)) (q (w 0x1432251c6c10945 0x3fbc817450d869e 0x10c60fb8430991b 0x39e264dc77f1d7d) (w 0x1e141cd4ca38eea 0x57628e815c8737 0x4432047c793011d 0x2074494451d8d26))) (q (q (w 0x170e7f785c29253 0x427a655c7912139 0x1da465b4cb38f22 0x25fe3c8897e996f) (w 0xb5265ec6931c55 0x7646bd42d58d26 0x2d664c28b589a1b 0x2ba2081c7930205)) (q (w 0x29823c9cab70d2a 0x4412697ca590d2a 0xc1c22d4d318d7e 0x43726b7c71d0d06) (w 0x2ebc6e04d7b8fa2 0x367627985f29b07 0x246a6c1c7a11b05 0xc1c341464d8c9a)))) (q (q (q (w 0x367e3ce875118d2 0x26d26dbc54b0a89 0x2aaa6efc9ad0d2a 0xaf46c64deb8b4a) (w 0x12fc5c1891c9b1b 0x16dc3f04b83897a 0x152c6404def8f82 0x48c6dd4dfd8aa2)) (q (w 0x29fa6ddc7a70022 0x38c41484b399672 0x386e2d48aaa9c27 0x2cc63b684131661) (w 0x38ae088811b1255 0x1222718c5e31ebd 0x7c67d4489877e 0x30cc149878b0046))) (q (q (w 0x19141a7826505ba 0x454185401f846e 0x2ab400f8a591c6b 0x3c7c3468aaf07ee) (w 0xf447c08d2d1a86 0xd9c1008a2313ee 0x30146de8c2a9a87 0x29641a78265089a)) (q (w 0x1efc5118aaf1c6a 0x207420383670402 0x38d63b68d4314e2 0x258c71bc5cd1f45) (w 0x403c49f83270fc2 0x30cc1a7844d108e 0x2ab41df823714b2 0x207471a84b11a5a))))))) (q (q (q (q (q (w 0x1db46a18a71080e 0x350e10087bf1446 0x10343f08b172141 0x19147928b110bbe) (w 0x994226881d1a6e 0x2abc556868d0ed6 0x1eec52c8a710e9e 0x1ed45c089491e3e)) (q (w 0x2e241e58dab1b5e 0x27dc1008d43147e 0x1efc51187a9026a 0x326469f89ac9a6f) (w 0x20e44198b0f1116 0x19d41ba84db14e2 0x240c4a5830506aa 0x1bbc37888f31162))) (q (q (w 0xe4c45088a51152 0x117408386011fae 0x1efc69b808f139e 0x191426c855b156e) (w 0x9943a7868d0ede 0x1ed45c087bb155a 0x3ef478f8a2308fa 0x1ea43c88a851562)) (q (w 0xf2c3bc8bdb1572 0x1ed452c8797155e 0x28fc3bc83cb1b56 0x1e7c3078e84811f) (w 0x91c2f28d6e820f 0x3cc432387a304a2 0xdd63bf86a71c06 0x31421c9c1eb1d61)))) (q (q (q (w 0xf2447244db8772 0x22c609a90b28ceb 0x23963088d491a8d 0x24640a8805114c5) (w 0x28fe08b8bcb0402 0x3e8a531c5571d5d 0x18ea64cc5eb041a 0x2afa69bc54d0c1a)) (q (w 0x3bac7bc4d4389b2 0x1b7c786860d0c72 0x35266e587ed0ea6 0x350c21585eb0322) (w 0x3d1c2a88f0c8323 0x10ac2f581910c86 0x32c6f641919a86 0x184431a8b1b0336))) (q (q (w 0x3e742738f789637 0x14643f387531636 0x10ac3ba85eb0a2e 0x8dc852451789e6) (w 0x114435c8a2b2116 0x183c07089d715d6 0x18e44c881d503f6 0x25ac2f590b10c86)) (q (w 0x1dd43cc87b11932 0x10b453c83f71a86 0x3782523c433148e 0x35be7868b1b8c1a) (w 0x10ac2f58a470a2e 0x10ac6a481911a86 0x272a0c8cd430bd6 0x1d4c3a484f31f3a))))) (q (q (q (w 0x3f1c5b58b4e8a2f 0x10b453c81e108a2 0x18444eb8ba507ee 0x1f2c57585170bea) (w 0x350c64c896b0f7a 0x10d228bc19115ce 0x11445cc868d2172 0x108453c882103c2)) (q (w 0x217c5d283f7085a 0x184430789d715d6 0x350c64c896b140e 0x644573906d1bce) (w 0x17ac7fd851717c2 0x350c2f5842b1ade 0xf447378a808323 0x10d61e587b48843))) (q (q (w 0x3d4222fc45f16fa 0x154477b45178af2 0x2d3e2a58ef6948f 0x111a5bec5ab156d) (w 0x2d7c1c4815705ae 0x2c4c422817d16ae 0x226c51e81db07be 0x8dc540847f1126)) (w 0x2bc45a683d10842 0x26641a783871542 0x26ec07289dd0ee6 0x2d78886)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,2576153253188748146221171624812585),(19,314474552821352054828417941533),(25,1474612),(26,125355601207437),(27,1139534415212847257),(28,9003056068993060470933),(34,4685909879624235917343),(43,126457663250575),(50,9408979023550479835298),(51,139104865665144),(60,92369178460297),(61,1071984270166769830),(69,68009641239055924328562821),(70,68009641365164960433545370),(71,1121520012541624372),(72,139103322226907),(74,9371806280889344049310),(75,38365811920806453636391324482660539411576364630033),(82,8301967165713808564359),(84,4503205020737253030085446568378502),(96,136349643374689),(97,129660319644891343849947155),(99,1491011),(100,127008962437301),(102,76473634987712128990503090),(103,123709823754400),(104,117661570228375),(105,7748474768760792842387),(110,756690509506084885),(123,824244503850426503),(129,4828255632155160073100154185134072239816556584),(131,1148541614467727495),(132,6678482549341814923397),(134,55616491349508640773226512),(137,5152281742740121750094793346826382),(144,8523395679379462021252),(147,2596462902913688551228468728619046),(150,40878324964733229750245667908300718214),(153,316951037510577737357691641897),(155,7181353014),(158,134705074331846),(159,2576165636215955190222519139557405),(161,302206466937805720125092042900195741319176),(163,38388006981236196735442973),(174,76775349870719781284741294),(179,10201538584),(181,136905574121687),(182,711647910324084761),(183,1400652473152479257),(186,126457663250599),(195,1245305),(196,9003074083391570214949),(197,999917328669024391),(199,9298154414233064145051),(200,1139537164662710374),(203,66800826099900788803485832),(208,139648178307193),(213,15435874401),(215,8412679160296561352741),(216,864777999537676313),(217,74357424408490929508958407),(218,74356280566225577106915463),(219,62871189992352237745176712),(220,67405731727066671241920652),(221,557121078272726585324201902213),(223,314474552710676099483480530992),(233,5903665252851260653701),(238,139102986444973),(270,125355600846953),(271,7121204408760111628421),(272,14020097521899533074492),(273,16711688361),(274,14093884498193632993367),(277,12886237337),(287,10773348923201055662084),(297,810742502202318980),(298,140202833731744),(299,1026915284316102788),(300,1026919682362613892),(301,1026919682631049348),(304,32702415028987521927355516847590045967915260461060),(307,1148557008301646014),(308,2596462902913688551228471345864751),(310,9408961001457536655543),(318,1044961022799421613),(319,819750800968704134),(320,11363757363134139375652),(321,1035923583082487942),(322,1035927981128999046),(323,1035927981531652230),(325,435612939840078501487211919295455374417957),(326,77077212224095581014245400),(333,69823768085953089964859545),(337,38387195256937462955900969),(338,614073270296354544392610226198),(340,11437512784544772055078),(341,11363649245956354228265),(349,15301640289),(351,80273342496855),(353,21270224056100978138143382098443239432),(354,16712122597),(356,32947139744644019507281964),(357,12886237208),(358,32702415023542671729326757736682564768141433520132),(359,102266259734690),(361,239480563594219354340567087726833666352938218430808070),(362,8783169758512061568340150718996521),(363,1544941846562294862807750217689405222241478763235896377348),(366,89767428043307229095829545),(371,9335174021312259989657),(372,9335174033409303806120),(373,62870636653088118829883534),(381,9150598493085333971064),(382,7646782895130054670844387771531317),(383,6288274921542192697173355966676998),(385,257522055762161382530610438152),(386,13134550210374361489413),(389,75264118786695106072354966),(394,131402243891334),(398,869283249036984348),(401,1139532208202645532),(404,980468157966578024442530897951),(405,32038895664264827462058000),(406,138003139313814),(407,9408960980014240833686),(409,515041393876433066745964642444),(412,9335115471769801638038),(415,14905446628856040955950),(425,3991994021428548795075370103158827757202644996),(433,127008962699471),(434,837769598330101906),(436,1387141674136010772),(441,136905774579798),(442,71939794170730649237242037),(443,8560329705974398378119),(445,846777897163456660),(450,76471679362599595298521236),(452,1396149973036613654),(456,819740900598718518),(457,96718788228421267012952081),(458,8523251546600273862791),(461,38690090862210358861701158),(464,855785096552431766),(468,828761848849604741),(470,67704494910301063121977368),(474,1148524020133863584),(480,9408884439714182652111),(494,115457138711701987074252859),(496,11437512783995016241190),(497,7261870196599025378302320429162534),(498,130870721258093759498174490),(500,9335065933273412255816),(503,74356870735914802328141919),(504,136349240836228),(505,1013431975707672733),(519,262463237855265752723526688774),(522,1040457422433992870),(524,77076142272404161106780313),(525,76473265890690621108625570),(532,9408965512753745215647),(533,139103322202327),(536,549700692145365843257385468049),(538,1121531563521515673),(539,7084410015749225414812),(540,1135012671898681519),(541,1135012671898681500),(544,140204444541154),(557,609138438975003871658447847592),(559,1121531557414142004),(560,869299742987010207),(561,1148524020670759033),(562,869299743725289634),(565,124825944802264998271033414),(570,77075699505508196780597405),(574,136903627546777),(576,9076653868811761819798),(577,1144019871287656606),(578,139103724937380),(579,96718788228421268288118801),(580,9187491959240909856918),(582,123709487833233),(587,96718788228420167501340689),(588,1148555359906750654),(590,1711438235534458971),(592,609136019573626447386241253544),(593,4095636594410358423596),(594,9335115471768325136545),(597,626471412470835603103376736413),(600,16711999717),(601,1121530462063632537),(602,262474421489161483201370275844),(603,765085332285368784425711026229),(604,860288146155643045),(605,887298196832829572),(606,896305396087570564),(607,950348591616016516),(608,124804368744580),(611,15301386245),(615,15302492357),(616,13691822212),(617,15302434948),(619,1013430876397346961),(620,2072663),(621,9187347844051626098845),(622,12027664488512367419398),(624,999917328669073543),(626,117661570228358),(627,126457663250566),(630,10939588632),(632,15053020595190753755202),(634,923326993851793540),(636,828754151395762311),(637,932334193106534532),(639,4686036011203080994878),(640,986377388634980484),(641,77078282387485326575411415),(642,1013431426018992285),(644,80273342496889),(646,886454532439467932373360123908),(649,5829873724570430832665),(651,16912449623),(654,31133566403653505653219348),(661,1008926177124515936),(662,13208332683068297371689),(666,140202162659535),(671,131406069620886),(673,999917328870596761),(676,140204444655847),(688,17114800357),(691,6383334645262242160775),(692,119861130453138),(697,68009198625294443101831325),(698,98966516072469),(703,5172638445975647992316307040821433),(704,123709823328401),(706,122060220711062),(709,10330469431197724491784),(710,8191322758108935544991),(719,139646433157145),(729,117657945710616),(734,8523224525002509590663),(735,38388006850631808145678353),(736,995397782834733202),(737,609140250887782074883392061588),(739,21270224085808818997929907575645929492),(740,628949711360505988119847649435),(749,316950433490362739825284775965),(754,14027366532),(759,1135030266232430796),(760,1108007568822427783),(763,16711983319),(764,1103486374659940518),(765,139102583455768),(770,2150173131189928875084353894891550),(778,1108009218089869447),(786,1148555359033942175),(787,13691822245),(790,38388006895667805359087654),(791,8377402724799867251619418779992086),(799,1013431976714281105),(804,15436906723),(806,8376937259345317314067443151683621),(807,9408852910117267636248),(809,107598714970261185723138084),(810,1108020213407473814),(812,15200409884801336999968),(813,1139544860909068476),(816,1062977070777794724),(818,1071986468787331217),(819,421971238626495623837783361260723659489286),(824,108207678930658481849253958),(825,1107989974287311011),(826,1121530463137472681),(828,131407277514886),(829,347129557360504849477013721457180139643014),(830,74357424422001724364054665),(834,13208364209366676987945),(836,626453277218428258123119820824),(849,38690312250158638896160815),(850,122060220588179),(859,76775497453693314849685697),(862,136353803845657),(865,1603340298196131913),(867,108203399286036679835312166),(868,9408965504506736918687),(869,3456776133339973017135667135255494038388785156),(870,13691822217),(874,1639370194458083372),(875,886396201694690895436865437737),(883,9335097462319832858797),(885,1135037413527748780),(889,1013428127551463569),(895,1062977069368598703),(898,8264852992934283845665),(899,1144045712428351662),(906,139103321989303),(907,8301904128513567596697),(914,11363649242107862130708),(915,38387933216799342725619750),(916,12885426201),(917,63475357754257671850197139),(926,614073875976916142143262736504),(933,123709822853153),(965,93393320049403090404974596),(969,1135033558257049705),(983,1139536612759576738),(987,1099005318041018564),(988,1121531562716225717),(989,16712007864),(994,122060219670551),(996,12885696576),(998,1148541614736023735),(1002,74357940935341591244529842),(1003,1144052860663316666),(1005,604186074354943536044875063464),(1013,77078208550965587410927713),(1014,139104060407996),(1015,792320315454780923692930375697),(1016,1387141674270367769),(1018,1013430876196315289),(1020,1139538264174731440),(1022,2150098842696874520912291057254404),(1023,14093889002892771967038),(1024,591774029090535808360859959328),(1033,140203706269886),(1034,138553766936645),(1046,1751936540138848260),(1047,139104932921559),(1048,1769950938648330244),(1049,1787965337157812228),(1050,2109551357672841624852033526038545),(1051,1751958533056086060),(1052,1823994134176776196),(1053,3318039),(1054,108206203155103788065808425),(1055,1139544861647347933),(1056,1032480683002443303965184925716),(1057,2596440602764017399259205999001622),(1058,3514653),(1059,3547445),(1060,9187541525778134745284),(1061,11363757328498919055401),(1062,139104060407987),(1063,21104030033899525819814915468903825468),(1064,1744450650623841049373604325670916),(1065,3252503),(1067,262470492037476332793191841836),(1068,3514649),(1069,3547417),(1070,11274616857),(1071,139653412757623),(1072,1148552611127369911),(1073,136905573982392),(1074,3547421),(1075,3383583),(1076,549711271242537766876087525511),(1077,74357129229048456391614623),(1078,3547423),(1080,122060220711091),(1081,1144019320927789214),(1083,252559716987521837668862312452),(1086,3449129),(1087,3481897),(1088,3547433),(1089,124826092160020613624643610),(1090,126035017979635242799349786),(1091,1783483730447679532),(1092,129359563983575473029791770),(1093,1819512527466643500),(1094,1842030525603495980),(1095,7010591510957722427527),(1096,9187582054325550309526),(1098,51180267766099007765533847600513851412),(1099,3449141),(1102,136902083084340),(1103,11437445230550093045801),(1105,3137847),(1108,3547447),(1109,9408852908468738433169),(1110,532377693099130607555327631510),(1111,14942340130748496445506),(1112,5839061017),(1113,549711270910478348705445650567),(1118,9076622342514455814294),(1119,3547457),(1120,8191322730618124664967),(1122,3449161),(1123,3481929),(1124,569519520464782982939780833430),(1125,140204712960188),(1126,9408852905719489896601),(1127,14610298737421724516418),(1128,1026900988382969956),(1129,729663412976517192),(1131,3416405),(1132,14056941452306491670548),(1133,15643401961846073491485),(1134,3514709),(1136,9076811512390771531929),(1137,7563957791726800871560),(1138,1013428127416975519),(1139,1139536614907093149),(1140,1148557009174143191),(1141,864771401797632064),(1142,67103316016394208050987140),(1143,1134987379439861884),(1145,3416421),(1146,3449189),(1147,3481957),(1148,5172583969358076896419974768468118),(1150,31133566412661804285370376),(1152,609138438975003871658649239729),(1153,3481959),(1154,1139548709803647145),(1156,9371914347487110922366),(1157,7121222419309793493125),(1158,440756830163169145189180882972),(1161,74357239909521692459933829),(1162,963850593599782998),(1163,76170628670473785039913116),(1164,828750302635278469),(1165,124826092412252981700476978),(1166,819735405523927094),(1167,1035908187637710950),(1168,684627416702812184),(1169,864795044384989340),(1172,38388007003775639375847484),(1173,1008886589873487968),(1174,136904701386905),(1176,314473344264642967556124303377),(1177,657604719426961424),(1179,7674624745369370738828),(1180,1121499673590669445),(1182,129359785628248726321930260),(1184,16644833367),(1185,80273342496840),(1187,77078097834466849771413710),(1188,16712106215),(1194,14093884498192089227295),(1196,115457138711704186097508407),(1198,8781690632659889864870),(1199,1117020816129425449),(1200,1121516718168203417),(1206,1148541614802854033),(1212,1139534414541717664),(1215,886458763716739102561779728391),(1218,548888),(1219,93695551328666361425813529),(1225,7708107969703015867665382482886701),(1226,1148544913673478303),(1233,124826092160020613624684570),(1236,96718788372538105765789725),(1237,1032518465439133596883513319444),(1243,940873120095352198417305051181),(1247,74055192922045030581207193),(1250,140204712845519),(1253,74357424408490929508958342),(1254,711649014467035166),(1260,14093884498194371297374),(1264,123709957546129),(1266,139101979811997),(1267,314474553190408538990575878175),(1268,9371815253445391384600),(1270,869295894964731965),(1271,2596448046424512667958534423838752),(1272,1148557009912430780),(1273,136904567169207),(1274,869295893890179121),(1276,1121500773102297223),(1278,140204713124024),(1280,140204444541112),(1281,2596462902914094442655635169148990),(1282,9187550532977523703905),(1284,62870046294220767264604295),(1285,126034354072493372836585513),(1286,136905574113495),(1288,1148544913740587177),(1290,8449437548707872874653),(1291,1099005867796832419),(1292,549710363957796167558068674705),(1296,314473344264642967556124311583),(1303,8302030241949530955840),(1307,9408839394919600980130),(1308,1040449725516660871),(1309,968375087236694163),(1310,1134992872366907445),(1311,68010010381117275365433497),(1312,7674714813513627435144),(1313,77078356160953570572337314),(1314,927846537203146886),(1315,9298172442926567243900),(1316,860284847150874779),(1317,93091014645392451370721300),(1318,1032480683002407281767987314748),(1320,8301958157964865118341),(1322,1121522215726538905),(1323,125352446599209),(1329,8301823051074750234764),(1330,54709649410832983379918876),(1334,9076622340864584368191),(1335,419247152002633912475140212974033521770502),(1342,9408528567920901914654),(1347,604183654732200676539210301577),(1349,1117012568181407864),(1351,9150409303414520447096),(1352,1108007568822427798),(1353,15033172055),(1354,1121500773169422502),(1355,8560329705973257527462),(1356,8523220018653901873302),(1357,1071984270032773325),(1359,1116972980930379896),(1361,1148541615004549255),(1362,8301863581822666064020),(1363,7932955736241568268438),(1369,14905446623357811671084),(1377,1139511323186667673),(1384,7748454942595938259461342417895486),(1390,9408663735840825090183),(1394,8227819882754733834302),(1399,17114800359),(1401,1013430327111712928),(1403,74356059178275094828253334),(1407,96718788228420168440864797),(1408,123159664599136),(1409,15034138745),(1410,9076653869361651949718),(1411,6936804533563372576901),(1412,115457138711705835902058558),(1413,115457138711705834291126303),(1414,6383316631413488566420),(1415,9002880402216092672153),(1416,671075930386694168),(1417,3383607),(1418,11474446839726003904543),(1419,3416445),(1420,140203706269907),(1421,123709823836367),(1422,11437512784544503603222),(1423,9187491976835109216406),(1424,1148557009912430812),(1425,1148539965200285846),(1426,1148536116573626521),(1427,3383679),(1428,3137917),(1429,2596462903820604222816333502840863),(1430,56826191963905616159858828),(1431,4686036011203483729982),(1432,11363757328498918924313),(1433,833250051756654632),(1434,1121531562716209321),(1435,134702322122872),(1436,136353804714048),(1437,8301863582922177691784),(1438,172881887584468717800025651669693069017118),(1439,1139531664151920802),(1440,14093884498192558989367),(1441,314474553190408538990240464925),(1442,869283249036984350),(1443,1121530459982905416),(1444,1032478867289171909012273487901),(1445,455608181404255965171851526174),(1446,9298280511169976664088),(1447,9298172442926567227516),(1448,8301750989632757203080),(1449,2548021),(1450,9408668240540568117398),(1452,51509978373943148108802538778958929926),(1453,2629941),(1454,11400380605617169367072),(1455,160950945671151468505186172948),(1456,833231906056503320),(1457,139104933036216),(1458,9408965514402811355295),(1459,139103590383803),(1460,115457138711704185023766583),(1461,3137857),(1462,12544330956260445290516),(1463,2629943),(1464,6825997952935096811548),(1465,1112492474403037332),(1466,107598678076772488547999780),(1467,97021019962581091720347710),(1468,869298094524981415),(1469,11363739315200122454036),(1470,16912449561),(1471,139103590645948),(1472,1098979472201924680),(1473,64985740238497216365363254),(1474,67102393593621030745907342),(1475,136905573720217),(1476,134698228056116),(1477,9002857885867424587923),(1478,869299194305118377),(1479,631407152995754114171500994708),(1480,9076626847213796114495),(1481,1108020212937572502),(1482,3088693),(1483,77075810226508334890238102),(1484,2596448046424512667958534558154784),(1485,1121523864993964185),(1486,105015844151461),(1487,3416373),(1488,139102986592444),(1489,139102986543292),(1490,139101979771037),(1491,136904768413849),(1492,628947897159989213744088703126),(1493,126459139006569),(1494,6789226074075533926550),(1495,1148522920622260386),(1496,14130782456952109006880),(1497,105016045478050),(1498,1134990675491397656),(1499,9076834030390988685449),(1500,7895931627206777421888),(1501,725165861937872960),(1502,725163659088871452),(1503,139102985756733),(1504,3449209),(1505,3088705),(1506,2596448045819606860650316225044509),(1507,10920940888539839766533),(1508,2474746160557239841457292339200020),(1509,1013428126947205273),(1510,3383655),(1511,139104932520089),(1512,8191322743814277611670),(1513,107900983300638041969311782),(1514,1139534415481462938),(1515,139103322226893),(1516,1148519070989205558),(1517,140204444647608),(1518,1148541613997547673),(1519,8264974595073636040744),(1520,1139548159779184797),(1521,1013424278723928224),(1522,9002857885317668872356),(1523,1148553161353183422),(1524,2031641),(1525,7932928714643804045462),(1526,549710363109187388973622886534),(1527,9334921797191997825177),(1528,316951035850177090650282180640),(1529,3121461),(1530,58337607600940520094040209),(1531,93394242494730004807254076),(1532,2596457951153752716569418014162964),(1533,136905573982377),(1534,11437553313092724842521),(1535,14362091606),(1536,16912449633),(1537,824242854582845526),(1538,2576175539735826751410799137669158),(1539,1121498015665127448),(1540,12214607926),(1541,10201341976),(1542,11437553318590417354790),(1543,11275083816),(1544,314474553190408538990710325280),(1545,1121523314164293729),(1546,7932969247039242313876),(1547,314473344264642967556124303389),(1548,6789122481387425824901),(1549,2109531549725444853037173026586632),(1550,136903627645109),(1551,2596457951153752716569418014277668),(1552,711652310518341665),(1553,8117414155484079988869),(1554,274854729019115366590001463342),(1555,9408663735840623763606),(1556,8301967182756440096913),(1557,316951037953259041289128001574),(1558,83572547723273),(1559,11363487112520941248532),(1560,1139514621721690274),(1561,11363716799950899028004),(1562,940942028977764200924332826669),(1563,1121496924677243028),(1564,1139531116677685405),(1565,11437512784544503603238),(1566,62871706505693199774892168),(1567,11437553318590417379366),(1568,9335151500564068843677),(1569,1148554809681100897),(1570,5152281742740121736583994464714894),(1571,314474553374930038865783070751),(1572,74959046177398833338679416),(1573,115457138711701986000461855),(1574,1139534415682314385),(1575,107598124629397786098835497),(1576,7121271975399509983389),(1577,9187523510829668032647),(1578,125357211033664),(1579,869299193499615293),(1580,314474552304843223513463832608),(1581,9224493560170953719986),(1582,2596435651003860257737006890876948),(1583,8781695134059420057773),(1584,130857454665901),(1585,17046683673),(1586,9298230997419579539660),(1587,7932955736241568268447),(1588,1148555905367113890),(1589,2596457951153752788629761435336736),(1590,98966516727829),(1591,9298230997419579277484),(1592,21270224085808818997929907575645798420),(1593,13134568226422474448969),(1594,125356539945014),(1595,940873120095352198416701169733),(1596,9002857885867559002276),(1597,68010194853064910488985750),(1598,8560329705974398599375),(1599,8301958157414907936913),(1600,1026940575633997924),(1601,31133566412668951580811305),(1602,7932969247039242313863),(1603,869298644079460514),(1604,851279847053607069),(1605,1139538264443338916),(1606,628947897897719350262158770324),(1607,85772108103701),(1608,9408695262138332397718),(1609,21270224098195474827458447551657934879),(1610,9002839869819446468756),(1611,11400659830442998251558),(1613,631424381885793091214239760504),(1614,1121499673590669476),(1615,1121500773102297238),(1616,1387144423049437213),(1617,77078356174465467019624610),(1618,14093889002891697963059),(1619,136902151053465),(1620,68009604521225754697244822),(1621,31435871794157193626296361),(1622,1148557009711120574),(1623,93696104915636158239940630),(1624,136904567169193),(1625,38387195256942960648298537),(1626,62870636653085369849487502),(1627,1032480683002375749970774368297),(1628,1878071421746716701),(1629,7121289988698641997972),(1630,8783169831047979680099375392399401),(1631,4990042272347147856988088550359193),(1632,136904768299161),(1633,17046896766),(1634,11437661434118532382758),(1635,8191075032088595030158),(1636,93696104744499372399837215),(1637,2596435651003860257737006890909728),(1638,7674552683927042113669),(1639,5111711971772587458231506138464396),(1640,113260906021007),(1641,67101286662874168734933134),(1642,96718788372538105631416337),(1643,1121531562716209305),(1644,5111771392894879038909064716451988),(1645,15033171993),(1646,11342110772),(1647,287228385649131817761157406740),(1648,1445689568937689110),(1649,316932297389270077608584019990),(1650,15033630816),(1651,73753035317191154129739940),(1652,1013428127618572447),(1653,8302025743298712887456),(1654,314473344264642967556929617951),(1655,9187334333253817720985),(1656,136905573720233),(1657,130857454641328),(1658,113260906135695),(1659,963859941059395735),(1660,58337681387915715420618897),(1661,257522057164172478927826354196),(1662,702645111263600673),(1663,7674633752569565028488),(1664,2150128559605231334346751075393563),(1665,3137895),(1666,933445176853336168330711982121),(1667,1144019871287582878),(1668,1121523316177813670),(1669,963857191877664901),(1670,386578382959305066761281567924922548912145),(1671,3121509),(1672,1040455223410835663),(1673,1108009218089869510),(1674,118210789040275),(1675,631407757753825344061393076372),(1676,1062976519612530855),(1677,9408965501208202059959),(1678,79167588868105),(1679,1035923583082487951),(1680,7121289990349184581792),(1681,869295895300382880),(1682,73752887558569537844977832),(1683,1031424932129742981),(1684,9076694401758298259591),(1685,314470321470415540720478142508),(1686,16711999672),(1687,1035927977974374454),(1688,114855037223832386125381739),(1689,569516195697485668369336287366),(1690,7932928714642595979400),(1691,8302025743298712567953),(1692,1139548161054572653),(1693,7707625167042290613445144036737044),(1694,37783433323419794349195284),(1695,2535603289261842429467073706270749),(1696,1121524412534521910),(1697,139103657705574),(1698,123709957988512),(1699,1013428127618302111),(1701,123709488226464),(1702,1013424279126278301),(1703,123708816752797),(1704,1013430327111319709),(1705,2535603289261842402432283144724521),(1706,576945045818252768327840891033),(1707,9076626847213795205143),(1708,1121531562514907305),(1709,136904701681848),(1710,9334881263145278742681),(1711,1121523316177797284),(1712,8523251547150365376687),(1713,9113547359708362563741),(1714,846777897163235461),(1715,126451958226985),(1716,139105000005820),(1717,5608458752490387791896),(1718,9076843046387410083975),(1720,9408911461310067622054),(1721,1022420481855627428),(1722,140204511650014),(1723,1022418282630906004),(1724,11806488233050628382752),(1725,140203236532443),(1726,4686035998006323879967),(1727,8707800057628622971040),(1728,1148541614467629206),(1729,1148539963052490914),(1730,9371810785588952809630),(1731,5172633476381584306014609172873350),(1732,314474553190408551085539557407),(1733,114852675792889672658026525),(1734,1135012671898640540),(1735,8449437547608159715461),(1736,9076626847213997645974),(1737,4612235516959112183837),(1738,8523251547150365401238),(1739,5152348602382944499075917903282326),(1740,1148541614467727510),(1741,963870386419851397),(1742,1135028616763662492),(1743,631425288912419899384035377314),(1744,77075810226509984157679766),(1745,8301827554674377588872),(1746,13208332683068834390054),(1747,114852638899398225093468220),(1748,9408947491206262562978),(1749,16711606453),(1750,6494006103054195196039),(1751,68009198625297191075578015),(1752,85772108734599),(1753,7932991765588678590617),(1754,1245271),(1755,8781663611061588770958),(1756,1135011022027219100),(1757,69521425950599287018021011),(1758,123705796321373),(1759,115457138711705835902189630),(1760,9408947485158747242658),(1761,1134992872836702269),(1762,631425893670432554441829171358),(1763,1148518522441425049),(1764,9261364533069014925476),(1766,7896021713497137275014),(1767,136904768413877),(1768,136902151168181),(1769,139653278580805),(1770,1144014365272825887),(1771,73751264213560905203613829),(1772,1144039658134380649),(1773,1026907584580100126),(1774,1026920778719633462),(1775,1035913684323213340),(1776,123709958095055),(1777,140202833838287),(1778,16644333593),(1780,1135032458745421929),(1781,15033376840),(1782,1121522765482082451),(1783,114852675792886372714111036),(1784,40877493286893093070546677368456577159),(1785,4361173682034490242070852326752391),(1786,7047444454062500708488),(1787,9002857885867424759941),(1788,4624934140076169162931527503552660),(1789,77075699519013497903227025),(1790,1026944424730042468),(1791,7932901679850289528979),(1792,968373436358566035),(1793,1099008066954502340),(1794,1148557008100319422),(1795,77078171589914098054824056),(1796,65894058146376852752597022),(1797,1026918033095172228),(1798,139104933036264),(1799,886400735277397602011667947561),(1800,981897982156210240),(1801,51513588722093454341494791137673920548),(1802,1144034165945630846),(1803,11474338740137988890665),(1804,7932969250889076744342),(1805,15033376864),(1806,77078245444448234050519202),(1807,93696104730988573517668377),(1808,2393557084698662332589892580884502),(1809,14020660473501886275644),(1810,968387732626989206),(1811,9408965508355497582782),(1812,7748672788910392995490671335276591),(1813,8265109703064537825376),(1814,1139542110049312935),(1815,999917328065093785),(1816,1013431976647172249),(1817,1013429776952918153),(1819,123705796730973),(1820,11437841578103627202598),(1821,1148545463832150192),(1822,107598678076773038438522948),(1823,76473671809121789301661864),(1824,16980582631),(1825,140203236507838),(1826,9408979006507244077215),(1827,9335178503470605254818),(1828,1139530566855147724),(1829,1148541614467260561),(1830,1148555359436914878),(1832,108202919607636518030991401),(1833,1144020420103487504),(1834,74357424376962979915284614),(1836,93696104699460626340372505),(1837,1148557009711014095),(1838,869298644079485090),(1839,5152348602384162128301071193669767),(1840,7637744768021773295756),(1841,1040449725315408017),(1842,269902968788186869195566759980),(1843,14905446628855839596585),(1844,287233222680611878381962993672),(1845,981902380337037398),(1846,2596405940442917354560615908376584),(1847,1387144422915194909),(1848,626471413061253001856599474333),(1849,9150553435095270621214),(1853,287233222680611878381157646344),(1854,9187347844051626074265),(1855,13134545706772720951337),(1856,34894779011852227190011069044398328064087014342687),(1857,98966516703367),(1858,1108007568553951367),(1859,1112492474403037348),(1860,869295345410384034),(1861,2941239),(1862,13245293703768039637030),(1864,1004420922859913246),(1865,106115355779234),(1867,139101979713693),(1868,15827450544176243048456),(1869,887310291930628229),(1870,9408807852679108141215),(1871,1148544911525945506),(1872,40878426302497288905804129493987901600),(1873,9261364504478491115668),(1874,70126220933327874010955926),(1875,869298094524858513),(1876,96720596288596104649867319),(1877,108202698242201285109932073),(1878,40546078726349731936860903593536077972),(1881,14056995480657136582688),(1882,609136625549358428175966994566),(1885,93699942342885263777652774),(1886,8523395679379461947524),(1888,1148538315932745878),(1889,66498484090639526938181777),(1890,7674633752569565028492),(1891,140204444647656),(1893,93696104744499372198453273),(1894,11437445232199360462895),(1896,7674638256168252850309),(1897,140202431144134),(1898,14905446628856175190060),(1899,114852675792889672121196597),(1900,131407076188294),(1901,14966907031),(1902,981886983952621719),(1903,1144052860663316671),(1904,126457864577158),(1905,7932928714642126086279),(1906,96718788228420167501291537),(1907,14362288214),(1908,139105000005852),(1909,1035947775090065607),(1910,96716463925156081215733777),(1911,981897982156128310),(1912,4949472499566187942209211595956372),(1913,15827828883382608625684),(1914,8301863596116719902856),(1915,1135026966690889852),(1916,77078245480483081000902790),(1918,74357424422001728390611081),(1919,9076811512392851906713),(1921,1044961021390258340),(1922,1044961021591658672),(1923,140204444524728),(1926,1035947774888738918),(1927,1013428127551193233),(1928,6789217058628868120709),(1929,6789122481387425898629),(1930,7932928713543084351635),(1931,126458804101254),(1932,9076834030390988685446),(1933,139650191532151),(1934,828749752879423623),(1935,16711983288),(1936,139104932782264),(1937,828750302635262087),(1938,604183654732200676539210301572),(1939,62870636653085369849487496),(1942,1148544911861424294),(1943,9187302805307445731481),(1945,1121526065091354820),(1946,52896666541324006669254792),(1948,136905708314808),(1949,1121527164602982497),(1951,1035925232349929606),(1952,1139540463197847709),(1954,8449437547608159789189),(1955,123709823770784),(1957,9408852905719624155286),(1958,9408663734191356371094),(1959,96718788498638895332106272),(1960,16913186940),(1961,9408965512753745240223),(1962,75264081897717705106325636),(1963,9408852888675381665945),(1965,115457101809195093984813111),(1966,1013431976714576025),(1968,9187325324955051303060),(1969,11363757335096324431897),(1970,122060220457095),(1971,981897982156013608),(1972,122060220211335),(1973,126035018231857714196570165),(1974,38388006981236198748717085),(1975,4523294292652238978202860016558118),(1976,11363757332347545362452),(1977,140202833731774),(1978,4949383369999090273135759551856788),(1979,93091568047714663261249556),(1980,1121518367436062918),(1981,16643981337),(1982,11363716799950764785693),(1983,7121271962204766388372),(1984,136904768495769),(1985,1040435979809628329),(1987,114852675792889672658280508),(1988,1139540462862344349),(1989,1121530462063829145),(1990,8818611126460476784800),(1991,66497856775238581711192197),(1992,2596457949942945193948532864974870),(1994,1108003719927685270),(1995,711647912471830561),(1996,8265145769249180598430),(1997,8117414155483744403489),(1998,138003609215111),(1999,11437553318590417379350),(2000,11363739317949035880468),(2001,123709823385745),(2002,96718788507646094452449305),(2003,968373436022988947),(2004,1148541614803312848),(2005,981897982155882520),(2006,1071986467646464175),(2007,314474553190408538990576066592),(2008,1013428127551135879),(2009,981889732597473426),(2010,140204713124072),(2011,77078356052838589461323934),(2012,15385120549605124513812),(2014,16711614633),(2015,284377893893036945809181798646465561298794058120052742),(2016,4503234731599910820776388678795406),(2017,999917328065290393),(2018,1130538761300140182),(2019,96718751587136349269131295),(2020,55315034761450421757214855),(2021,7896021699202881994838),(2022,8301904132363334844569),(2023,21270183533376267524117599657289572381),(2024,9408960997608574615735),(2025,9408852905718818726041),(2026,1040455223410417811),(2028,6198808639032118452264),(2029,5756032705080064180249),(2030,56826302738945650591973523),(2031,70124486754712069675851909),(2032,96718788228421267818274845),(2033,8301827550826086908040),(2034,16643981409),(2036,1148557009576632508),(2037,1753209),(2038,9150292209824074612856),(2040,2031713),(2041,1026904284635504661),(2042,262463237744585288282276012038),(2043,140202632265839),(2044,8264848494286016135264),(2046,1013398437112578076),(2047,9076870068535266394247),(2048,74356870835014338048475289),(2049,828750302635253896),(2050,1031427681043259561),(2051,860288145685758111),(2052,9408965512753544028359),(2053,13134545706773056495657),(2054,1004404982089474194),(2055,2596398512802681696328759917281321),(2056,6678405983748827086872),(2057,136904768413865),(2058,11363649248705133297709),(2059,1013398437112283152),(2060,8264965591174996852832),(2061,1144000075715584093),(2062,1040432131384615062),(2063,7121298999747663904928),(2064,8301904129064732737693),(2065,8301863596116719902868),(2066,824248351939559476),(2067,9150409306713055330424),(2068,42372976196676532995588376372647837832),(2069,55314223014629288371585052),(2070,5903647236803349586053),(2072,3984960646211910934569),(2073,136905573802167),(2074,9076843046387410395302),(2075,9150598491985956544632),(2076,9150598490336890331256),(2078,1062963875161702575),(2080,1107986675685154966),(2081,5071080303198994971969329325924509),(2082,16643981399),(2083,2031703),(2084,55617266207344130883035289),(2086,9113736533432499347620),(2087,10201260056),(2088,1013431426018943123),(2090,9408979023552627327135),(2091,1139534415682330781),(2092,9408979025199747293346),(2094,5132068668961639770323972164681887),(2095,7708078259142073018538784568287282),(2096,74959267587872811111186552),(2097,39553315465867901123831022353452373601292562612230),(2098,609126650177158998776142250116),(2099,1035927981732978822),(2100,309517049787010571166598676524),(2101,7895895594564756512854),(2103,16711491737),(2104,68010231796101449700802584),(2105,1400655221797306397),(2106,11437373174605322559519),(2108,9371959419221404950654),(2109,9335169517714511872120),(2110,1835095),(2112,1144000075715223573),(2114,38387195256937462955843604),(2116,139103590703292),(2117,136904834859108),(2118,9408979022452780179613),(2119,4990064567963310287404147288637574),(2120,609136625549358428175966994583),(2121,11400551742402673942569),(2122,139104663568484),(2123,119860593524808),(2124,626468995062089370050976153762),(2129,316951036920110767672687640608),(2131,8264843959344669401113),(2133,2150098845719558045365482201071620),(2134,139104932602039),(2135,8302025743298712772761),(2136,1013430876397346969),(2137,10201260104),(2138,21270224085808818997920896526691065876),(2139,11363716799951167463444),(2141,89464347903048400192700433),(2142,93696104744499372399779865),(2143,93696437024583479422476329),(2144,62870046294216368882516103),(2145,8302016732800856014902),(2146,1108005919286091926),(2147,11363649245956488470569),(2148,1121498022309003316),(2149,93997782959210404992327709),(2150,950363987329343654),(2151,1139541561568633005),(2152,864796144030818462),(2154,316950431387276289435437924384),(2156,96718788507646093580116000),(2157,1607818055877165076),(2160,125730683595907181408682001),(2161,65894242622850078675615876),(2162,7282011520937694285564746496647209),(2163,837766849014022289),(2164,609124836788429574634028155030),(2165,118780872779649556926545964),(2166,1026926276277772352),(2167,8412417925680925843484),(2168,1035933475532513344),(2169,1144040757646008425),(2170,8302034753246813429905),(2172,8302016732800855769112),(2173,96718788507646094452588591),(2174,4990047236500344072464791652958343),(2175,1139547609352380569),(2176,123151745474585),(2177,702640713217089569),(2179,16644243576),(2181,14362542166),(2183,8560329707622524969126),(2184,6936696433976968110220),(2185,11363757328497979400217),(2186,1108009218089869462),(2187,139653010145401),(2188,17046683745),(2190,96718788228421267012968465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755182 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7416b86790f75 0x1584280831315c2 0x3ec088880d1022 0x2a4468985f10fa2) (w 0x14d477b89611c62 0x18f432085cd0a2a 0x266430787951426 0xc9c8378a3285af)) (q (w 0x39bc5cf88b7091e 0x25c451e844b0843 0x84c4dd8a8113ba 0x75410582150402) (w 0xb5e1a7899905ae 0x2662223ce991135 0xefc7e8447f96fa 0x117c16b8a690be3))) (q (q (w 0xb5e5be87991332 0x140e40885031025 0x284e31e85150c81 0xd3c51e842112e1) (w 0x2df44cc845f0426 0xb5c57e8799089a 0x29a432081d51376 0x2a0410a847e8843)) (q (w 0x4f2210c6410842 0x16ac4cc41b38366 0x1ae455b8cc108ff 0xb5c7a84aa19466) (w 0x351c2988ef685af 0x8045e5896111ca 0x1ab45744b579ea2 0x16ec6ce86289933)))) (q (q (q (w 0x3bca314c6410c86 0x32ac64c47378e6e 0x35545708a6908ba 0x117c3a287470eee) (w 0x2a84144879910c6 0x2d5c4ee82d715fa 0x117e7a887bb0d1a 0xefc10586330841)) (q (w 0x1c8a210cf5108be 0x123c57483190d5a 0x2e7c58988b7113e 0x28f473781db1126) (w 0x3bdc2f485211376 0x10843208af30c1a 0x11741e88a811542 0x2d5c4ee82d715fa))) (q (q (w 0x3d441df8a69069e 0x108622f83cb149e 0x39bc4b88b9f21c1 0x26ec51e81d50426) (w 0x2a8421090b10c86 0x2bf422e83d11502 0xd3c5ab89dd05ae 0xf2c52783bf14d2)) (q (w 0x4454523442188be 0x181c52346338282 0x117c85786330c7a 0x18ce2108f510f32) (w 0x3ec4dd90730719 0x2d3c1a78a911aa2 0x18cc31885150c6e 0x11747a887990842))))) (q (q (q (q (w 0x29a45408a4f0f1a 0x117c1df83d10796 0xb5c57e8b5713ba 0x314c3ab8a3885af) (w 0x2adc16b847e8843 0x1c9406f850c85af 0x240c43f88a1173e 0xebc6eb40df914a)) (q (w 0x178c2e5445f86b2 0x16a455b416382c6 0x22a445f828a8c63 0x18ce6dc8b788517) (w 0x1e2a31bc4e51d69 0xc9c7364a478996 0x2bce2338cee949f 0x20423f5c6f50fd5))) (q (q (w 0x2c25a7c7d10c3a 0x1541a18085009e 0x2de61fb8b9896af 0x1d9c619840f16f5) (w 0x3cc0759064881f 0x7544f74c5386b2 0x33be3a08ea29933 0x2b525f5c35917d5)) (q (w 0x18c457c82d71802 0x1eac5e1911c9a93 0x14725e1c44b0f0e 0x1baa6aac0e5069e) (w 0x210a179c2f30a4a 0x439a375c3fd06aa 0x7ec6a648438686 0x319629d8c649a9b)))) (q (q (q (w 0x6ca6b7c7411019 0x177c5a141b38e8a 0x177c7d74b438ed6 0x2bbc2738ed29b3b) (w 0x22fc3f74dcb89fa 0x13cc2f747ef9296 0xc8475989b68bdf 0x3d6a6ebc7690816)) (q (w 0x12723f7c8290fde 0x127648884f10daa 0x3f0a488c085126d 0x38d626f8de78c1a) (w 0x2da727c0ef2059 0x1f141c44e57810e 0x113413286971a0a 0xa1a73ac92f1152))) (q (q (w 0x1c40e94287809e 0xa6c08b812107ae 0x15e29e805683a7 0x37d405c85190125) (w 0x321c2118bb30622 0x3c41e189fb1d4e 0x3ac835821101e6 0xf0c4fd821119f2)) (q (w 0x12a472e84ac99f3 0x39761e18fbc9beb 0x397473bcee71589 0x176e3df85da9cbb) (w 0x97c45488811c25 0x106e20d87e89c27 0x39473cc4131f41 0x12b47448cbe9d1f)))))) (q (q (q (q (q (w 0x321c0194e89876e 0x3a562d58aa8990f 0xd3c2028b5d06d9 0x179c7354b5d81ca) (w 0x109c0194e998bc2 0x142e2858c76884f 0x11341328727024d 0x31de46b85768e4f)) (q (w 0x9f632386a704f9 0x1f1c1aa84551109 0x73c0c68ec4910b 0x170a0c6c09f03ee) (w 0x7de3a2874d0762 0xc24751c5570171 0x211c1458c329d4f 0x381e30f8e068517))) (q (q (w 0x28e2757c1112229 0xd5c3fe4a398236 0x2184187867a8ffb 0x1eec08c87410e8e) (w 0xf441978bdb152a 0x25c4b1432f88d2 0x3ec44b84430aae 0xc2c1b48e890c52)) (q (w 0x34f42c78aab042a 0x8dc4e7855b0c02 0x177c2098af31552 0x1d1c4df8b890f7e) (w 0x2ae44d68575156e 0x39f485690331b56 0x26143d4879b065e 0x34b455889f7026a)))) (q (q (q (w 0x1acc55686b91446 0x7a04bc3d10f76 0xa8c3b8831913da 0xc2e1e8808f042a) (w 0x82461d90cb1359 0xfdc25384af0886 0xa8c3b88319003e 0x129e51182650f22)) (q (w 0x129c5c4907d1701 0x34b455787a90616 0x2ab435c8a230d1a 0xc2e1e887bb0d66) (w 0x35541b884c70f15 0x8dc4d685750826 0x2e2420c8ab7069e 0x36a44fe875f0ef2))) (q (q (w 0xc2c55c8b470f2a 0x288c556809714b2 0x1eec55786b90d66 0xf443d489f71a5a) (w 0x26242ca8b80812f 0xcc1e287790f52 0x291c28e430b812e 0xcaa1b8c34f0e4a)) (q (w 0x3e344f8406180c2 0x1e5482c8065195a 0x42fc1f080608657 0x7c14986bf05b2) (w 0x40c415182dd01be 0xd3c3c482370d26 0x1d04821406184ca 0x3841b842d98e8e))))) (q (q (q (q (w 0x129e3118b6487c3 0x182263c70d0fb5 0x1acc5578aad0ee2 0x36e475040618d5a) (w 0x25c2d389888a3b 0xdc41118a228ab7 0x2bbc1628aaf155a 0x262455c80e10f2a)) (q (w 0x1472300c0970616 0x34841da84691402 0x1e5419583b909b6 0x18044fb8ab914b2) (w 0x42ca195c30b06ce 0x79c4d643b5812e 0x258c6168d510272 0x2c7c2ab909701f6))) (q (q (w 0x2ff44e78ce911ca 0x224c44d8b1310b2 0x352c3a28aad0e4a 0x2aa4070816b0bee) (w 0x88c5118061076a 0xc2c4c4848b069e 0x156c555832b012e 0x34ac2fa880283cf)) (q (w 0x14440ac815b0366 0x6045ba817d1a96 0x2c9c47b88451552 0x226444d88b103ae) (w 0x444c16889cf1126 0x110c23284670f12 0x288c7508aaf046e 0x2a1481982231a5a)))) (q (q (q (w 0x36e41fb89f3155a 0x1efc3b683671a42 0x136c4d685df01b6 0x1e6c38a8ab713ee) (w 0x8dc88942d18772 0xb4452c43b59446 0x26241958aab03ce 0x79e04b830b0ab6)) (q (w 0x40cc5a3806114b1 0x1eec1118a230916 0xa4c6ab813885a3 0x226444d887f10b2) (w 0x85c4d68c2d076a 0x288c11b81d5041e 0x14462d38aaa8657 0x3841b88a590656))) (q (q (w 0x2ab4168873f0e8e 0x1eec557868d0d66 0x79c1118a231a5a 0x3a447e242d1812e) (w 0x3ec07f8aa9094e 0x37c72c838f139e 0x2ab455c82650f22 0x1ab43598061155e)) (q (w 0x88c511848b0f5a 0x3fe1dc8a59069e 0x39644e782050a21 0xd3c132879101be) (w 0x2c545fe40df955a 0x176c4d681f9139e 0x2ff2195c34f1036 0x26b44e783b516a6))))))) (q (q (q (q (q (q (w 0xcac555820f040a 0x37c5578aef1572 0x88c5118aad046e 0x2cc407e844681bf) (w 0x26b44e78c2d01b6 0x7541078205042e 0x1e6455440db869e 0x36c555859b0f62)) (q (w 0x296407f80df0eee 0x88c51182d10772 0x2aa206dc09703ce 0x2ae206fc595105e) (w 0x37c03080ff1946 0x122c2ca8aa90f32 0x2adc1118a2313ee 0x42b452c406181b6))) (q (q (w 0x262406d8ab700c2 0x58a030c30b012e 0x228c58540db8c16 0x186454840df97fa) (w 0x177c5fb40ff8f3e 0x58e3b38e8f0826 0x7260e685410391 0x360a0f3c26f0bf1)) (q (w 0x18cc87442238c1e 0x11943d38e190742 0xc2e2d6897485a3 0x190a195c5ad0b65) (w 0x2b221dac6410b76 0x164c4d744478b26 0x13c02683a0894f 0x154468c8efc8a23)))) (q (q (q (w 0xd0417885651476 0x44541688b83212e 0x352c690891902a2 0xedc38b811d190a) (w 0x2aa43d38187042a 0xe1c38a89f70b26 0x1476723803285a3 0x104411082db06d1)) (q (w 0xb6e26c8aba8443 0x1c82208c5a51319 0x16c0e845419202 0x176e2d88c0a8ab7) (w 0x3a300c3990b11 0xb5c56a4633899a 0x15ce2b989a48cf7 0x190a386c5ab14b1))) (q (q (w 0x1d5c84847178aa6 0x137c3068d110b0a 0xefc1dc89828fb7 0x225e205888c90c3) (w 0x228e10580f11de1 0x18ea2e3c4510b8d 0x22c630881291226 0x26ba489c61120ad)) (q (w 0x11e46b049ed89b2 0x27ce65b894493e3 0x6624fbc5ab1359 0x2e9c4c64a018b82) (w 0x291e52e86ad19b6 0x3847728b5b06d1 0x2a4e5498aba9523 0xca54ac5ab1319))))) (q (q (q (q (w 0x1ca44c147b98f72 0x35441f9800e95e7 0x1a7c26284ee962b 0x3a598c98f1312) (w 0x20d25a3c5e90bc6 0x253c4bb869f08a2 0x258a5a9c5ab131e 0x8bc5a989891522)) (q (w 0x172c0c28183007a 0x18e42a884cf001e 0x7541068079168e 0x3b6c2728b150252) (w 0x1d143418a970dee 0x20744a487410e86 0x1e5c2588af3080e 0x373c01982890012))) (q (q (w 0xe641dc83bf0d5a 0x162c4fb403d9a5a 0x24ec42d88c51662 0x151c2e687e1127e) (w 0x86461686410c7a 0x25da03ccaf3080e 0x304422889cf0b56 0x18e432085cd03aa)) (q (w 0x135476d80790aae 0x5ac0948743152e 0x207420387bf01f6 0x1ab46e7803315e6) (w 0x36d488540798962 0xee41cc803d00f2 0x369a01ecd2d077e 0x1cdc627407997e6)))) (q (q (q (w 0x236c1b488f71136 0x177c11b841301ca 0x335c0b581308307 0x4c6004800b0ef2) (w 0xf540c2c5ab00c1 0x162e14484cf9302 0x18f44d2854b168d 0x31d476d81830c82)) (q (w 0x1eec2c5814114b2 0xcc4a487431d6a 0x12c401e8a5f0262 0xa2400487970d5a) (w 0x390416b403d8ed6 0x21744be403d807a 0x162e1df83bd0263 0x26022e5cd2d007a))) (q (q (w 0x286c83787378e1a 0x29aa01ec03d0b96 0x172e01e89490a92 0x330a42dc5ab1335) (w 0x1d0c6968441077e 0xf601e85cb1292 0x110437a87510931 0xf3c1e284ce8933)) (q (w 0x18dc76d8d44879f 0x424402d84bd0222 0x34b40a089490e86 0x1e5c4f5873720de) (w 0x133e523803d0d5a 0x24842e5c5ab1285 0x1bdc06881230c6f 0x1d0c54b868300b6)))))) (q (q (q (q (q (w 0xefc356803d0f2e 0x133c69689490732 0x16ac4e7403d948e 0x133e40e8e2881a3) (w 0xf424485952215 0x1cde52386ad1b9e 0x344462c1df2169 0x101c0708cc3103a)) (q (w 0x161c58f8af30bea 0x20bc3a2875f05ae 0x122439b816b04da 0x373c0198797007a) (w 0x34b41dc86ad148e 0xc5417980b684db 0x155c39087230842 0x7544a783191316))) (q (q (w 0x124c24b849112aa 0x207450588b7128a 0x131401987d9080e 0x25f4258898f0d3e) (w 0x12244bb8451077a 0x1ab45238dcf007a 0x17ea179cd2d10c2 0x5aa210c77502d6)) (q (w 0x16444c547379122 0xb5c17987371123 0x373c01e84890842 0x190a179c6ad148e) (w 0x26221dac3b520e2 0x9b4577899b05e6 0x291c6e7803d0912 0xbce386826d8d5a)))) (q (q (q (w 0x10862a885e92161 0x296c3ed91151dde 0x31d40c18591134a 0x390401982d714b2) (w 0x26048378cd71436 0x9b452f876f05e6 0x12c43cb8a47007a 0x9b6604803d8d5a)) (q (w 0x27ca179c6ad2026 0x262c4308225080e 0x206c1df897d131e 0xefc2eb85a71336) (w 0xcc2588f510f76 0x1dd4179826d1b9e 0x1d0c50286ed0882 0x1802112c6ad007a))) (q (q (w 0x9b401e87971826 0x369c59487fe85e7 0x17d422185d71986 0x101c41485870756) (w 0x4a46be89ce8c03 0x2bcc30091190bb6 0x34b41df83b905e6 0x9b46e780330f2e)) (q (w 0x11043af87470e8a 0xf43a18a050dda 0x266201ec2250d5a 0xf455b85ab174e) (w 0x2524356826d0eea 0x1bdc26f807a807b 0x2b242c88ab880f7 0x9b62688f54844b))))) (q (q (q (q (w 0x3852179c4b115c5 0x1ab43ed8d510842 0x1e5c2d18ad70416 0x26f4112803d070e) (w 0x2ae42628cc30306 0xbce17982890ee6 0xbce1798e4115f9 0xbcc51a906f10b5)) (q (w 0x1de433a42f39572 0x135e2f584d68843 0xcc3bc8a0d0449 0x1a425f422585e6) (w 0x892179c14b1c9e 0x101c7b8460195de 0x1bae22286ea8ceb 0x40e24882f90205))) (q (q (w 0x2c9c34186ed12b1 0x369c602893504ba 0x164403047378f7e 0x1ffe2d180608fb7) (w 0x34b242dcf811315 0x236e4c5886187a6 0x236c2c888611311 0x25562e6873691b7)) (q (w 0x3b1a4f5c04716b1 0x1ac440e82250a92 0x22a44f58f9e8a93 0x18b40228da7127e) (w 0x101c3b9878d089a 0xe344f5838a93e7 0x97475249eb869e 0x28167cf8c3f01f6)))) (q (q (q (w 0x3542505c8611815 0x3eac4ba8c5d03aa 0x1cdc2a885df0ae2 0x1d0c3a2854118fa) (w 0x3ef4505898d17f6 0xd3c35883870f2e 0x101c01e844d0ee6 0x26642a484210066)) (q (w 0x150646d88611c82 0x2c5c1b685711b4d 0x25644a58945108e 0x15243df85410dda) (w 0xd3c7208999080e 0xf421080330ee6 0x34b2210c60110c2 0x108414487a916c2))) (q (q (w 0x352c87c83b48843 0x60c4ba820f1aa2 0xcc4c4898f098a 0x25f44c68c1d0962) (w 0x15063b58421125a 0x34b403083d11121 0x390433d45418a82 0x25222a0c5410a93)) (q (w 0xf52358c0330ef2 0xe1c4a487bb0ef2 0x150421086ad007a 0xe343fe838890c3) (w 0x38423fec387018e 0x164453848918aa2 0x1d144a448db94e6 0x29d44e488db1dfe)))))))) (q (q (q (q (q (q (q (w 0x1e5c112844d08ba 0x1de421a48db807a 0x236c2218498886b 0x342224cc54110c2) (w 0x1b52434c8691166 0x243c15c831b201e 0x143c29788af184a 0xae65a087fb0b6e)) (q (w 0x24fc4a58da70fbe 0xcc1a7876d0516 0x31c3cb866919ae 0x2b3c24c8861070e) (w 0xf43c68421144e 0x150453a881d0f7e 0x16de3568aef044a 0x101c36accd70065))) (q (q (w 0x21843cb86ad0b6e 0x3fd22dbc54114ea 0x16dc2a448b384c6 0x16de73789b28a93) (w 0x369c71182b91dad 0x2074145893f1296 0xe1c063878d0f7e 0xae63b68407069e)) (q (w 0x128c61285b91105 0xae430045b98a5e 0xf424c8e410cf6 0x22a483a48db8cd2) (w 0x182c4a58a251386 0x17d47b38b410c0e 0x42c47a3863d0aa2 0x177c2e68b710416)))) (q (q (q (w 0x8943a1881d0e6e 0x1ab46968aef1292 0xd3c203876d11b6 0x19ec01e87970f52) (w 0x108443085491c82 0x1e3430048db8d62 0xaf4637490f807a 0x22ca22dc90108b6)) (q (w 0x30ec392884b0502 0x31c4548847217e 0x8dc3b6834f070e 0x3ff4517863c8503) (w 0x15ec53948b3934e 0x2c4c1c680fb0b0e 0x22cc20982ab1126 0xa044a588030bea))) (q (q (w 0x1d1422d86ed0dee 0x2bbc4a482250e86 0x1e5c32586ad1a5a 0x1f6453d8499070e) (w 0x2874487803d069e 0x21842a4842111b6 0x12c453b42818a82 0xa062a088db0502)) (q (w 0xa0614087bf0c01 0x218414090c91a59 0x3904540428191b6 0xa062a088db0502) (w 0x1266538845b8b46 0x1262258c1171c49 0x176c1404499925a 0x12644c180610932))))) (q (q (q (q (w 0x262c2c782808933 0x15260fe8a088a83 0xcc2bdc44d0571 0x1ab45778cd7044a) (w 0xf43cb86691452 0x21863ec84990842 0x131c46dc3cb1ab5 0x423c6b6809b0172)) (q (w 0x1ddc32386a91e76 0x108401e83870f2e 0x150443081fd0502 0x21862688d5e898f) (w 0x191c210824d04d9 0x9b446d825284db 0x94a136c42110c2 0x1aa4210879719ae))) (q (q (w 0x201c402886890c3 0xd942b48c5b0fae 0xe1c43082c1049a 0x441408f3b007a) (w 0x339c6af436589ee 0x1e5c847826d06ca 0x1f64210803d070e 0x1aa432387770a82)) (q (w 0x423a136c2811e76 0x1aa479d826d0012 0xf41c387970c8e 0xca1b2c2810842) (w 0x1fbc30045699ec2 0x131c1b28a2912d2 0xa0401e84990842 0x131e2cb8aac86cb)))) (q (q (q (w 0x2ab22cbc61d1885 0xec136461d8b22 0x1ddc3858f330cbe 0xa0479d86a90c8e) (w 0x335a136c3650c3a 0x1aa42a083658f2e 0x35f415c89c28cbf 0x894226865f0066)) (q (w 0xf433486470882 0x1f6424c82810842 0x9b6140826d098e 0x131e136865f1579) (w 0x19a4220857b0449 0x131c01987d9007a 0x9b45128abd0c8e 0xd92136c4990842))) (q (q (w 0x8dc86a43658d5a 0x7941b28033069e 0x150414088290896 0x12642108a2504da) (w 0x14cc7354365807a 0x165c37a8cf30e42 0x403c11283191886 0x20a43ec86690572)) (q (w 0x1084512826d0502 0xd3c356836513a2 0xd9624c8407007a 0x110c22687eb0449) (w 0x1ab424c8281007a 0x11041b286d48883 0xd962a087970d5a 0x252c51688bf0205)))))) (q (q (q (q (q (w 0x31c7ad862d0572 0x101c41487d9070e 0x108401e86690c02 0xd9413684990502) (w 0x1e5c35686d50882 0x1f642bd41038a82 0x2e6c22d898884db 0x25521b2c1030d5a)) (q (w 0x3a46ff819b0eb2 0x152405b84f50386 0x393c2aa80871d7a 0x1ec4b081171ece) (w 0x25f44e189571342 0x19a431682b904ba 0x1f6424582cb0f2e 0xd3c3b486ad0206))) (q (q (w 0x7cc0f281d51352 0x20a424883190926 0xd9401984070502 0xf421084990882) (w 0x141c18085b88337 0x3d9c58487fb202a 0x1ec4b08b27173e 0x25f44e188b5116e)) (q (w 0xae40cd825d145a 0x1e343df80450c5a 0xd3c2038aef044a 0x31c33483650066) (w 0x1f6401e8421070e 0x40c24c82811052 0x1cda022c4410d5a 0xae451486470bae)))) (q (q (q (w 0xcc1a784070eda 0x10843cb86691736 0xa0441487d9007a 0x110435681030932) (w 0x18041408c0b008a 0x1146008280808b 0x40e2628a22808b 0x438a022ce410089)) (q (w 0x3f64519419b801e 0x10344d741c3943a 0xb94049422594e6 0x1c5a049c0b90166) (w 0x166c8804281841a 0x66e00a819a8573 0x112102c20511c9 0x206c53a42e58b4e))) (q (q (w 0x1845384365903a 0x11060c280448843 0x3e442e681d50c79 0xd3c203844d0e6e) (w 0x3ec394878d0eda 0x37c068445b8b0e 0x116e22d85f50c22 0x1d1422d881d0e51)) (q (w 0x1e5c35689490e86 0x19ec3588045007a 0xf630084411c82 0x2aac220c5ab0089) (w 0x2aa201ec2e5007a 0x11201ec03d0882 0x3b2a01ec03d0b2a 0x185c55f89d10f22))))) (q (q (q (q (w 0x17dc2bf40458c1e 0x2c4c0228aa91d8e 0x108420387f11126 0x16541a7803d0fb2) (w 0xb5c3ca8b350066 0x26241de8a591f6a 0x140a022cfbd1982 0x6ca172c60f0f2a)) (q (w 0x183c3a0813d2012 0x11635c80448883 0xdb222dc3c90065 0xd3c0138da702f6) (w 0x2af20bdc40d0eda 0x37a24cc9d50c22 0x20bc5be89cf103a 0xcc2ca8aa90c22))) (q (q (w 0x3ef41de83c914b2 0x11455c86b90bea 0x184538906f1312 0x13cc2a58c64808b) (w 0x2fec417813d0366 0x165455487990d72 0x1163258045007a 0x18e4320820b0be5)) (q (w 0x262206fc4fd09e6 0x2aa2022c04520de 0x41bc4c485950bee 0x3e42022c045155a) (w 0x3f6a1dec44d103a 0x113462e43c983d2 0x1e6468944c7869e 0xa062f482808a07)))) (q (q (q (w 0xca299c8431da1 0x11047634425884a 0x25f22a0c795007a 0x289a2a4cf8b030a) (w 0xf4220857b8b46 0x28922bfc0610f2a 0x166e03085978b22 0x15262cd857f0a91)) (q (w 0x15fe3cc86550f61 0x289a1e2c3c50065 0x6145b0459b8ffe 0x4c22dcc48b0f52) (w 0x200a300c59b042a 0x224c1ef8b271a56 0xdb43698e930aba 0x104c6c9871f1792))) (q (q (w 0x35fc4d0870701ca 0x154432185210bd2 0x11741a78f670a0e 0x1efc50d85f50c0e) (w 0xcc51989bf0366 0x307479088631a96 0x25f42c88a250f32 0x1e244f18a1f030a)) (q (w 0x28ac3228549146a 0x28a4300876f007a 0x1842cd85b91e3e 0x18446a581b28a93) (w 0x157601e879910c6 0x18042a489c30b2e 0x15262dc859b00c2 0x166e265823d19f5))))))) (q (q (q (q (q (q (w 0x1aea300c1171efd 0x137c62f871f0dba 0x37dc01945318a62 0x28c42d48a228cab) (w 0x1da354c5490cbf 0x2ea356c0b91da2 0x284c77546b18aaa 0x82c3078d810c82)) (q (w 0x1aee08d80ff007a 0x135458c868d0ce1 0x3ec6c08d990afe 0x2f34514838d0c8a) (w 0x224c2fb860f1626 0xd3c66f8f71144a 0x10d43c880330eda 0x28d401e87951456))) (q (q (w 0x209c40e8a271462 0x165a338c44b1052 0xf45ed8a230882 0x284c7b345978f2a) (w 0x46c6a58dcb0c1e 0x5045118591144a 0x179c06746d58b2e 0x288a067cd4b1ece)) (q (w 0x1c5e512870b8b22 0x270c4d080e50ce1 0x1c3c2738bdd0d76 0x15fc58c853b1436) (w 0x1b545918585077e 0x101c51a860f0b2e 0x152450e803d103a 0x1e6409884350066)))) (q (q (q (w 0x56444145978e2e 0x2534443882b0f8e 0x25fc080882d1066 0xc945898bcd071a) (w 0x2d742cd8893063e 0x112c07284051cde 0x19144e189571342 0x75410082130416)) (q (w 0x287c2fb80cf1452 0x28743d4862b145a 0x3834346842b0a92 0xd3c01e8a2b0f22) (w 0x165c5198bcf1436 0x4c421a80330ee6 0x3d9a18fc7170f32 0xc9630789c517ae))) (q (q (w 0x20845198a350856 0x165e18f8a31104e 0x165c338c6a91439 0x19c641386708b2f) (w 0x28cc26c85971449 0xc7e18f8a310ce2 0x165e37e8fad101d 0x1f2c40790cf086d)) (q (w 0xc7c6078a268ce3 0x1aa63b68840863f 0xca078c0f10065 0x7f481646bb993e) (w 0x13f430c89468dab 0xd761ae80328e1f 0x73e0e78bb30161 0x3722390c9390065))))) (q (q (q (q (w 0xf0c01947298e82 0x14d629a88cc8787 0xca217c42f0065 0x904019424b8496) (w 0xf2e1e580328483 0xca39bcb0f0065 0xe04019437d86fa 0xea61d480328703)) (q (w 0xca3accb050065 0xecc019437f86fe 0x105e20b80328767 0xca211c4230065) (w 0xdec01943838706 0x1e5e596803286f7 0xca3d8cb070065 0xd9c07c40f581ea))) (q (q (w 0x3b6076803281f3 0xca075c0eb0065 0x1de401940f381e6 0x1df63be80328ef3) (w 0xca3bfc77f0065 0x91401943c7878e 0xebe1d78032848b 0xca1d8c3b10065)) (q (w 0xd9c21f435986b2 0xd6e1ad8032887f 0xca20ec41d0065 0x91c019441f883e) (w 0x9361268032848f 0xf62128c2510065 0xd9c1ea43d986ce 0xf5e1b383d687ab)))) (q (q (q (w 0x962129c36704a5 0xd9c12d425986ce 0x10ee1b3843a84b7 0xca1bcc3790065) (w 0x2cdc01944338866 0x1fae63c80328faf 0xca3f7cc9d0065 0x30dc01947f19912)) (q (w 0x20166e880328fff 0xca403cd230065 0x371c019481b9aca 0x20b664a80329057) (w 0xca420ccd90065 0x368401948619862 0x220e6c8803290d3 0xca46dcd8f0065))) (q (q (w 0x35dc01949019ae6 0x24b61b38db8921f 0xca49cce010065 0x373401949479a4a) (w 0x253654380329293 0xca4aace190065 0x3a5c01949579c8a 0x270e716803292ff)) (q (w 0xca4f1cd170065 0x365c01949f993f2 0x282e71f80329413 0xca506cdf90065) (w 0x3a740194a1f9d5a 0x28b672f80329457 0xca50aca150065 0x3e9c0194a2f97c2)))))) (q (q (q (q (q (w 0x2a1e7a28032948f 0xca23ec47d0065 0xd9c21c4a979fbe 0x2bbe6fd80328873) (w 0xca473c8e70065 0x3c440194b059e2a 0x2c3e1b38e82960f 0xca58acbe50065)) (q (w 0x22f40194b239d0e 0x2ca66938032917b 0xca491c3671245 0x2b0c01944818902) (w 0x2cb661380329587 0xca598cc8d0065 0x3edc0194b359b2a 0xa361468032966f))) (q (q (w 0xca5a9c36718d9 0x40740194b59a022 0x11d623a803296b7 0xca5b2cf750065) (w 0x40140194b719fba 0xe161c2803296fb 0xca5c0cb8f0065 0x2dcc0194a6594ca)) (q (w 0x2e26824803296e7 0xca5c7d04d0065 0x2e2c0194bc99aba 0xb9e17380329717) (w 0x15d25f0cc9b0065 0xd9c174457586ce 0x1a26344803285d3 0xca21bc367086d)))) (q (q (q (w 0x2cfc0194be59f06 0x4260848032967f 0xca5fbcdaf0065 0xd9c7aa4bfb9b56) (w 0x304665d803297fb 0x333a5cdcb9b0065 0x2b740194c1386ce 0x307660e803295bb)) (q (w 0xca612cf250065 0x3240194c279f92 0x30c61b38d308193 0x12222e1c5c30065) (w 0xdd4019448986ce 0x2fae5f5803286eb 0xca61bccef0065 0x314c019445f88be))) (q (q (w 0x313e6fa80329887 0xca629cfcb0065 0x39740194c5b99f2 0x74e1b381d298bf) (w 0xca0fbc1f70065 0x228c019427d84fa 0xce21a80329147 0x29121b3c3670ce1)) (q (w 0xd3c7be4435838a 0x29165878f228ce3 0x1fec584852f0c09 0x116444546058f7e) (w 0x20e442a810b08a6 0x47c48a4007800e 0xa841414855824a 0xa860a883a709f2))))) (q (q (q (q (w 0x136c2628183135d 0x2af435c8a2500c2 0x2e1c402875f0eee 0x2ee47f58ac510b6) (w 0x2b1c24589fb026a 0x4fa26dcabb0e2a 0x3c704413f8ece 0x3a34342475f802a)) (q (w 0x2f92402c79104ca 0x10741c1488b9702 0x1cb43634be586b6 0x225e1fe88968d8f) (w 0x3162632c6231c5d 0x343c69d4c5984ca 0x1d62636c7691c7a 0x2e0c4904c6f8762))) (q (q (w 0x1aa44934c758596 0x1efc74046a98f56 0x174e2e98b3c98f3 0x383259ec1fb07e5) (w 0x3aaa174c2e90d66 0x31f65e6838b0e72 0x322649789251152 0x323607983c706f5)) (q (w 0x1e7c3e886191019 0x145e26c8516992b 0x74a64dc5a914e1 0xe020e9c03d0c22) (w 0x4f443885850282 0x150c08e81f68283 0x13543378eba90e3 0x1cfc3a783808cdf)))) (q (q (q (w 0x1dac2098d8a993b 0x9943c88c88993f 0x110c7fb8e509913 0x328e4928c89179a) (w 0xcca656c4a71371 0xb0403a85530112 0x2bdc05588ad1516 0xd847ca8efd04f6)) (q (w 0x445454f85651476 0x4740a88c851232 0x2b4c4cb8215076e 0x1e9c50785a30b56) (w 0xcce50081a28113 0x3c62044c1a50111 0x1e9c1ce827904f6 0x155c356427b8eb6))) (q (q (w 0x299c0448ac4873b 0x4141c740898b22 0x55c061426384c6 0x13f42f98f468187) (w 0x14547ae44f389e6 0x190a456c60f119a 0x13d2500cd4b20f6 0x262a57bc0ef01d2)) (q (w 0x262a65dc18507a2 0x9943164cc18b4e 0x101c1e5881a8c5b 0xfdc0d185eb158e) (w 0xae105802b005a 0x333e1e58c9d0065 0xe0266bc3bf1e3d 0x30fc60683cb069a))))))))) (q (q (q (q (q (q (q (q (w 0x337e2b08ac899b3 0xa5443c8b1319b2 0xc9c66b8a5b04ca 0x17c3bb803d157e) (w 0x32ec78f4ce7944a 0x1a646738a7319d3 0x41ac5128aa912ca 0x2afc016802f00e2)) (q (w 0x2b1a673c00b007a 0xdb41fb841320ba 0x9941c788a1173e 0x32c43da8a250e92) (w 0x1e4465d89fb0eee 0x32c61a7803d157e 0x2af41b8906f1449 0x296c01e8abf1962))) (q (q (w 0x26bc3b9862b09b6 0x366c06a80ef18a6 0x32ec48c815301f6 0x18ac5398bb909b6) (w 0x8044a44cb18012 0x60a4a4c153029e 0x1da45fd8aa9098a 0x366c4d78bcf158e)) (q (w 0x54c0a782010416 0x2b1a677d06f144a 0x101420389af1e82 0x1b3c8638cf987ee) (w 0xf2c52d90310f16 0xf455f8cef077e 0x41bc5128cb1003a 0x39ac28c81b899df)))) (q (q (q (w 0x3d1c8588d9b0c16 0x82c2f5814b0c7a 0x41544e841b9979e 0x33242218ac906e6) (w 0x224c589889f187e 0x9943c8834f1cde 0x333a28cc03d157e 0x6e44d7851904a2)) (q (w 0x28946588bcf14b6 0x6e66778abd20de 0x332407d8b5113a1 0x337a305c34f071e) (w 0x22845cf8b1702f6 0x33bc55e8ac10c16 0x41bc51282650f22 0x2b1c658803d157e))) (q (q (w 0x252446d417b8372 0x30124a4c0090796 0x82c66f8b411b7a 0x5ec45489af1296) (w 0x1e44132834f0c16 0x289401e8abf14b6 0x2524203876d20de 0x6e45638cef157a)) (q (w 0x33bc55e8cd71962 0x177c6028cde82f7 0x9941a78519158e 0x2afc78f83bf14b6) (w 0x1dcc4d78405007a 0x23dc8058aa88373 0x6e455e8a4b1132 0x3540778c53135e))))) (q (q (q (q (w 0x32c48378a2502f6 0x5ee004803d157e 0x1d043a38d871591 0x20d45c3844308a2) (w 0x27440d7840703c2 0x408c3ff8a73158e 0x244fd84db179e 0x41ac4b2802f005a)) (q (w 0x1a643158ce70016 0x5ec0388a251552 0x39ea005c03d157e 0x333c0d78771098a) (w 0xf455f800b14b6 0x2894017802d00be 0x339c55e8aa900e2 0x10144d7400b82f6))) (q (q (w 0x1dc43c58c330056 0xf2c5398a5b035e 0x2af40058cbb077e 0x5ec0388ce7144a) (w 0x2e01e8abf003a 0x23dc14980231cfd 0x431c44c878b10fe 0x99481886cf19f2)) (q (w 0x300c24440238d26 0x28940d7802314b6 0x2af4005803d157e 0xca011cac520de) (w 0x173469c402b8e9e 0x235c479857718e6 0x207447f873b158e 0x11340998685100a)))) (q (q (q (w 0x5ee262876f0d26 0x22fc18c81db091d 0x29446f871f13a2 0x173474c85770a96) (w 0x3bb20d7c9af0fce 0x23ec0ea8965117e 0x1f9463986430b02 0xfdc34986cf0e26)) (q (w 0xc640ed86588373 0x303438f89d11626 0x3a6439d854b014a 0xfdc0dc87e7035e) (w 0x1dbc132844d1416 0x5ec37684c5135e 0x5ee55e8a250e92 0x30146d3873b11b1))) (q (q (w 0x5ec56382250bbe 0x1eec3da8aa9098a 0x30944d780d518a6 0x9943b7802b1146) (w 0xf455f906f144a 0x2b242458abd0016 0xae1e5877917b6 0x8c0158bfb14b5)) (q (w 0x1cec63b4023958a 0xae342880511fe 0x34341aa88451111 0xac3778d2b1a02) (w 0x39ac17b86d10b6a 0xfdc6438c6d1a7e 0x13142ef855112ca 0x18a406a8c5b06fa)))))) (q (q (q (q (q (w 0x274412b844309e6 0x201c6278a25184a 0x1844d78c5f17ee 0x1d3c3b487bf0e6e) (w 0x1de41738033158e 0x2c54489fb1582 0xf455f8abd0c8a 0x1a3426d8a5b1976)) (q (w 0x1fcc09a862b10b6 0x7c4fa82a28017 0x2c8378771144a 0x2ee455e803d157e) (w 0x1a3426d8a5b1976 0x18ac0118a7310b6 0x3fd2005cac5026a 0xdc4369845308b2))) (q (q (w 0x40c470b8cab04c6 0x3d4c4e8906f144a 0xcc3a08ac7069e 0x2b241b98bdb13fa) (w 0x296c34687910016 0x29cc26d8cbb10b6 0x2a245608abd0046 0x18ac01e8abf026a)) (q (w 0x2b14674800b958a 0x2bfc5b78cc88047 0x30ac2e6874a8057 0x1efc40e8c0517e2) (w 0x101c3b68cdf089a 0xf2c1a782e9158e 0x2e1c52d82651e3e 0x28943bb803d157e)))) (q (q (q (w 0x1134093417b94e6 0x8c0bd41af84ca 0x2b148378ac50016 0x27cc03c836c8017) (w 0x8e2eb834f080e 0x1c9473f80290a19 0x2ffc55d4029869e 0x111436b417b8016)) (q (w 0x224c5898bcd1876 0x99481890c70da6 0x1e5401941b98f22 0x10cc078837e8067) (w 0xa4e7f5817a844b 0x54a151c35d06fd 0xd5c08542e781e2 0x322460683890092))) (q (q (w 0x128c42982650d2e 0x113449788a9110e 0x3fac0c28ac485d3 0x111614983739316) (w 0x206456b445394e6 0x209457e445995aa 0x2e3222cc459103e 0x16c0da448988c6)) (q (w 0x136e5d7880e836b 0x6ca279c6ff10c1 0x9341c141b38e7e 0x182e3b38f768a33) (w 0x1ee2314c7951485 0xfe485b46598f36 0x1c5c2fb865e8dff 0x20407a81a28e27))))) (q (q (q (q (w 0x1cde06483748e4b 0x139a3a5c0e113d5 0x140e3cc85030c2a 0x3994164852f07b9) (w 0x17fc30184f087bb 0xf427e85028bff 0x140e20284c689fb 0x2e1c23e8a1b01ca)) (q (w 0x287418f885d12fa 0x11c58e46158a92 0x10ac06740479876 0x352c6a78f66819f) (w 0x1d3e6078a2709fa 0x1d3a3dcc4330fd9 0x16a44be8a310416 0x288c6078a2710ba))) (q (q (w 0x2fcc64f47178e2e 0x15dc39d87331cde 0x4c2399c93d11ba 0x28cc0e1873308fa) (w 0x1c5c4d0876f063e 0x28a40818549143a 0x40e3858a250e26 0xc940ea86151469)) (q (w 0x1dbc0818775019e 0x1c4c51487171342 0x40e3858a2509fa 0x2f3c23e85031435) (w 0x1c4c514876f063e 0x152450e87171342 0x1c2c51280cf03aa 0x28cc1928a350262)))) (q (q (q (w 0x1c5c4d081030bbe 0x33e3858a2509fa 0x33c06e80e508f9 0x1c2c51287171342) (w 0x33e32f8a230af6 0x2b2206ec5e71745 0x3fac005410389b2 0xf34067413189b2)) (q (w 0xc7e01b8fea8387 0x1f1433b432582ce 0x263c2628e68879b 0x1bcc5b08c2d0bee) (w 0x1dcc01e8f211322 0x122c4c485fb132e 0xdc0984325864a 0x614192c3250263))) (q (q (w 0x241420d450380ce 0x283c1ec854b0db2 0xc9409a83870bee 0x106c7908f7a8837) (w 0x106e84a83250a06 0x106c281c5ab1559 0x16ac557441b864a 0x15ee7bd83248a93)) (q (w 0x11451183e1155d 0x106c2bd85ab007a 0x11619285ad064a 0xc96545803d1e19) (w 0xdce26c800b06e5 0x441a1f0c6071515 0x3eaa20dc373006e 0x18562a8857b8b56))))))) (q (q (q (q (q (q (w 0x190a2bdc0450af5 0x15ec2f386df094a 0x184790842b0c2a 0x1141b980370836) (w 0x2ac43618ada808b 0xc7c0c3804486e7 0x131456f4045808a 0x106e5cf8670863f)) (q (w 0x3074252c187220d 0x17ea2bdc131008a 0x4c426c857b1d2a 0x21d422490ea8263) (w 0x1405f82ff163a 0x17ea002c787069e 0x136400540bf8b56 0x1d9c169400b817e))) (q (q (w 0x2fe1c380c7069e 0x1fc45c58655153d 0x283c2408bad0e7e 0xb4e1d7888f06b2) (w 0x1ec422f81e70fe1 0x283c169902701ea 0x2e041d141e7875e 0xb42169c3590f42)) (q (w 0x262217fc9970b52 0x33a224c98f0d36 0x1f047c3457b96fa 0x209c3b08fce8c2b) (w 0x19de0318a4e8cbf 0x8342ab8f0f0769 0x262c71b8b2a876b 0x1b0e4c6820d076a)))) (q (q (q (w 0x25d2379c69118e5 0x113417e470b8bb2 0x175c2ec89ba8e27 0x1d3e2c98a5a8e2f) (w 0x1d8600786331e05 0x87a3e0cfb9116d 0x2c554421f842a 0x5ec660400b8f52)) (q (w 0x2c3e2cabb0f52 0x16c62d880608017 0x6b2399c0e50e65 0x39da04cc6030132) (w 0x1bb450141ad8016 0x203e391871f0d1a 0x11f440fce1b15a5 0x214e23e8ad2904b))) (q (q (w 0x111215bc2b7019d 0x278c4084825904a 0x236c56f485b8c1e 0x1ff41a687391a7e) (w 0x2176576801d071a 0x1a7c56f877f0cc5 0x1a9c18f48758d1a 0x1c6c26a8ee109de)) (q (w 0x151c71983131a26 0x1b3c7498d7f095a 0x229458b88c70fc6 0x1e3443a885d1142) (w 0x299c3df845d0bbe 0x16a457d89db1372 0xc402f80cf183a 0x105c21283f7121e))))) (q (q (q (q (w 0x327442d881b190e 0x1dac006802f186e 0xd3446d821c8063 0x22a45e0838d0f56) (w 0x20643f0893f1276 0x1e3422e85df0f7e 0x2ad44e789ad1572 0x30743b5803114b2)) (q (w 0x216c40d842507ee 0x340178c37193a 0x54c6a4860101f6 0x8541c28c15029a) (w 0x340798825043e 0x2a7a018c4450786 0x8545828c1d0b52 0x85458289430786))) (q (q (w 0x109c1bf421d8786 0x2c14495421f8efa 0x1114018821d0786 0x1f44d188568627) (w 0x219404c817f00fe 0x1f8449f893510da 0x2b5c22c87bf08ba 0x16d42e28a5d146e)) (q (w 0x126c0b982f712aa 0xfdc2118417190e 0x7540aa8acf13fe 0x15943f98ba882ff) (w 0x259c2ef817f16e6 0x7fc5a2831d0422 0x1d94189848b1776 0x38ac523821f1a92)))) (q (q (q (w 0x3ac1ae8135130a 0xc410e83c31256 0x122412b431f888a 0x5ca1c2cc110786) (w 0x2b5c1c282c101fe 0x5fc1bf877f063e 0x84418e89670bbe 0xc4c5dd81ff168a)) (q (w 0x122c09a89850eca 0x87c6a48a471c56 0x87449580eb06ba 0x214c1e18031088a) (w 0xc62228031043a 0x33a07fc345019d 0x14846bf4173848e 0x5fe6438e330c86))) (q (q (w 0x2b7a10ec335095d 0x1a3434f86b7082a 0x3aac2748576843f 0x2f341c587390e76) (w 0x21ec43c88d71626 0x2b9c1178265052e 0x3543bf841506fa 0x3c44dc85df0ed6)) (q (w 0x251c5918b92848f 0xd6c10f824704ae 0x190c16783190a42 0x38cc10e8807095e) (w 0x276c57d878d08ba 0x30740048ab514ce 0x33c028805f09f2 0x183c306801502fe)))))) (q (q (q (q (q (w 0x1b47b486110c0e 0x3c8c08d8151190a 0x4c10a80371a92 0x16a455c421d8786) (w 0x359a123c4ff043f 0x110c1238a57082a 0x33c02884f90952 0x183c306801502fe)) (q (w 0x1b47b485f50c0e 0xdc6a4811b02a2 0x8741e18013042a 0xc62228031104a) (w 0xc20bfc4ed140d 0xd741c0421d8b4a 0x43bc4d6424781d6 0xc7e7458eaa8627))) (q (q (w 0xc610e8fe50061 0x25ba10ec0eb0545 0x47445e42a3960e 0x44408d8a9e866b) (w 0xe161ad83f4868b 0xc6222847d0061 0x11d21e1c6cf0a4d 0x105e67f8aef1e4e)) (q (w 0x108e3a0875506fd 0x2b4a212cd59019d 0x1f6c01844279606 0x33a018c031208e) (w 0x1ae4067406d80da 0x116683780ce888b 0x400a244c591012d 0x25a24dc111176e)))) (q (q (q (w 0x385c44f44a98b46 0x26cc277c44309db 0x106425689a5136a 0x329c1a480cf065e) (w 0x4d401e817f0062 0xf445ed87770422 0x33c2778ae2865f 0x329c16284ad13d2)) (q (w 0x4d41978aeb1ca6 0x1e641e8803d0062 0x2b43d4848902f6 0x14dc21a40ad8422) (w 0x2464037890b1482 0xdc448f432f8422 0xbbc19788d11706 0xf9c522849b059e))) (q (q (w 0x5e40728745125a 0x3e2c06784af095a 0x329c1628349015a 0xf40bf83d10062) (w 0x5ec3cc87d9026a 0x2b610887a90912 0x106426281831361 0x5fc2208da91596)) (q (w 0x1e640188773026a 0x33c3bb87bb012e 0x12a47c5803d194e 0x1ea4244817b07a2) (w 0x8dc0318e7a8423 0x2b8c6e9897314d6 0x33c4df821115d6 0x3e2c3bb8ca7015a))))) (q (q (q (q (w 0xc43b983d1007a 0x25c3d4848902f6 0x39c5e6850c815b 0x402c84282dd11e2) (w 0xcbe2f487f48423 0x26d427e8d4b064a 0x60c18e8211159a 0x2b40188773007a)) (q (w 0x12240bd8ca7019e 0xc7604b84c50f52 0x60c777832f1349 0x297410a84fd1a96) (w 0xc43b984c5063a 0x329c4df80cf012e 0x5ec1e88f8b007a 0x106a18ec7a90912))) (q (q (w 0x227c4d988a10826 0x2754321845d0bd2 0x15746a58c811bfa 0x2b2c6a0821509fa) (w 0xc43b9831d2116 0x1eec3cc82c5015a 0xf465389bf019e 0x12240bd83d11f16)) (q (w 0x25e04b85a30f52 0x2b601e81111bd9 0x23ec4788bcd05a9 0x26fc5708e7f14d2) (w 0xb1440a8f8b019e 0x43fc5748af1194e 0x25c28b817b0f32 0x1ea401e80310ee6)))) (q (q (q (w 0xacc067409787a2 0xf043a88d748567 0xbe443b42c58c3e 0x2b2c34d8aaa85f3) (w 0x4741d88868863b 0x188430d852a87a3 0x73404d90608833 0x14bc251441b83a2)) (q (w 0x3294244c959086b 0x189455d449b8e6a 0x12a60ef81f113a2 0x19cc1d1826f0fe1) (w 0x2c2277c3af06b2 0xc344e6808100de 0x32fc1d18119021e 0x16a4086450d89de))) (q (q (w 0x1432086c0f10762 0x20b42e187f1175e 0x4344ed87790ad2 0xec4532895301e2) (w 0x1fcc1ac83871056 0x3cd2086c2cb0f42 0x248423a8081005e 0x2d6408f87ff105a)) (q (w 0xecc4fc86bb0746 0x11ec3d083590ef2 0x265c51585b28a1b 0x26c14145218a1a) (w 0x188c50c81d1057a 0xeac2d9852b88f6 0x11ec16587a106b2 0x4a42d9452f932e)))))))) (q (q (q (q (q (q (w 0x265c29083af0a5e 0x30844a78cfd0a1a 0x7b40f281f3021a 0x43624582cb03aa) (w 0x265a286c3b317b5 0x1282290c59317f6 0x14be1ac86551b1a 0x4a4290c5211315)) (q (w 0x120446483aa8a6f 0xd6430b847b0a6e 0x4344c687a103aa 0x151e2a98e568a6f) (w 0x204c30486131f56 0x3cfc141830f061a 0x15763d083590756 0xa0c4cb83b3074d))) (q (q (w 0xd642ae847902ce 0x37c22aec9750f42 0x265c3f783b305c2 0x2ebc0b3842f010a) (w 0x522b4c7a106b2 0x16d67b98557187a 0x31a4167838502d2 0x15413c87f116ae)) (q (w 0x15742b483ab009e 0x122c16587a106b2 0x4ac290416992ea 0x76c0f0894f02d2) (w 0x4344c6853712ee 0x4444199427983aa 0xcce160842f010a 0x265a290c5570165)))) (q (q (q (w 0x262c286855d8b26 0x1de42ae450d8246 0x2484091898b0a1a 0x148629080810a1b) (w 0x2f9c1c18a630fe1 0x342c040802f0c1e 0x1e841ac85210a1a 0xb2c1998baf131a)) (q (w 0x31a40518faa8a1b 0x183c70e85218fa2 0x3872045cd0b0116 0x32c63f85210c9e) (w 0x143418a808b1242 0x5a413c8b590666 0x263424582cb03aa 0x253c0ed8975021a))) (q (q (w 0x22e29b897703c2 0xb3c49080cb0709 0x9bc19987b10846 0x2e04169875909de) (w 0xebc4ba87a116b2 0xcec1208c2682d3 0x9d403583a3175e 0x253c04583af02d2)) (q (w 0x14dc4bb81db03c2 0xb2c3d081d506b2 0x34d44d7406b8916 0x2742045c3b119ba) (w 0x22c0ed8cdd1a6a 0x75415e82411712 0x2732045c0730762 0x2b740ea81db160e))))) (q (q (q (q (w 0x20ac0458869021e 0x1ac24582cb0762 0x9143ff8cac82d3 0x33d47f141098212) (w 0x1cc49584fb068e 0x9e4079810884f3 0x21a41d1810f02d2 0xd640458baf07a2)) (q (w 0x43424582cb0f42 0x1ac56e83b11056 0xe7c2778cac8117 0x5243ff9029023a) (w 0x3cc1228071191a 0xec43d081d506b2 0x24cc0f089cc8213 0x43c075814c821b))) (q (q (w 0x20ac0ea8109021a 0x254a084cadd0762 0x424086c1eb03b6 0x20ac24582cb0116) (w 0x13e4141408b80d6 0x1e84084c8bd165a 0x16744ed41698762 0x4744e88bfb14fa)) (q (w 0x5a6415838702d2 0x245213cc2a3153d 0x9e42c98965160e 0x46408e83b117f6) (w 0x5a4151c1e1021e 0x42403581d50116 0x75403583b10116 0x27c68f406b8f42)))) (q (q (q (w 0x185c23d81d10902 0xe1c1e4899d121a 0x1e843f981d506b2 0x22e03581e903be) (w 0x182430985470ebd 0x11e4186830f1026 0xd6447c82831e7e 0x20242c984a88213)) (q (w 0x14f42c241698c1e 0x15342c989d11222 0x18fc2f185e90ebe 0xecc5d789db02d2) (w 0x75408483a71922 0x23e44e0816d0f42 0x1ac0ef83590116 0x153404e89368213))) (q (q (w 0x2142f185e9002a 0x67c806863e813b 0x11cc2178085013a 0xd6447c89c1175e) (w 0x3b042da409d8022 0x1544ed859313a2 0xeac35d81b5009e 0x23e40b68109013a)) (q (w 0x77c3d081d506b2 0x273204ec08b00d6 0x2e0413a83a901da 0x2d5482083a710d2) (w 0x22c04e83af0902 0x1ac0ef87a106b2 0x120429584268117 0x274c23d8f4d0d76)))))) (q (q (q (q (q (w 0x22c4d889ff12ce 0x7bc3d081d506b2 0x1ac0f481df03e2 0x25343bc89408117) (w 0xa0c543809f0162 0x4941ac83991e7e 0x2aec80c808101ea 0x164c569409d8252)) (q (w 0xd6404e83a30766 0x4a455d847b0f42 0xebc27787b0813b 0x274c80c847b013a) (w 0x2763d089b112ce 0x90421487411629 0x19cc1d1826f08ea 0x1e841ac83af09de))) (q (q (w 0x1dc20b40b188f6 0x3dcc4b685570a0a 0x2c6058847b1266 0x3dcc59e8b4f001d) (w 0x49408f80b10c2e 0x22c04e87a108f6 0x7bc0f881df03d2 0x2c60ea806b026a)) (q (w 0x27442c98bfb13b5 0x22ac7b98b468213 0x273407a8333175e 0x270408481230256) (w 0x22c04e80b102da 0x7bc0f881df03d2 0x26b204ec1d500d6 0x267409489af0b22)))) (q (q (q (w 0x77c0f4808b013a 0x22e4ca806b80d6 0x108c76e82c109b5 0x2e243f880350332) (w 0xec411580f113e2 0x27606487a106b2 0x10bc76e808d1545 0x1d445d78473101a)) (q (w 0x16402d868b1ae2 0x35ec04e8cf7025e 0x1e840ea848b0dea 0x117a02dc08b00d6) (w 0x1d0c1169065152e 0xd645088f2d0d5e 0x16c13b83af0f42 0x2c341bd405b80d6))) (q (q (w 0xe5c23c8baf0fe2 0x1c043098816811b 0x287c0ce874120a2 0x6c46b58976813b) (w 0x1824309801918fe 0x2743f887031026 0x43c065888b011a 0xd6402d8017018a)) (q (w 0x3243d081d50916 0x25da02dc08b00d6 0x25d2046c1e903b6 0xa8a046c08d0a26) (w 0x22c02d808d03aa 0x7ac5838952813b 0x2340ea8a65139a 0xec42de810f013a))))) (q (q (w 0xd641c3805b011a 0x16e045806b0fe6 0x170438087d3102d 0x2043928199168e) (w 0x1fc43818812813b 0x59c4cb409d813a 0x1ac01e81df0163 0x272062c05b023a)) (q (w 0x5b407a8333175e 0x3144bb89c1139a 0x183c091812b011a 0x754045805b023a) (w 0x2dc06b0f42 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,421970241705587918949327415112471710703635),(3,144294014114227627264418196650797851262980),(5,139104932773974),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,2576153253188748146221171624812585),(17,2576175539736011313429877187059736),(19,314474552821352054828417941533),(20,7261984144513478249273217291558953),(21,2596440602763943589763812707000349),(24,12953264180),(25,140204443902004),(26,125355601207437),(27,1139534415212847257),(28,9003056068993060470933),(30,2040039),(34,1139534413735321653),(35,11437512784544503603207),(43,15436669071),(45,77077322859507528484945953),(48,16711688264),(50,9408979023550479835298),(51,139104865665144),(53,9408875406115842981921),(54,84121834545192),(60,93394205601238557242433596),(61,1044962121573064870),(68,9150454321263617163295),(70,711654513232584737),(71,1121520012541624372),(72,139103322226907),(73,515044717463179285298995593348),(74,9371806280889344049310),(75,16711688345),(76,708140088780875086135868735505),(82,8301967165713808564359),(84,4503205020737253030085446568378502),(86,136903627317395),(88,16644243480),(95,29233467235623310545396144611603320200821253226502),(96,136349643374689),(97,1062177338530972410665328869395),(99,1491011),(100,127008962437172),(102,76473634987712128990503090),(103,1376296),(104,10603446297),(105,7748474768760792842387),(109,9224385467181551575197),(110,139103322087612),(111,9298172445125523398809),(117,84122639949876),(118,86321663205428),(120,86321931657268),(121,84122639835188),(122,86321663090740),(123,824244503850426503),(124,702643465285042229),(127,12953460776),(129,139654957023358),(131,1148541614467727495),(134,711647910324084765),(137,5152281742740121750094793346826382),(144,8523395679379462021252),(147,2596462902913688551228468728619046),(150,40878324964733229750245667908300718214),(152,139103321989175),(153,316951037510577737357691641897),(155,7181353014),(158,134705074331846),(159,314473343821745462803484106781),(160,549710364511162460422177718324),(161,302206466937805720125092042900195741319176),(163,38388006981236196735442973),(174,76775349870719781284741294),(177,38690238463192239662604317),(179,10201538584),(181,136905574121687),(182,711647910324084761),(183,1400652473152479257),(185,125905154768936),(186,126457663250599),(189,117658012811350),(191,15436374040),(193,309520072396684996019927457821),(194,16711688217),(195,1245305),(196,9003074083391570214949),(197,999917328669024391),(198,549708248595942827329437540497),(199,9298154414233064145051),(200,1139537164662710374),(203,66800826099900788803485832),(205,981900731069595794),(208,139648178307193),(213,15435874401),(214,16980295766),(215,2596462902913688551228468929945641),(216,864777999537676313),(217,1103508367442895054),(218,9076694405056833142919),(219,62871189992352237745176712),(220,309516143387735215280178503721),(221,557121078272726585324201902213),(223,314474552710676099483480530992),(225,106115288473640),(228,7637807818416556556438),(231,36889910659587441266796815693953204360),(233,314458295933522079771380542223615937159221),(238,139102986444973),(243,614075690214249837972197146676),(251,63777921358638847949439028),(258,1013428127417245855),(264,38387195256947358694809641),(270,9002857885865545457716),(271,17046683769),(272,940927521831035346569444827156),(273,9408852905717812002978),(274,76473560930493464069742644),(277,12886237337),(287,10773348923201055662084),(288,95119098552372),(290,92919806599220),(291,9002839860471919697972),(293,95118829854772),(294,125905692565556),(296,125905155432500),(297,774711505958502453),(298,140202833731744),(299,1026915284316102788),(300,1026913085091250229),(301,1026915284114505781),(304,32702415028987521927355516847590045967915260461060),(305,93696104699460626541699079),(307,1148557008301646014),(308,2596462902913688551228471345864751),(310,38388006918185803495940137),(316,5030493192002749430951024236331024),(317,968374537212518567),(318,127008962355252),(319,819750800968704134),(320,123708816728209),(321,1035923583082487942),(322,1035927981128999046),(323,1035927981531652233),(325,71947061712476749553207377256276992041),(326,77077212224079631518957592),(329,14362550358),(333,69823768085953089964859545),(336,40878487241331849342288113588421992598),(338,614073270296354544392610226198),(340,11437512784544772055078),(341,11363649245956354228265),(345,8560118003803140194344),(347,8560118009300698333224),(348,15033098265),(349,15301640289),(351,80273342496855),(353,21270224056100978138143382098443239432),(354,1148545463832207567),(356,32947139744644019507281964),(357,12886237208),(358,32702415023542671729326757736682564768141433520132),(359,102266259734690),(360,1013416031312355400),(362,8783169758512061568340150718996521),(363,138555177050236),(364,606648956931242254369006280861),(365,139103255052384),(366,89767428043307229095829545),(370,9408961002007292469438),(371,6789122481387425824820),(372,2311098319362070171003226719466445747760826454418290622488),(373,62870636653088118829883534),(377,4279989567306056674019465418129553),(380,252559717098202302111119622148),(381,9150598493085333971064),(382,7646782895130054670844387771531317),(383,9150598476591250210840),(385,257522055762161382530610438152),(386,13134550210374361489413),(389,85772108505116),(393,1026906485068472348),(394,131402243891334),(398,1026943868463816800),(399,93997819861729392307134505),(401,1139532208202645532),(402,981897982155620454),(404,980468157966578024442530897951),(405,14362542201),(406,138003139313814),(407,1013422629053505689),(410,9076766458802043297844),(412,9335115471769801638038),(415,14905446628856040955950),(418,9150553418602596302968),(425,3991994021428548795075370103158827757202644996),(428,12282388532),(429,12550823988),(430,12013690932),(433,127008962699471),(434,1008911878305341565),(435,5172640920948773853858716319973429),(436,1387141674136010772),(440,3800484172986658922516),(441,195728371441768),(442,71939794170730649237241908),(443,8560329705974398378119),(444,103914923008052),(445,846777896022474804),(446,9002857885867223318580),(447,9002857885867223187508),(448,9002839868169239298100),(449,9002857882567748780084),(452,1396149973036613654),(456,819740900598718518),(457,96718788228421267012952081),(458,8523251546600273862791),(461,38690090862210358861701158),(462,557126216613310835667697254534),(464,855785096552431766),(468,828757449729155124),(470,67704494910301063121977368),(471,101717107875892),(472,101717107744820),(473,136901614297140),(474,8302003193411047399448),(478,314474553264073912597447180310),(480,9408884439714182652111),(481,8117504253867792105581),(482,136902151184436),(483,101716168220724),(484,702640711069343769),(485,136901614051380),(486,7261652348468857451956025294110743),(487,9187347845152479838262),(488,77076953924637605676392500),(490,7084382990302365024309),(491,9150449853405433495605),(492,9150418326557834805301),(494,285858029665083915074058001847105062935877063497072684),(496,74961702855361106359713912),(497,7261870196599025378302320429162534),(498,130870721258093759498174490),(500,9335065933273412255816),(503,74356870735914802328141919),(504,136349240836228),(505,1013431975707672733),(519,51177732271744540592822693277680771078),(520,123155503849496),(522,1040457422433992870),(524,8265145765949974241376),(525,41210571034729980558852987841370161272),(526,103916399468596),(527,139100906020916),(528,16710697024),(529,1130506872912248884),(530,1121531562514907176),(531,136354475982944),(533,139103322202327),(535,103915459944500),(536,549700692145365843257385468049),(537,139100905775156),(538,4095636603756207259692),(539,7084410015748688412725),(540,1135012671898640437),(541,1135012671898484789),(543,9298010295745312423989),(544,9408947497805815750871),(546,16712015912),(547,139652339056761),(548,1026904286045216792),(553,14362001472),(556,16711360552),(557,136901614182452),(559,9002835359620735737908),(560,869299742987010207),(561,1148524020670759033),(562,869299743725289634),(565,124825944802264998271033414),(570,77075441242078467832651828),(574,136903627317300),(575,138548666662985),(577,1144019871287656606),(578,139103724937380),(579,96718788228421268288118801),(580,519972726879294638690464212009996689719340),(582,123709487833233),(587,96718788228420167501340689),(588,8412728730129971986462),(589,519972726879245109905111448727969100841004),(590,67798335417630530052935714040887918636),(592,609136019573626447386241253544),(593,4095636594410358423596),(594,2031768),(595,117658214146076),(597,626471412470835603103376736413),(600,968387732626989209),(601,1121530462063632537),(602,262474421489161483201370275844),(603,765085332285368784425711026229),(604,860288146155643045),(605,887298196832829572),(606,896305396087570564),(607,950348591616016516),(608,124804368744580),(611,2596462901098639416655118619377684),(615,7748672788608087753610719203393583),(616,13691822212),(617,15302434948),(619,1139534414742790289),(620,2072663),(622,12027664488512367419398),(624,999917328669073543),(626,117661570228358),(627,126457663250566),(630,3800484176835083935785),(631,74355948520328650103693364),(632,15053020595190753755202),(633,626468995061985794956127911988),(634,923326993851793540),(636,828754151395762311),(637,932334193106534532),(638,136904298946775),(639,4686036011203080994878),(640,986377388634980484),(641,15301640217),(644,80273342496889),(645,114852675792889672658165829),(648,855785096552194183),(651,1015895),(652,73752924452052736723288116),(654,9335178503470135394356),(662,13208332683068297371689),(663,2810228773410028020356728321974820289452744756),(664,5030626907058704307453291515977896),(665,62871005538427247334113413),(666,9408852905719422787737),(671,131406069620886),(672,1148554809748234455),(673,999917328870596761),(676,15435874329),(685,67102725648525156399825031),(686,136349643104280),(688,17114800357),(691,6383334645262242160775),(697,4564020061294093112019217715478556),(698,85766739238933),(701,1031427681042202664),(703,1121523865464004758),(704,123709823328401),(706,122060220711062),(709,136901614297128),(710,8191322758108935544991),(715,9408965512754483560623),(717,31435797993665151767838725),(719,139646433157145),(728,136902150463513),(729,117657945710616),(731,93095700528240579821609010),(732,136902151184424),(734,8523224525002509590663),(735,38388006850631808145678353),(736,995397782834733202),(737,609140250887782074881311670324),(739,21270224085808818997920896527764807700),(740,628949711360505988119847649435),(741,80273342496793),(745,11602063193991935350354824634216382410221104119837),(749,10201342025),(754,14027366532),(759,138553499295951),(760,9408960997608574607513),(763,16711983319),(764,1103486374659940518),(765,139102583455768),(767,123315119551120690450546719),(768,7932969247588931018900),(770,34894779011852227108851717953745211829852907749406),(773,93091752515155400356765716),(778,14020102025498824761404),(782,15301640279),(787,13691822245),(788,77078356174464369454448802),(790,314474552710815711071929016361),(791,8377402724799867251619418779992086),(792,16912449657),(793,1031444175261311109),(795,83572682702980),(804,15436906723),(806,8376937259345317314067443151683621),(809,107598714970261185723138084),(810,9002857885867223064628),(812,136904768413748),(813,1139544860909068476),(815,309521584181288422752305537053),(816,1062977070777794724),(818,1071986468787331217),(819,421971238626495623837783361260723659489286),(823,767589927672524290240012599351),(824,11363716799950899027997),(826,11363757335096324431892),(827,2596405942860879737304711298285585),(828,131407277514886),(829,138555176222816),(830,74357424422001724364054665),(834,13208364209366676987945),(836,626453277218297643832818499608),(849,38690312250158638896160815),(850,122060220588179),(852,21270183533376267524117614500562509844),(854,515036255277607906321127030918),(856,7563957791725995524232),(861,1121500773102043188),(862,136353803845657),(865,1750815413858595733701760416786534848855793688),(867,13208422760010325221414),(868,9408965504506736918687),(869,3456776133339973017135667135255494038388785156),(870,13691822217),(874,5866753748655930482821),(875,886396201694690895436865437737),(883,9335097462319832858797),(885,316950433342644675346402902038),(889,1603340847884836937),(895,11363716802699946532884),(898,8264852992934283845665),(899,1144045712428351662),(901,702645111263830040),(902,12214255641),(903,1148553160346525911),(905,7646782895130054670844387771473973),(906,139103321989303),(907,138548934877277),(912,1121499673590276148),(914,66497856775238581174181940),(915,2596462902611457096324811636269097),(916,1130533264211607716),(917,63475357754257671850197139),(921,2596457949339478435348294385704989),(923,8781713155606768705588),(926,614073875976916142143262736504),(933,767558490841733636093177479189),(935,117659958976566),(940,9076653869361651695668),(943,981897982155931678),(944,8560320694376492990597),(956,16712114228),(958,16980549684),(959,16443547700),(965,93393320049403090404974596),(969,1135033558257049705),(971,56825417196149820548546612),(983,1139536612759576738),(987,1099005318041018564),(988,1139540462862049332),(989,16712007864),(992,11843345687452890603540),(994,136904231796822),(996,12885696576),(998,1148541614736023735),(1002,74357940935341591244529842),(1003,134698496884788),(1013,9002857885867558862900),(1014,139104060407996),(1015,1121499673590530100),(1016,851275997957562420),(1020,1139538264174731440),(1022,6287839163020111044943508718927876),(1023,1121496923536261172),(1024,591774029090535808360859959328),(1026,33249260523579137388331049),(1031,39216445052646161938814514609758568510),(1033,140203706269886),(1037,846777894210412596),(1039,16644833376),(1045,1148518520964980788),(1046,9002839868169843277876),(1047,139104932921559),(1048,1769950938648330244),(1049,1787965337157812228),(1050,2109551357672841624852033526038545),(1051,1751958533056086060),(1052,1823994134176776196),(1053,3318039),(1054,108206203155103788065808425),(1055,1139544861647347933),(1056,5111771392894879038907413972549684),(1057,102266460979345),(1058,3514653),(1059,3547445),(1060,9187541525778134745284),(1061,11363757328498919055401),(1062,139104060407987),(1063,21104030033899525819814915468903825468),(1064,1744450650623841049373604325670916),(1066,7896030709700805820502),(1067,262470492037476332793191841836),(1068,3514649),(1071,139653412757623),(1072,1139514621251829812),(1073,136905573982392),(1074,3547421),(1075,3383583),(1077,74357129229048456391614623),(1080,67103315953355358341333044),(1081,1144019320927789214),(1086,3449129),(1087,3481897),(1088,3547433),(1089,9076626847213594787892),(1090,15385156547615750807578),(1091,1783483730447679532),(1093,631419242253896213419093295156),(1094,1842030525603495980),(1096,8302016732800856096832),(1098,51180267766099007765533847600513851412),(1099,15089999660526313381934),(1102,136902083084340),(1103,11437445230550093045801),(1108,3547447),(1110,9408852905719288570009),(1111,14942340130748496445506),(1112,4990029902014842348417731548815493),(1113,68010268635538704740909084),(1118,9076622339214444511284),(1119,3547457),(1120,8191322730618124664967),(1122,21270224085808818997920896526623907860),(1125,140204712960188),(1126,9408852905719489896601),(1127,14610298737421724516418),(1128,1026900988382969956),(1129,729663412976517192),(1131,3416405),(1133,8449437545956878884916),(1134,3514709),(1136,9076811512390771531929),(1137,7563957791726800871560),(1138,1013428127416975519),(1139,1139536614906896436),(1140,1148557009174143191),(1141,864771401797632064),(1142,67103316016394208050987140),(1143,1134987379439861884),(1145,3416421),(1146,3449189),(1147,3481957),(1150,31133566412661804285370376),(1152,1022420481855488052),(1153,3481959),(1156,9371914347487110922366),(1160,7674624745370176069774),(1161,1139534415212568733),(1162,963850593599782998),(1163,76170628670473785039913116),(1164,828750302635278469),(1165,124826092412252981700476978),(1166,819735405523927094),(1167,1035908187637710950),(1168,684627416702812184),(1169,864795044049289269),(1172,38388007003775639375847484),(1173,1008886589873487968),(1174,1135011021691519029),(1176,314473344264642967556124303377),(1177,657604719426961424),(1180,968361341596360756),(1185,80273342496840),(1190,604183654732187160241427783732),(1195,9408979006505968984116),(1196,115457138711704186097508407),(1198,8781690632659889864870),(1199,1117020816129425449),(1200,1121516718168203417),(1212,1139534414541717664),(1215,139101979516980),(1218,548888),(1219,93695551328666361425813529),(1225,7708107969703015867665382482886701),(1226,1148544913673478303),(1236,96718788372538105765789725),(1237,1032518465439133596883513319444),(1243,940873120095352198417305051181),(1249,1139542110049198132),(1250,140204712845519),(1253,74357424408490929508958342),(1254,711649014467035166),(1260,14093884498194371297374),(1264,123709957546129),(1266,139101979811997),(1267,314474553190408538990575878175),(1270,139102583488540),(1271,2596448046424512667958534423838752),(1272,9408879910273146044591),(1275,10469212185),(1276,1121500773101920308),(1280,76473708689113982856069240),(1282,51512290927688938728386912515430735925),(1284,5152348602382944499068770406547508),(1286,4624934140076169104380334099824692),(1289,123709957972128),(1290,8449437548707335872564),(1291,1099005867796832419),(1292,549710363957796167558068674705),(1296,314473344264642967556124311583),(1302,5152348602384162128301070320984116),(1303,1139548159778988084),(1307,9408839394919600980130),(1308,1040449725516685447),(1309,968375087236694163),(1310,1134992872366907445),(1311,68010010381117275365433497),(1313,77078356160953570572337314),(1314,6789122480837670002741),(1315,968358592548855860),(1316,860284847150874779),(1317,93091014645392451370721300),(1318,1032480683002407281767987314748),(1320,8301958157964865118341),(1322,1121522215726538905),(1323,125352446599209),(1329,8301823051074750234764),(1334,9076622340864584368191),(1335,419247152002633912475140212974033521770502),(1349,1117012568181407864),(1351,9150409303414520447096),(1352,316932297315474090266066100241),(1353,15034138720),(1354,123155503644745),(1356,8523220018653901873302),(1357,1071984270032773325),(1359,1116972980930379896),(1360,138555176222760),(1362,8301863581822666064020),(1363,7932955736241568268438),(1369,14905446623357811671084),(1377,1139511321576022068),(1384,7748454942595938259461342417895486),(1394,8227819882754733834302),(1401,12886147136),(1403,7563894739682481840262),(1407,96718788228420168440864797),(1408,123159664599136),(1410,7932928701997742448692),(1411,6789122479187865673780),(1412,115457138711705835902058558),(1413,115457138711705834291126303),(1415,85771907293237),(1416,671075930386694168),(1417,3383607),(1419,3416445),(1420,140203706269907),(1421,123709823836367),(1422,11437512784544503603222),(1423,9187491976835109216406),(1424,1148557009912430812),(1425,1112492474402897972),(1426,1148536116573626521),(1427,3383679),(1428,1031424930250530868),(1430,9408663727593414115380),(1431,4686036011203483729982),(1432,628947897897719350260078379060),(1433,833250051756654632),(1434,8523251547150365147188),(1435,77078356052838589326934068),(1436,136353804714048),(1437,8301863582922177691784),(1439,1139531663682060340),(1440,14093884498192558989367),(1441,4686035980413466705949),(1442,869283249036984350),(1443,1013431426018943109),(1444,1032478867289171909012273487901),(1445,455608181404255965171851526174),(1446,9298280511169976664088),(1449,85772107948053),(1452,5608481308422950846488),(1453,1040432130579152948),(1454,287221736446420953760455196701),(1455,160950945671151468505186172948),(1456,833231906056503320),(1457,139104933036216),(1458,4949383369999090259622760438464564),(1459,139103590383803),(1460,115457138711704185023766583),(1461,3137857),(1462,12544330956260445290516),(1463,2629943),(1464,56826302639865358808408116),(1466,107598678076772488547999780),(1467,97021019962581091720347710),(1468,3833692364314582764895068400107552),(1469,11363739315200122454036),(1471,139103590645948),(1473,64985740238497216365363254),(1474,67102393593621030745907342),(1475,136905573720217),(1476,55617007907890002828402740),(1477,9002857885865813893172),(1479,9113736533432499208244),(1480,9076626847213796114495),(1482,3088693),(1483,77075810226508334890238102),(1484,2596448046424512667958534558154784),(1485,1121523864993734708),(1486,105015844151461),(1487,3416373),(1488,139102986592444),(1490,139101979771037),(1491,136904768413849),(1493,126459139006569),(1496,14130782456952109006880),(1497,105016045478050),(1498,1134990675491397656),(1499,9076834030390988685449),(1501,725165861937872960),(1502,725163659088871452),(1503,139102985756733),(1504,3449209),(1505,2596448045819606860647566506450961),(1506,2596448045819606860650316225044509),(1507,10920940888539839766533),(1508,9334881253798960111668),(1509,1013428126947205273),(1510,3383655),(1511,139104932520089),(1512,8191322743814277611670),(1513,107900983300638041969311782),(1514,1139534415481462938),(1515,139103322226893),(1516,1148519070989205558),(1517,140204444647608),(1518,1148541613997547673),(1519,8264974595073636040744),(1520,631424381885793075820741197876),(1521,1013424278723928224),(1522,9002853371271070253108),(1524,2031641),(1525,7932928714642998607924),(1526,549710363109187388973622886534),(1527,9334921797191997825177),(1528,316951035850177090650282180640),(1530,58337607600940520094040209),(1532,2596457951153752716569418014162964),(1533,16711606324),(1534,75264081897717704300724277),(1536,16912449633),(1537,824242854582845526),(1538,2576175539735826751410799137669158),(1539,1121498015665127448),(1540,12214607926),(1541,10201341976),(1542,11437553318590417354790),(1545,5111711971772292256281481385705525),(1547,314473344264642967556124303389),(1548,6789122481387425824901),(1549,2109531549725444853037173026586632),(1550,136903627644980),(1551,2596457951153752716569418014277668),(1552,711652310518341665),(1553,8117414155484079988869),(1556,8301967182756440096913),(1557,316951037953259041289128001574),(1558,83572547723273),(1559,11363487112520941248532),(1560,114855036989643556033224757),(1561,11363716799950899028004),(1562,940942028977764200924332826669),(1564,1139531116677685405),(1567,11437553318590417379366),(1568,9335151500564068843677),(1569,609126650177158989979445272628),(1570,5152281742740121736583994464714894),(1571,314474553374930038865783070751),(1572,74959046177398833338679416),(1573,115457138711701986000461855),(1574,1139534415682314385),(1576,7121271975399509983389),(1577,7895895596213285339188),(1578,125357211033664),(1579,869299193499615293),(1580,2576175535806817837663254319800352),(1582,2596435651003860257737006890876948),(1584,130857454665901),(1585,17046683673),(1586,1148536115768320153),(1587,7932955736241568268447),(1589,2596457951153752788629761435336736),(1591,9076653868809882615860),(1592,21270224085808818997929907575645798420),(1594,64986847011609844342243352),(1596,4259616578595242566997593294432965046781181983),(1597,68010194853064910488985750),(1598,68627683121558699099494753616242483238),(1601,31133566412668951580811305),(1602,7932969247039242313863),(1604,113945095885355379990126633),(1605,1139538264443338916),(1607,85772108103701),(1609,21270224098195474827458447551657934879),(1610,140203706245335),(1611,11400659830442998251558),(1612,3265784895412335993024545364082736),(1613,12885893184),(1614,1112490274037334068),(1615,14020102025499227103261),(1616,1387144423049437213),(1617,933483866832999959601661534249),(1618,14093889002891697963059),(1620,68009604521225754697244822),(1621,31435871794157193626296361),(1622,136353804419100),(1623,93696104915636158239940630),(1625,38387195256942960648298537),(1626,62870636653085369849487502),(1627,1032480683002375749970774368297),(1628,1878071421746716701),(1630,8783169831047979680099375392399401),(1633,17046896766),(1634,11437661434118532382758),(1635,8191075032088595030158),(1636,93696104744499372399837215),(1637,2596435651003860257737006890909728),(1638,7674552683927042113669),(1640,113260906021007),(1641,67101286662874168734933134),(1642,96718788372538105631416337),(1644,51512635760821110116198149521693663270),(1645,15033171993),(1648,1445689568937689110),(1649,316932297389270077608584019990),(1650,15033630816),(1653,8302025743298712887456),(1654,314473344264642967556929617951),(1656,136905573720233),(1657,130857454641328),(1658,113260906135695),(1662,702645111263600673),(1665,3137895),(1666,933445176853336168330711982121),(1667,1144019871287582878),(1670,386578382959305066761281567924922548912145),(1671,3121509),(1672,1040455223410835663),(1674,118210789040275),(1677,9408965501208202059959),(1678,79167588868105),(1684,9076694401758298259591),(1685,314470321470415540720478142508),(1687,1035927977974374454),(1689,569516195697485668369336287366),(1690,7932928714642595979400),(1691,8302025743298712567953),(1696,1121524412534521910),(1697,139103657705574),(1699,1013428127618302111),(1700,2064508),(1701,123709488226464),(1702,1013424279126270109),(1704,1013430327111319709),(1705,2535603289261842402432283144724521),(1713,9113547359708362563741),(1715,126451958226985),(1716,139105000005820),(1718,9076843046387410083975),(1719,1148553161353314526),(1722,140204511650014),(1724,11806488233050628382752),(1725,140203236532443),(1726,4686035998006323879967),(1728,1148541614467629206),(1730,9371810785588952809630),(1732,314474553190408551085539557407),(1734,1135012671898640540),(1740,1148541614467727510),(1742,314474553190286939051522261021),(1743,631425288912419899384035377314),(1745,8301827554674377588872),(1746,13208332683068834390054),(1747,114852638899398225093468220),(1750,6494006103054195196039),(1752,85772108734599),(1753,7932991765588678590617),(1755,8781663611061588770958),(1757,69521425950599287018021011),(1759,115457138711705835902189630),(1760,9408947485158747242658),(1761,1134992872836702269),(1762,631425893670432554441829171358),(1770,1144014365272825887),(1771,316950433490380760820528521248),(1772,1144039658134380649),(1773,1026907584580100126),(1774,1026920778719633462),(1775,1035913684323213340),(1776,123709958095055),(1777,140202833838287),(1778,16644333593),(1779,8302003220901925413017),(1780,1135032458745421929),(1781,15033376840),(1783,114852675792886372714111036),(1785,4361173682034490242070852326752391),(1793,1099008066954502340),(1794,1148557008100319422),(1795,9408956492909435781240),(1797,1026918033095172228),(1798,139104933036264),(1799,886400735277397602011667947561),(1801,1072091741169988442425332670500),(1803,11474338740137988890665),(1805,15033376864),(1807,93696104730988573517668377),(1808,2393557084698662332589892580884502),(1811,9408965508355497582782),(1816,1013431976647172249),(1818,8523409190181364228249),(1820,11437841578103627202598),(1821,1148545463832150192),(1825,140203236507838),(1828,1139530566855147724),(1829,1148541614467260561),(1830,1148555359436914878),(1831,5903665252851260727429),(1832,108202919607636518030991401),(1834,74357424376962979915284614),(1837,1148557009711014095),(1840,7637744768021773295756),(1841,1040449725315408017),(1842,269902968788186869195566759980),(1843,14905446628855839596585),(1846,2596405940442917354560615908376584),(1847,1387144422915194909),(1848,626471413061253001856599474333),(1849,9150553435095270621214),(1850,7647018130938571280943393435738153),(1852,93091900341310668878880788),(1853,287233222680611878381157646344),(1855,13134545706772720951337),(1858,1108007568553951367),(1862,13245293703768039637030),(1866,14362001433),(1869,887310291930628229),(1871,1148544911525945506),(1873,8301827554674377605256),(1875,68009124797776953577947272),(1876,96720596288596104649867319),(1877,108202698242201285109932073),(1879,9076811514592210657427),(1886,8523395679379461947524),(1888,1148538315932745878),(1889,66498484090639526938181777),(1890,7674633752569565028492),(1891,140204444647656),(1894,11437445232199360462895),(1896,7674638256168252850309),(1898,14905446628856175190060),(1899,114852675792889672121196597),(1900,131407076188294),(1903,1144052860663316671),(1904,126457864577158),(1905,7932928714642126086279),(1906,96718788228420167501291537),(1908,139105000005852),(1909,1035947775090065607),(1914,8301863596116719902856),(1916,77078245480483081000902790),(1919,9076811512392851906713),(1921,1044961021390258340),(1922,1044961021591658672),(1923,140204444524728),(1926,1035947774888738918),(1927,1013428127551193233),(1929,6789122481387425898629),(1931,126458804101254),(1933,139650191532151),(1934,828749752879423623),(1935,16711983288),(1936,139104932782264),(1937,828750302635262087),(1943,9187302805307445731481),(1946,52896666541324006669254792),(1948,136905708314808),(1955,123709823770784),(1957,9408852905719624155286),(1958,9408663734191356371094),(1959,96718788498638895332106272),(1960,16913186940),(1963,9408852888675381665945),(1969,11363757335096324431897),(1970,122060220457095),(1972,122060220211335),(1973,126035018231857714196570165),(1974,38388006981236198748717085),(1975,4523294292652238978202860016558118),(1977,140202833731774),(1980,1121518367436062918),(1981,16643981337),(1988,1139540462862344349),(1991,66497856775238581711192197),(1994,1108003719927685270),(1995,711647912471830561),(1996,8265145769249180598430),(1997,8117414155483744403489),(1998,138003609215111),(1999,11437553318590417379350),(2001,123709823385745),(2002,96718788507646094452449305),(2004,1148541614803312848),(2005,981897982155882520),(2007,314474553190408538990576066592),(2008,1013428127551135879),(2009,981889732597473426),(2014,16711614633),(2015,284377893893036945809181798646465561298794058120052742),(2016,4503234731599910820776388678795406),(2017,999917328065290393),(2019,96718751587136349269131295),(2022,8301904132363334844569),(2025,9408852905718818726041),(2026,1040455223410417811),(2032,96718788228421267818274845),(2033,8301827550826086908040),(2034,16643981409),(2036,1148557009576632508),(2037,1753209),(2038,9150292209824074612856),(2040,2031713),(2041,1026904284635504661),(2044,8264848494286016135264),(2046,1013398437112578076),(2047,9076870068535266394247),(2048,74356870835014338048475289),(2049,828750302635253896),(2051,860288145685758111),(2053,13134545706773056495657),(2054,1004404982089474194),(2058,11363649248705133297709),(2059,1013398437112283152),(2060,8264965591174996852832),(2061,1144000075715584093),(2063,7121298999747663904928),(2064,8301904129064732737693),(2065,8301863596116719902868),(2066,824248351939559476),(2067,9150409306713055330424),(2069,55314223014629288371585052),(2072,3984960646211910934569),(2074,9076843046387410395302),(2075,9150598491985956544632),(2076,9150598490336890331256),(2078,1062963875161702575),(2080,1107986675685154966),(2082,16643981399),(2083,2031703),(2087,10201260056),(2088,1013431426018943123),(2095,7708078259142073018538784568287282),(2097,39553315465867901123831022353452373601292562612230),(2098,609126650177158998776142250116),(2099,1035927981732978822),(2100,309517049787010571166598676524),(2108,9371959419221404950654),(2109,9335169517714511872120),(2110,1835095),(2112,1144000075715223573),(2116,139103590703292),(2118,9408979022452780179613),(2121,11400551742402673942569),(2122,139104663568484),(2124,626468995062089370050976153762),(2129,316951036920110767672687640608),(2131,8264843959344669401113),(2133,2150098845719558045365482201071620),(2135,8302025743298712772761),(2136,1013430876397346969),(2141,89464347903048400192700433),(2142,93696104744499372399779865),(2143,93696437024583479422476329),(2144,62870046294216368882516103),(2145,8302016732800856014902),(2146,1108005919286091926),(2147,11363649245956488470569),(2150,950363987329343654),(2151,1139541561568633005),(2152,864796144030818462),(2156,96718788507646093580116000),(2157,1607818055877165076),(2162,7282011520937694285564746496647209),(2166,1026926276277772352),(2168,1035933475532513344),(2169,1144040757646008425),(2170,8302034753246813429905),(2173,96718788507646094452588591),(2174,4990047236500344072464791652958343),(2177,702640713217089569),(2179,16644243576),(2183,8560329707622524969126),(2186,1108009218089869462),(2187,139653010145401),(2188,17046683745),(2190,96718788228421267012968465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755182 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30844e981df1319 0x27608e81290117 0x27401e81f1084d 0xeb2062c06b00b6) (w 0x3144cb898b0b32 0x1fcc1c3808b034a 0x16c04e806b007a 0x393423985c0818b)) (q (w 0x17bc01a8f990332 0x1fc45c48423141a 0x2b0c07889f11116 0x20ac1d8822b021e) (w 0x7542458359018a 0x16c04e806b0192 0x24ac0f6801a813b 0x7b40f2899c818b))) (q (q (w 0xeb40ed89b08197 0xe1c09a882b0196 0x42604e805b0fe6 0x48e67e90a71319) (w 0x16e02d809d0212 0x1ac04689950245 0x3d2c298875e813b 0x88c58c83f30686)) (q (w 0x1bd44e0803d0c1e 0x164c4e841099af6 0x5b44ed8109025f 0x26545ad803d03be) (w 0x2c40ea806b00b6 0x42604e806b007a 0xe0c4c587410d91 0x1e5c490824b0b26)))) (q (q (q (w 0x2d640f9894f010a 0x5e401e8997131a 0x1fc4045847503aa 0x39343118e9482d3) (w 0x92c1c187410b26 0x2143cb892b01ea 0x7bc0f8896715a6 0x8a423a87f102d2)) (q (w 0x11ec1ca8a991e9a 0xd6404e81090116 0x1ac02d803d03aa 0x426078814c813b) (w 0xec40a641698762 0x75402d809d045b 0x6c0ed89cc8497 0x92c151c0f301d6))) (q (q (w 0x20ac1d885bd02d2 0xd64035805b013a 0x1bc4a9405b83aa 0x1ae4ce89cd03d6) (w 0x78400d806f12a1 0x54c087806b03b6 0x6e0ea814d1e46 0x1a43cd810d1959)) (q (w 0x13e40a883a717d6 0xd6400d82a301ee 0x25ba00dc3b103aa 0x7ac035c9650b26) (w 0x13c1d3879b195a 0x28fc08a835900d2 0x29424581350596 0x7540a883b10036))))) (q (q (q (q (w 0x27600d81150762 0x2fec62985931515 0x13d427d8c750a02 0xb2c1c380f301d6) (w 0x6c04e9023026a 0x408a00dc48b0762 0x27600d80f10762 0x401c1d3873f1059)) (q (w 0x2961ac8511009e 0xec407bc1d50299 0x9e2086c01b01e2 0x5a60ea89db03c2) (w 0x4ba125c5931805 0x92c037806b03c2 0x4640878bfb02d2 0x2741d8810d023a))) (q (q (w 0x75400d80f102a6 0x7944e6401b8762 0x3e5c382409d9256 0x43c04e8b07021b) (w 0xec40ea81150232 0x7ac4d8409d8036 0x22f45c4910312ce 0x524037802f193a)) (q (w 0xb2c1d881d501e6 0x27400d848b026a 0x294395892a825f 0xec4078814903ee) (w 0x2cc2052c1350596 0x8b20b4c7790f36 0x3120fbc1d5013a 0x7dc07580c59e3a)))) (q (q (q (w 0x2944d881eb12ce 0x122c1d881d513a6 0x296097809d0036 0x3ac06580c52205) (w 0x4bc00d83b101e2 0xec404e80a501ee 0x79408489b0814b 0x6c04e80a503b6)) (q (w 0x59c00dc1d50762 0x16b44bb409d83be 0xcaa04ec09d0036 0x662052c7a70036) (w 0x316040881b0376 0x1d640628ec50fe1 0x3d41d48081200e 0x13c86040cb93f6))) (q (q (w 0x2145b8891501ef 0xe9c44190070fe2 0x27ec06588550eb2 0x1ac2ab83590b26) (w 0x29404e87a903aa 0x1ae00d85b303de 0x401c1d490650b09 0x184449c90410eb2)) (q (w 0x274052806b0252 0x7c44b3406b86b2 0x7cc4c6409d929e 0xd0c6f940a583de) (w 0x4261ac89210197 0x4240f880cb1255 0x1d6480383a9010a 0x1e9c09489392082)))))) (q (q (q (q (q (w 0x27404581d506b2 0x32e00d806b014a 0x32c2d981f11601 0x36b2035c06b0036) (w 0x21449587ef173a 0x11c407a80ed0fe2 0x5a41d38883200e 0x27fc569879b0d76)) (q (w 0x382c3f740cb86b2 0x285404285671b5a 0x401c07a8b590fe2 0x1aec0b483a71106) (w 0x7c416589970f36 0x75424583590196 0x22c035817900b6 0x32e00d80a5013a))) (q (q (w 0x1fc40178f350745 0xdfc1c08081200e 0x1de43cd8109905a 0xb2c4cb8b591242) (w 0x422097c17906b2 0x40643bc879b01ea 0x4bc0f889ff15a6 0x2740658125023e)) (q (w 0x122c1ac808b014a 0x22e035801b03aa 0x49413783070739 0x2534059409d813e) (w 0x79c07a88db0102 0x1e6c06d90272072 0xe8c2fc90cd0e92 0xd6423b809f013a)))) (q (q (q (w 0x29607a80c4813b 0x1d747248edf0941 0xf43bc879b19e2 0x12fc27a84fb0982) (w 0x1fc405290270a02 0x47c092812906b2 0x128403b81b6814b 0x1e6c3f7819519e2)) (q (w 0x40942ab803d0ef2 0x2940068227141e 0x2761ac8125013a 0x2964bd81df1381) (w 0x2734095859513a1 0x77c4ed87791716 0x6c05287f100d6 0x32e827898a818b))) (q (q (w 0x1de41bf8b590256 0xd640bc80c5132e 0x22c04e80a50fe2 0x6c0ea805b00d6) (w 0x276c0ef89968213 0x27e45ce8ea2825f 0x27341638053009a 0x1c843f78b8b018a)) (q (w 0x27409781df0ef2 0x1ac0ea805b0116 0x1de467840c58036 0x2e402686ac832b) (w 0xc4418481950aae 0xe720ccc01b03aa 0xe8c2778307061a 0x3143f8819913f2))))) (q (q (q (q (w 0x4bc3cd80a506b2 0x75402d808b013a 0x1b0a052c01b00d6 0xb5c1fb881d0ed6) (w 0xd645ac868906fe 0x11443bc862b02f2 0x27e47538108818b 0x3140048053009a)) (q (w 0x2944bb899b025e 0x6c035808b013a 0x2622026c1d500b6 0xa4443c8bcd1b4a) (w 0xe8c349832704ba 0x401c117898f019e 0x20b43ff88db08be 0x47c4c58b591242))) (q (q (w 0x26444bb8129024a 0xf43bc879b03c2 0xd641658997129e 0x1ac0bc801b0916) (w 0x16444b14053809a 0x7bc0b6812912ca 0x2592026c04d00a6 0x24cc13a8a2d0b2a)) (q (w 0x401c07a80ed142a 0x1aec0b49041074e 0x7bc0b6896f0f36 0x22c035805b06b2) (w 0x28b40654053809a 0x25dc13a9007142a 0x5a40f083a716b2 0x265c4a7879b0d76)))) (q (q (q (w 0x122c1ac80530596 0x1ac0bc801b00b6 0x382a029c04d0116 0x1fbc2ab80b91e72) (w 0x1fc4027805504ea 0xe9c44180f516b2 0xb2c4cb879b02d2 0x16c0ea848b06b2)) (q (w 0x22c03581790036 0x3da04ec053009a 0x3ce41418a09006a 0x1fc43f7855719e2) (w 0x1e6c82083a71106 0x122c1ac803d0ef2 0x134045805b03aa 0x21c860403580a6))) (q (q (w 0x401c218851105f6 0x155c507809b1222 0x3b140438a8a814b 0x1d243a6828301b6) (w 0x2cd41d08c2903ce 0x2e605285570eb2 0x1fc41d48b71153d 0x29405c8477200e)) (q (w 0x77c01a89db141e 0x22c0268053013a 0x265a01ac1d500d6 0x129a026c9b903d2) (w 0x447d981cb0c22 0xbaa029c09b024a 0x13c1d38b2305c2 0xd6402984f70126))))))) (q (q (q (q (q (q (w 0x4c80381250012 0xbbc05b40538136 0x26c2ab805305c6 0x48c0ea81e90792) (w 0xd40468013200e 0x14e00d81670036 0x14c0268db102d1 0xd4046812500b6)) (q (w 0x16844d740538036 0x1e9c02685b303d2 0x49402987590d76 0x14e00d8035011a) (w 0xd402dc1e90615 0x1ae00d81670036 0x4a458f8fbd1a65 0x22e01e848b0596))) (q (q (w 0xe9c4418cf10505 0x1e6c049c77906b2 0xb40e7409d807a 0x71c0de81c50106) (w 0x14bc6c6900716ca 0x248432a81950bf6 0x253c045809d023e 0xd64165897503d6)) (q (w 0x48c04681d50916 0x1e6c3bc803d00a6 0x6c01a806b009a 0x20c0168da28117) (w 0x36348038b651766 0x122c1ac86550a5e 0x220c1414083933e 0x20a04ec359074e)))) (q (q (q (w 0x40ac3cd8779007a 0x33c43cd803d013a 0x24a041c77913da 0x7a41e480830252) (w 0x13401e879b0116 0x234091805300d6 0xd600d81d5006a 0xd41d9805b0099)) (q (w 0x6c02681670036 0x2c2026c0350766 0x14e00d80350766 0x1ee202dc411132d) (w 0x1c92035c5eb0dc2 0x398404d8077168e 0xd0c21789110176 0x184450c80850aae))) (q (q (w 0x25bc2d6805280ef 0x6c0ea8de500ee 0x13401a83af0766 0x1c9203bc05303de) (w 0x20e20d8431085e 0x1fc439280f7153d 0x20c17d80871d8a 0xd641d58c29206e)) (q (w 0x40dc0cf40838aae 0xd0c4888e610382 0x11dc80387f1010a 0x3b14167408b8aae) (w 0xbec4888d63010e 0x409c20d809b0106 0x22c2ab8725153e 0x298c04382fa8107))))) (q (q (q (q (w 0x155c3f8818d013e 0x409c5c285328127 0x40dc17d8c290142 0x67204dc5570bd2) (w 0x26c041815f01da 0x16b44b7808b0126 0xecc026805303de 0x27ea026c1d5006a)) (q (w 0x1dc0268a0f0b42 0x13602980350766 0xecc02685ad15a5 0x13602981f1006a) (w 0x2e94303860d1f55 0x4ba029c433189a 0xd41d9804d030e 0x16b454f401b8036))) (q (q (w 0x17945f140358bee 0xb2c0bf8215082a 0x12ec114803512f6 0x1c54098891c806b) (w 0xd601a84d2809b 0x1acc3bb8a1709a1 0xd448a8593141e 0x5fa01ac4d30976)) (q (w 0x24ac25d803d0b4e 0x169454f4077806a 0xd601a892b00ee 0xfc203bc5cb0595) (w 0x169c4904083812e 0x1dc026892b0106 0x1de469804d91de 0x1e4466240838b52)))) (q (q (q (w 0x994468834f1c2e 0x33c5fe8b830b12 0x12f401a84c10966 0x1e643ba8325097e) (w 0x140472480831516 0x13427d84f511de 0x24842d580768117 0x3c8472440778116)) (q (w 0x13427d84f50a02 0x4b47bc408b91de 0x22c1d985a71256 0x12f43cc847d1242) (w 0x23bc2808e49097e 0x1dc02684fb09ea 0x22e00c819a80ef 0x302a026c0170099))) (q (q (w 0x1dd455040938b4e 0x27631084e08137 0x42fa04fc6110831 0x1b1461840a58f1a) (w 0x3163c38b1c8173 0x1c3a076c2071c9d 0x1dd431440f58f3e 0x4263be822481ef)) (q (w 0xa3208fc76b0c29 0x1dec41f41238062 0x4a63b489b6824b 0x310a096c5651b75) (w 0x1dcc338412f8762 0x11e3c3804682d3 0x21c20b6c6bf0591 0x1bc4134418d8062)))))) (q (q (q (q (q (w 0x66635f8e64832b 0x11020cdc3b9079d 0x39c2cd41b78f3e 0x4fe0ed813e8377) (w 0x3be20dec7711979 0x1a4c00f41c18f5a 0x71634b8726803f 0x22c20e3c7bf099d)) (q (w 0x81c17941cf8f4e 0x79e0fc82d883cb 0x13ca0c1c76d0305 0x261400341ef8fca) (w 0x7c62098732800f 0xd641c38bd9172d 0x7de1e980ce83e7 0xcf406742258f76))) (q (q (w 0x90612080ce845b 0x33a125c6b5019d 0x1abc06742698d56 0xa361a380ce84f3) (w 0x33a151c331019d 0x1cc06742998532 0x1c603880ce80e7 0x33a122c245019d)) (q (w 0xebc06742c98776 0xa7e14f80ce85a7 0x33a137c26f019d 0x9cc067427184e2) (w 0x9de13b80ce84e7 0x33a121c243019d 0xa7406742498492 0xa9e15380ce853b)))) (q (q (q (w 0x33a13ac275019d 0x116c06742d9878e 0xabe15780ce85c3 0x33a156c2ad019d) (w 0xac406742b5856a 0xa161448284819f 0xa0a13fc28904fd 0xa2412b42838512)) (q (w 0x94e144825284af 0xd2a12cc28904b1 0xa241ed42b18512 0x1d6144807485d7) (w 0xf52179c28907b1 0xa241eb42fb8512 0xc1e3c48c788513 0x2a7a184c783101d))) (q (q (w 0x198a03bc08300ee 0x79a041c77f02e6 0xbb412941e788c2 0xbb63bb88490cc6) (w 0x5fc0e18279055d 0x4d411382290456 0x8a61f3843e844f 0x4d416580ff044d)) (q (w 0x20e1258082844f 0x8ae2848459153d 0xbb420381b911a1 0x1dc1df83cb123a) (w 0xf448f84c1006a 0x142454f809711d6 0x142454f87bb0456 0x142423e8a9e806b))))) (q (q (q (q (w 0x6e42c889148373 0x6ec3c541b99286 0x2e0c0ddc34f218e 0x6e420382bf02f6) (w 0x1a3435988d10c8a 0x247c475822b006a 0x2a7c01e809702fe 0x18dc03b81350a12)) (q (w 0x1de3ca87b2806b 0xe241aa83010935 0x11344ac8129071a 0x8346d1417f8f7e) (w 0xd20dcc081051a 0x8ae16480711476 0xafe3d382c92001 0x9e2146c28d0d61))) (q (q (w 0x1d44340868b04fe 0x29e2165cd750dea 0xbb601e8991012e 0xc0611682a3059d) (w 0x42c4378003047d 0xfe4201883b106e 0x9ac1b6836f067e 0x1e441c5874b071a)) (q (w 0x1dcc42388a9069e 0x42e30683e08007 0xef40ea8ee10c81 0x3a142bf813d01f6) (w 0x1de404d8b410bea 0x1e34222816b0e8a 0xd204dc799007a 0x3e00c8015001e)))) (q (q (q (w 0x665098d4b09fa 0x179c786860d1a85 0x16ec315803d0cf6 0x2ec02580b6827b) (w 0x54408c80348097 0x1b401a423fa006 0xc3e07480348617 0xc4613a812b0741)) (q (w 0x542192c5a91359 0x3b8c187432b80e6 0xc3e08e8151029a 0x1c544c043319232) (w 0xcee1db8c508667 0x1ed2069c16501a5 0x16242738d290e8e 0x1e5401e811d077e))) (q (q (w 0x2b346558224867b 0x240c014433f807a 0xcfc2768444868f 0x29d401e8acd0896) (w 0x3e5419e433f812e 0xcfc52e811d067b 0xcc2b08acb0d22 0x2b343ca8b2513a6)) (q (w 0x39ea19fcaab007a 0x297411b8c8309d6 0xcc7638b87088a 0x1dbc262803d159a) (w 0xcfc3a28aab1596 0xa0a19fce1b15a6 0x158419f434b9eca 0xcfe6728e1b15a6)))))))) (q (q (q (q (q (q (q (w 0x2f341c7857d1d55 0xdbe132878f1626 0x224a19fc33f1525 0x19141a790c706de) (w 0x1d9c354436f8d26 0x101407285df104e 0xe16262818286ff 0x1bb439c8e391c4d)) (q (w 0x2c4c5e68e511d56 0x207a1c7c2650f22 0xf145ed4395812e 0x16ac0308ad28733) (w 0x1c7a1ceca750b5a 0xe544c6439f8dc6 0x7421caca75073a 0x227a1cec58500ae))) (q (q (w 0xd7c18043a3863e 0xea616482bf056a 0x81c228911d12cd 0xcfc56b89b1177a) (w 0x7545bc43ab872a 0xebe08090aa875b 0x22a458b8b2702fd 0x5fe4978927124a)) (q (w 0xf456686990449 0x386c5698aab0d1a 0x2e7c4798346844b 0x2b2c45088a505ba) (w 0x20bc23e86b3113e 0x2e1c52e844d05b6 0x2b341ca833f15ae 0x2b5416dc775007a)))) (q (q (q (w 0x2b4c22c8e1b15a6 0x14e40ba42dd9c36 0xee622287ba868f 0xeee70d8ad317be) (w 0xef670d8ba715a5 0xf1611b90db2015 0xf4566814f01aa 0xe542038e1b15a6)) (q (w 0x2aea1e3c3bb05ba 0xefc1e3811d0b22 0x2b4c1de86b31596 0x26c21decaab1c36) (w 0x1aec07884431eda 0x164455d811d029e 0x1acc5658aab0ed2 0xefc1de801b0cb2))) (q (q (w 0x2b4c1ca833f15ae 0x26c21dec2dd1c36 0x54407881d51b3a 0xe5419f8ad7029e) (w 0x2b4c1e583bd14ba 0xf1e16e876b1c36 0x177c0ea82e71361 0x2c5c45a8da70926)) (q (w 0x3ec1c488a11626 0x11342458365078e 0x9941ca833f15ae 0xf456683bd14ba) (w 0x386c56983cb0776 0xeaa1e3c2dd0ed6 0x53c0a980fb19c2 0xb741b289b101e2))))) (q (q (q (q (w 0xcfc56b844d0916 0xef452e8265072a 0xf2c1dd803d159a 0xf1a1d5ce1b15a6) (w 0xe5416e83ab081a 0x264c28783dc8757 0x252c6f788b51dae 0x30ac6028b13127e)) (q (w 0xd3c44f801f0516 0x1bc41d584070eda 0x29742268265035e 0xd943df83bb077a) (w 0x2b3c546822505ba 0x2b343c483950916 0x2b5c70d8ad3007a 0x9141bd4225867e))) (q (q (w 0x8bc06742dd81e6 0x162c3dd40cf84ba 0xeee5d887fa8757 0x8aa112c22519c9) (w 0x2d0456a43bd84ee 0xa5443c82db164e 0xe5419f8ad704ca 0x2b3434c822500be)) (q (w 0x3b8a1e3caab007a 0x2b4c1e38a5d077e 0x2aac4b385a9064e 0x17d4672806d00d2) (w 0xf1e11283951ed2 0xe941d0827b0505 0x36cc78b8bd084f7 0x9ec2218e6d04ba)))) (q (q (q (w 0x4741df814d03aa 0x336213dc799007a 0x45c72a8b130e8a 0xb0c14a810d10f2) (w 0xc9c13d8a5d04ca 0xb403889670d32 0x2b3401a806f005e 0x2b4c01e8799015a)) (q (w 0xcfc56b8aab0b52 0xf1c112805f072a 0xb6c672402f99ca 0x2b4c56a882f088a) (w 0x2b5c017882106ca 0xbe1ca848b067e 0x1c40a9410d9526 0xadc83382b2844b))) (q (q (w 0xe9c25c82b484f7 0x91c01a42b58742 0xa9e0368071054e 0xaa216dc1a91731) (w 0xaa61908e671daa 0xc8613b8269221d 0x1da15ac2b50565 0x1bc46df4077888a)) (q (w 0x8ec3284365889e 0x2fba11dc76d0da6 0x1921d0c0ff0386 0x14542cb40658f3e) (w 0x1b7c7f487e710c2 0x19221e3c77d0f96 0x4c02643c99196 0x211c863404d801a)))))) (q (q (q (q (q (w 0xf4e2d2810c879f 0x13c1678241056d 0x4945bf427184e2 0x1a921eac6d92132) (w 0x8ac01a8d15068e 0xf521a3c06d00e2 0x40d21eac7af0d4e 0xf8a139c27904e6)) (q (w 0x2f3449788a904ca 0x178400743d7924a 0x6cc52143d98bce 0x1e7c4e28d7507b2) (w 0x1341e9860f0f96 0x189a0d9cfeb0fb2 0xc0432e8c8b0ff2 0x2dfc77483eb0ea2))) (q (q (w 0x1dec36c87d9009a 0x6cc10f43db8496 0x4bc0c641b39042 0x257418680a687bb) (w 0x36dc4f0818b1796 0x1c7a053c60d09be 0xf8638390cf0562 0xf8e098871514b1)) (q (w 0x6cc7f580371935 0xf5a0d9c18707a6 0x22a422e8c890cde 0x422464543eb925e) (w 0x134125817303de 0x16b44c1404d8fb2 0x1b9c01d825283df 0x94e36c87368077)))) (q (q (q (w 0xfc60d988270c61 0x3d47d48de31121 0xfc61f88c9a8823 0x272a06fc54b01bd) (w 0x41e3cf860f020e 0x2a6a20ac73f1add 0x31846cf44178d4e 0x1ca220cc6f51c76)) (q (w 0x93e374824f099a 0x106e0e18215095d 0xfca211c1c31f99 0x3d400743f3841e) (w 0x10a645684278a6a 0xf4c7f58431830e 0x2c647a5444187e2 0xe2426a86ed01f6))) (q (q (w 0x183c1328ca307ae 0xaba1ebc92f1152 0x152c007427184e2 0x390c3078fea889f) (w 0x3d2a22dc3d30882 0x1e74165868b00b2 0x35d43a886f51632 0x15441cf42cb8c1e)) (q (w 0xb2c26f800f073f 0x11b41a08feb0597 0x35ec1f8845b08c6 0x110622086f507a6) (w 0x3c2a888cd1fd5 0x11043e684691ee6 0xd21f8c3d307e2 0x3d2a006c00d0026))))) (q (q (q (q (w 0x93c01a812b036a 0x88c371872312be 0x4b43a98755001a 0x15443d0860f1a36) (w 0x1f342348f73001e 0x4b61f881868027 0x2ada006c0170019 0x4b40d98ab91032)) (q (w 0x4b622e889e802f 0x2bf45748a6913ba 0x6d620981688367 0x3a00bc5a9002d) (w 0xcbc007424f9a96 0xcbe10a8d4b1aa2 0x1b41f8c0710069 0x116e2d2833e8883))) (q (q (w 0x1faa22fc3610881 0x22f40f988610482 0xb643be879f023a 0x43c07585c283e7) (w 0x9d40958bea821f 0x3b642c1412b85a6 0x204440987531f3a 0x107c1e444718f3e)) (q (w 0x158c59b8dc50eba 0x255c1e3800f0c32 0x1f2c4e2877d03e6 0xada0f9c79f044e) (w 0x2f94151827107e2 0x91c12580f11712 0x89e0b982d90efe 0x2fa138c43b05e9)))) (q (q (q (w 0x5c664844b04d6 0xb2469a40bf8f0a 0xf260c889b485eb 0xf6221dcbd7001d) (w 0x3a239ca431cb6 0x396c1f444758dbe 0x183c3cf85a9156e 0x1fb223bcfeb08b6)) (q (w 0x11e64e286e107b2 0x3c16783ed17a9 0x271406e84790dfa 0x3a133c26711d2) (w 0x284c00744798bd2 0x183c07a80df0416 0x1d6c69484e688f7 0xb242a18fc301be))) (q (q (w 0x126e2d689908903 0x15d422181eb18b9 0x11ec2388963135a 0xd3c2d689891c96) (w 0x12863078765002e 0x128452c8481030d 0x116c307879f0b52 0x3fac23b84070fb2)) (q (w 0x61c0f98d488943 0x16a452c41f38942 0x2e642d48dc2894f 0x20c5d584a70f0e) (w 0x284c7d481d50a36 0x41c00787570aa2 0x120423880df0886 0x1d9400b80f508f6))))))) (q (q (q (q (q (q (w 0x1e7c22d860f0942 0x3fac0c381f30fb2 0x1e7c30784728107 0x11ce0f58b9883e7) (w 0x2662041c0831935 0x19413343338666 0x10c422d4065801a 0x82460c40838106)) (q (w 0x20e0418fea8863 0x3f4a240c9c507b1 0x34307879f07ba 0xb9e10582e687bb) (w 0x9ea250c2a3056d 0x3a02ec2b300ba 0x1e1c53044a98c32 0x138c18a44b38f0a))) (q (q (w 0x12e667a86830d0e 0x47416483bd0569 0x9a4323837704ee 0x4741648bd0877b) (w 0x12f62a8800e8977 0x35d43a884190782 0x3fac1e0cd7b0c1e 0x20c13c845b001a)) (q (w 0x3254162800e8107 0x325400742c58dea 0xe02260c9c5078e 0x9cc01c82cf06b6) (w 0x191c13e81730efe 0xb12266c279001a 0x3fc37a827919e6 0x133e30784ba858b)))) (q (q (q (w 0xe3a268d00b14bd 0x161c2c2875309aa 0xe3e65780fb0f3e 0x3b0a141c30d0505) (w 0xebc1454207840e 0x3324225825f018a 0xd3c4548263002e 0x3c4c4ad40c58f0e)) (q (w 0x40321d7c289134a 0x3a26dc35b06ba 0x13863a987d11a22 0x10be3bf842f0a31) (w 0x1f52271c9010071 0x45c36a44eb86b6 0xd5c2af891a89db 0xd3c709840e89df))) (q (q (w 0x1d9c3d5892f108e 0x2dea207c787002e 0x4040038235178e 0x220444f8caf04ca) (w 0xd3c3c38263108e 0x15414140079152 0x294c01889808507 0x13d608e8c6e89e7)) (q (w 0x38144e283c70951 0x17740b644a98f3e 0x11c20b6c7e10fbe 0x13de30788130dea) (w 0x264227cc44308b6 0x3faa27dca610a86 0xd0400944f989f2 0x20c3d48a691502))))) (q (q (q (q (w 0xfce1f989748027 0x359a27bc4f708a5 0x1a34041800d0782 0x140604186a11552) (w 0x14163cf860f1b81 0x2a02284c0d51825 0x212a286ca6908d2 0x24421d4513869e)) (q (w 0x246307879f1cb6 0x1eac397872d20bd 0x22e45cf8b171782 0x5c2038491116e) (w 0x1f44007443b8eca 0x183c3cf8f731022 0x1d4c37a84fa8a33 0x183c3cf88111026))) (q (q (w 0x29641ee816689f7 0x11dc21d85ad0b52 0x14867f584f908b6 0x12441fb82670c61) (w 0x1e1c3d5892f117e 0x5c27c87650a42 0x1382295c45b001a 0x183c6ba860f1426)) (q (w 0x26d423d81868a5f 0x99c295840d0a5e 0x12540ea800d07ae 0x24bc45f849107ee) (w 0x1d9429087870f56 0x5c27c808308b6 0x1bd400942679fd6 0x3470285051026)))) (q (q (q (w 0x35d420840138c1e 0x183c3e580650902 0x194286801280cb 0x183c45688b28027) (w 0x4d41ee84f28823 0x164c13384f68903 0x109c459449588b6 0x109e30780df0822)) (q (w 0xd04179c2f30ae5 0x7bc234846308da 0x19400687a9084e 0x104427041ef8106) (w 0xd063078d7501be 0x11a474f846d05e5 0x32e40f7834115e6 0x19400680170f52))) (q (q (w 0x29e2009c0130106 0x7be3c284b308d2 0x183c24081231305 0x29642348a708247) (w 0xbce13384950b52 0x26421a0c59309ed 0x2ba40da8e1f084e 0x6d4018849a836b)) (q (w 0x19453c846f13ae 0x99c64d40658f0e 0x3a7c23682ca836b 0x1bd46bd81b508c6) (w 0x22a4423834100ca 0x1e1c3d5892f07ae 0x99c22982f3070e 0x3400b859308b6)))))) (q (q (q (q (q (w 0x19627c87650106 0x116c03285930a01 0x130437e886080cb 0x307a0dac79f1196) (w 0x178c23c4267880e 0x1bd46bd82ca85e7 0x392c4b142cb857a 0x20c19385a9030e)) (q (w 0xd067f5845b00ca 0x7be3c281ef09f5 0x146421383f314e1 0x1eac49380131972) (w 0x1d9400b812303de 0x114c30784770fb2 0x16b422d85930682 0x110c23840138b52))) (q (q (w 0x1eac557860f07ae 0x5c2d480130f0e 0xd0422980830eca 0x28da009c45b0b26) (w 0x1bd440984690596 0xc640068c9b0c1e 0x164c1a0845300ca 0x359c009406588b6)) (q (w 0xa2a009c08300ca 0x105c0074065880e 0x139a041c6f51af6 0xa32091c0570ab6) (w 0x14a400741ef810e 0x3413c83c08517 0xb2e1258f04851b 0x159408880e901a5)))) (q (q (q (w 0xea451d844081a7 0x96a1a0c27904ee 0x256409b425b8496 0x11021d4c6c50d82) (w 0xef20e6c1cd02be 0x266c6ec83d78f46 0xfce00990f314d6 0x271c6ed83d713ad)) (q (w 0x2b8a1ebc9cf0d2a 0x104655c8aeb2016 0x407c00781610391 0x7e42168c3913ca) (w 0xb244cb4161801a 0xa2c42b41c98b16 0x196c1fb8403174a 0x310417b83f707f2))) (q (q (w 0x1114417428b801a 0xd02201cfe507f3 0x17644dc4341801a 0x3dc30c8474882f) (w 0x3de00689c51642 0xa7c14c870719e5 0x1e9c55383a504de 0x100c2eb8af884df)) (q (w 0x169c5a687ba8533 0x100c14c84450bae 0x8dc86d8e7e8533 0x100e2428ade853f) (w 0x6aa198c3bf0661 0x114e7f28427807a 0x2fc222dc265187d 0x99420281ed1046))))) (q (q (q (q (w 0x35044d98ae3069e 0x3dc4178b870d66 0x32cc60441ed8eea 0xa2c1e788fa88c7) (w 0x118c57a841114d6 0x20bc5c386b30576 0xf42e6877501ee 0x4d44c285d50b9e)) (q (w 0x25d2145cc010126 0xe421e7c5d90b4e 0xf3c0f68b871966 0x1c5c3ba80f72036) (w 0x175c7f284530516 0x2b320f6c5cd0532 0x23144c741918322 0x13f425e428b8932))) (q (q (w 0xe4658d90b10533 0xf3e3b684070b8d 0x17d43b684070515 0x31ec09185848517) (w 0x38414f85028247 0x20d4228899a88a7 0x263c4bb894f046e 0x149c26184531312)) (q (w 0x42c432181d50326 0x15446a6828107ee 0x3c34686df174a 0x2c6c2158e0d07f2) (w 0x1e6407b802f0bee 0x7b42e6803d0322 0x114e0f6802e8327 0xa2e40e8ff30515)))) (q (q (q (w 0x254a231cb770925 0x118a234c9771522 0x11a42288ccb0e5e 0x20743df828b046e) (w 0xa2e2fa84070ee6 0x266c070856f053d 0x7541458aeb15c6 0x3ea431c8d4d0c86)) (q (w 0x13f400785510502 0x17342bc85f71636 0x3a145c407007a 0x2312234c54d0aa6) (w 0x1dcc4c889d701c2 0x64c145867a88db 0x271a145c45303da 0xe44145446f88a2))) (q (q (w 0x11ba145c4530b9a 0x11b43c48463089a 0x11b6203881d0f7e 0x29ac3c8816f2179) (w 0x11b44cd8aeb13be 0x353432185f503aa 0x162c2a88fa90c72 0x2c6c27e87bb001e)) (q (w 0x5be203803d088a 0x211c7b5856d0ce9 0xd2236c94b128a 0x5440a9811b01de) (w 0x82c0fb80ad0882 0x19ec229828b02de 0x5be0f685cd0326 0xb3c3838843073d))))))))) (q (q (q (q (q (q (q (q (w 0x1f9c49183e10f9e 0x3c36f855101ba 0x3dc3ba803d1636 0x19ec0c9c00d0856) (w 0x7de017848b0b9a 0xa62145c5df13ed 0xa6630786391bc2 0xa2e2ef828b12e9)) (q (w 0xfe433d41f783ee 0x11b404d439f83ee 0x26cc2c58645134a 0x1e2422285f70f76) (w 0x26f43df803d136a 0xe7c2e682990bbe 0x5bc0f6802f03ee 0x1e24228846283ef))) (q (q (w 0x26d42fa81d5177a 0x20743df86390c86 0x19ec51e85510bbe 0x2c6c27e8193001e) (w 0xbc01e848b0b9a 0x32842269092873f 0x1d4c77f89de88a7 0x1b9458987e71992)) (q (w 0xdc46508ae31126 0x3c535879104ca 0x3c842158bcf215e 0x2bac2ef867b0eea) (w 0xf41cf89bd2102 0x173401782990f32 0x7b40b781f708b2 0x36fa0b7d107005f)))) (q (q (q (w 0x1d2406d41f7964e 0x12f406dc563222a 0x2f2c08b863b19d6 0x42a1b8c20b0c22) (w 0xe7e500863d0aa2 0x51405582bd1825 0x21c471804b016e 0xd0c28483ce88db)) (q (w 0xf3e40e848b0632 0xf3c025846d0e79 0x2be44ed848b010e 0x191c6b68074879f) (w 0xaac5738adf0d4e 0x1cbc3c48b9f0296 0x118c45b80d50f02 0x25bc0f0911d18e2))) (q (q (w 0x114440e8345079e 0x2bec52885510f7e 0x17d4306860f0216 0x101c3b9837113b6) (w 0x18f4105839f15f2 0x1cc0f743cf8416 0x1b414e822a83df 0x1e340a5814d14ce)) (q (w 0x784638846301aa 0x20741a281ef12de 0x2bec52887bf08a2 0x82c2fa860f0216) (w 0xf3c31e840713b6 0x82c3b9839f15f2 0x7b4569816f06e2 0xc3a115c02f0b9a))))) (q (q (q (q (w 0x47448c81350392 0x10da0e4c1350392 0x2c6c007429d9a0e 0x11b65eb842b086f) (w 0x100a237c5df15f1 0xf845af822f046e 0xf864b7848b064e 0x299c38f831916b9)) (q (w 0x9be3b9826f0e0e 0x19fc5ae82bf14cd 0x9e439187190632 0x1b7c426833904de) (w 0x474152426f8ee6 0x3941f042a581f6 0x248c14e82a504de 0x276c36f80dd08a2))) (q (q (w 0x42c0ea82130c6a 0x11b41cf860d0c22 0x1fcc4dc84050916 0xa96109832a84df) (w 0x5bc11585cd04dd 0x11bc0f6802f15a6 0x5be017822b1372 0x15440078d7b01e9)) (q (w 0x2bec115cfa91bc6 0x7b40178ad302de 0x16ac4c7402f8b9a 0x66c108899082df) (w 0x5bc0f6c03d0b56 0x10841fc8f2115e6 0xafe41786b3005e 0xcae53a85d71501)))) (q (q (q (w 0xce622285b90f75 0x18423f85d71529 0xafe01782bf0656 0x7740fc84610955) (w 0x2efc00f41f9801a 0x108200fc7712062 0x1c2a1f0c02f0b56 0xf844c1899b211a)) (q (w 0xf8601785cd0eea 0xf845da85b10655 0xbc1ca82bf005e 0x10b40f381f8857f) (w 0x2b4a0f3c00d03ba 0x7e615f80c18182 0x7744f28e07146d 0x66c79041dd801a))) (q (q (w 0xa2c16b419b8262 0x1544321820f0336 0x173458d84fd001e 0xbc57981f9220e) (w 0x83e038834483f3 0x105a145c3a1082d 0x29fc2e68b7f085a 0x161c2e28a8a857f)) (q (w 0x78c4b743959f2a 0x3ec1a28e211846 0x3fb40ce8155072a 0x2b9c3d18ba11472) (w 0x17f41a790310f1a 0x2bec4ed8a6708ba 0x7740f3833b0d9e 0x10b44f28f890412)))))) (q (q (q (q (q (w 0xafc56f85d91372 0x7e42e68af90516 0x34569802f14fe 0x534088844083bb) (w 0x7720a9c15303c7 0x11ba0eecad30bae 0xbc53f81f9006e 0xcbc4dc41e783ba)) (q (w 0xbc53f81dd03ce 0x7e422c81dd83f2 0x294c00f8a7683cf 0x20bc5418b870d66) (w 0x79c195877501ee 0x77417680970b9a 0x7e01781f9026a 0x269c0c985df05ad))) (q (q (w 0xe4422c80970b9a 0xbc0fc81dd003e 0xb2c56f401f8b9a 0x7767f28ad2805f) (w 0x79e203876d1f5d 0x16343ad8283154d 0x184443541f980ae 0x3416742838f4e)) (q (w 0xafe00688608517 0x12fa165c00d17e9 0x344ab42cf801a 0xcee006851c8657) (w 0x39c21cac00d1d79 0x3447643a1801a 0xa6e006829a87c3 0x4082201c00d08c9)))) (q (q (q (w 0x3459f4417801a 0x4860068120885b 0x1eba1f7c00d07dd 0x345d94461801a) (w 0x11be0068a4888cb 0x28fa23ac00d20c9 0x344214477801a 0x4be006812e88f3)) (q (w 0x88a0f2c00d03c9 0x3457b4223801a 0x74e00681d288ff 0x89a1e8c00d07a1) (w 0x341e34227801a 0x7ce00681f2878f 0x1062180c00d0601 0x341ea4419801a))) (q (q (w 0xf0600683c087ab 0x12a2240c00d0981 0x340da4495801a 0x2dc18a8664801b) (w 0x100c17782f10096 0x85c16584ad08ce 0x9413041b58aae 0x1a4c32287891a56)) (q (w 0x17ac1ed40259cfe 0x7e60fc81d0842f 0x7e2130c83d1795 0x47488a82011f82) (w 0x3f0c02b86a50f4e 0xd345c88ca483f3 0x106c43982288597 0x2ccc07f84ad08ee))))) (q (q (q (q (w 0x8a610a8d4b006e 0x11743fb826113b5 0x2f3449f889f193e 0x5a444988471626) (w 0x2ad453382290d32 0x1efc57389b90826 0xdc57c842915f6 0x98653f910703ba)) (q (w 0xedc141808913b5 0x8a2044d107070e 0x431448b4229858a 0xdc3088117040a) (w 0x17d45094205842a 0x4454376800f1006 0xe3412e80fb0d06 0x8144ed845d0716))) (q (q (w 0x1a9c57d87bf0f1a 0x2c4c59386470106 0x5a41c2889315be 0x9841a787a30452) (w 0x352c209808914ce 0x77401b821515f2 0x2ad44dc910714fe 0x35c07186ca8113)) (q (w 0x211c33a80d7869e 0x76c49f826b1152 0x11340138da7180a 0x1db43c8834f080a) (w 0x25bc68689da804f 0x18346a589e10402 0x2bec137907b0a52 0x2a74576801f0122)))) (q (q (q (w 0x38e88389b9080a 0x15dc18c84c5005d 0x7ac2a8855916ba 0x25bc2f981070886) (w 0x3d411580df08e2 0x9c57d860f1c96 0x237476680e315f2 0x224c44d8b13108a)) (q (w 0x15e43b980e51942 0x4d454e8aed003e 0x2241a78ab51372 0x441c5738fe515a6) (w 0x2c4c307838e804f 0x3284229889315f6 0x3f9456980270d32 0x22455a89b90f22))) (q (q (w 0x2f4c379402795ce 0x2b7c36786450d22 0xe9414e8d690fd2 0x1d143ad84d504ba) (w 0x3f0c25d82010ea6 0x41ec3068d4b1f2a 0x24457d878904de 0x2b9c044848b156a)) (q (w 0xb240ee811d0f4e 0xbe883802714ce 0x1d5c74d82490cc5 0x3e5435280350e8a) (w 0x4743d3860d0316 0x56418340e38592 0x2fb2114c81d08a2 0x276c3088201148a))))))) (q (q (q (q (q (q (w 0x55403e807f0452 0x2194593817d0302 0x7c6d3893f126a 0x7ac8838405153a) (w 0x26e4072876d12de 0x133c06f817480fb 0x1f457d860f1fa6 0xb24152802f15f2)) (q (w 0x299c08e8ae70112 0xbe88381dd004e 0x9ba03ec2c90681 0x97457c807b20f6) (w 0x2c4c49f8c0d1b4e 0x32843b98893108e 0xa345338afb069e 0x7c017807d04f2))) (q (q (w 0x26e40448405220e 0x248c158402f83ba 0x1c7c3a987e905c6 0x14fc2a58f9513c2) (w 0x9bc2f3907b0216 0x24484a86d915f6 0x441c08e81dd0916 0x3941e28adf0f4e)) (q (w 0xbc4dc8089080a 0x2b9c55a802714ce 0x13a41a98e6e80f7 0x8c411a8847179a) (w 0x2fe449f893503e2 0x1e243df8da7103a 0x1dcc0728699080a 0x146c0c4883480ff)))) (q (q (q (w 0x17cc22189db03b2 0x1b7423881f912de 0x392c11587450eae 0x2bec6cc82230c1e) (w 0x2b7c03d8af900fe 0x1e9c88a80e5078a 0x9c34c8a67023a 0x2bb454e801f15ce)) (q (w 0x7744dc8405156a 0x9e044802f220e 0x41ec03dc6f7014d 0x2240488afb04de) (w 0x1fe013910703ba 0x130c11786a71e05 0xe140f88bf915be 0x38d488a8a8b01ca))) (q (q (w 0x1efc40e8a67023a 0x101455a801f04da 0xbc88381dd1372 0x9c3d186690112) (w 0x1fe03f8af90eda 0xc9c56f830314cd 0x1a34353854300c6 0x392c1e08b1912de)) (q (w 0x1fc57d86f50c1e 0x10140ee802f004e 0x26e48838ab50112 0x5640ab8024804f) (w 0x5f40c082df02b6 0x2f3447b884516ea 0x224c44c889b0992 0x1dcc0728369053e))))) (q (q (q (q (w 0x3a42204025846e 0x10c2017c151029a 0xbc08883450882 0x2d8488380270412) (w 0x1fe53f9107026a 0x22608281011065 0x40dc0a5809d1fd9 0x9c1058371022e)) (q (w 0x334c220409da20e 0x18445e5809d00ae 0x774013820b022e 0x1e433a409da20e) (w 0x40dc1cf8af9080e 0x3547f687731f62 0x9c105801f0296 0x17ac1cf4079a20e))) (q (q (w 0x6e41a28078814f 0x79c0f0896f00e6 0x1fc0e48a67003e 0x441c10580a715f2) (w 0x11ec57d4079804e 0x2744ed80a700f2 0x441c01381dd0416 0x9c19781dc80ff)) (q (w 0x352c81b409da20e 0x1fc04e8a7f079e 0x441c01381dd0416 0x1e603c8afa80ff) (w 0xe3204ec4df206d 0x24fc4549063020a 0x112c1a7878d1b4e 0x2745e540a7880e)))) (q (q (q (w 0x1fc013910706e2 0x1fc1468078813b 0x1e60ee809d13b6 0x36dc4ae830d04fd) (w 0x137c306818b013b 0xf3c81b8e350dee 0x7741978a7f00f2 0x9e03f8027220e)) (q (w 0xe7203cc58b0849 0x3baa03fc6110886 0x4165e58d4711ca 0x101c032893f1b4d) (w 0x412032c44d0f1a 0x101401241058402 0x297c2f88aca804b 0x23fc3e186d682eb))) (q (q (w 0x60665b82670da6 0xadc330815d0d99 0xaf411686dd0486 0x9c19c8af282bb) (w 0xabc14382b68313 0x6e62d582ec8317 0xe144c0841712e9 0x66c16b821103da)) (q (w 0x6144cd898d131e 0x66e03086b30372 0x17dc3dd81ed131d 0x24c0cd81851336) (w 0x2bcc0c4802700c2 0x11c424f8862830b 0xf430781b70032 0x9c0308093152a)))))) (q (q (q (q (q (w 0x2632030caf3030a 0xeac52c41858126 0x24fc4238f630b56 0x101c3b684451b4e) (w 0x24c1fc867b18c6 0x2604593809a8313 0x101c6d3858b126a 0x263470682d70f76)) (q (w 0x266c4c787710126 0x17dc3cc84450312 0x352c10189ce8137 0x27dc1ec81e9004a) (w 0x122c2ab84d70326 0xf45578ab1150a 0x292c1914025955a 0xa5c43d8b9f1356))) (q (q (w 0x946168963064e 0x2ab411b869301c2 0xf42d58aaf1556 0x273a012c09b0bee) (w 0x16ac5558963091a 0x24fc45f8ee51f4a 0x1db4203881d1b4e 0x24c63180250cf6)) (q (w 0x18400f80270136 0x2d4c5258974804b 0xa04106824e81c3 0x302c4c684fd01c2) (w 0x220442390bb129e 0x1a6411b900b11f6 0x944c88989131e 0xf400f85f70136)))) (q (q (q (w 0x432012c061004e 0x9c204dc4450a82 0x5412c85e90a46 0x1c2437d87110012) (w 0x36043a98b190382 0xbec11183971b32 0x6dc23887b50122 0x13f414c860f0a82)) (q (w 0x24c2b0809b19b6 0x1842458799007a 0x253a004c027004a 0xe1441a8975041a) (w 0x110c0ea8237080e 0x263c34684451332 0x150404882e50032 0x24c4c6860f0bee))) (q (q (w 0x18401280091312 0x169c0864009804e 0x18604b87c8804b 0x21fc48180290575) (w 0x22844528b9f11e6 0x302422681ab113e 0x1acc88c803d0137 0x2ba2070c45900c2)) (q (w 0x18b4600418984da 0x20bc88c8c090312 0x18422c803d01c2 0xb2c48c83ee81c3) (w 0x258c15581fd1e3a 0x2c9c66a85a3155a 0x24fc49a88bf108e 0x208c60084071b4e))))) (q (q (q (q (w 0xefc08b80ad0f32 0x29545b191190ee6 0x11643cc80e1077e 0x375465540e180c2) (w 0x2bac53589df15c6 0x2e1c34686b30136 0x18401e8775105e 0x273a04dc0e108b2)) (q (w 0x1846008d7d0b46 0x26e88c809b01c2 0x4344b0803d0209 0x3ff40a840e18136) (w 0x2a043a28bb70306 0x4741df8bcf170e 0x315453b821114a6 0x29e45418a750bee))) (q (q (w 0x25c3cc803d14e2 0x20d44f0896a8307 0x8dc20281db027a 0x2b644da8193089a) (w 0x2b34530819113ae 0x1f6404b803d155e 0x1acc3468775170e 0x17ac1c8413d905e)) (q (w 0x240c0148acb0b6e 0x22945cf88f310fe 0xd3c226889f1142 0xf62014c82f0d66) (w 0x16040c9c2131e1e 0x23ec44090bb12b6 0x296452f82372016 0x1acc09e802914ba)))) (q (q (q (w 0x1dd44178b870d1a 0x75419889b48053 0x47422889e71fc2 0x207401e8a6113ae) (w 0x101c6d3893f117e 0x17dc268413d8eda 0x402c4ea419b94b2 0x644d841ab939e)) (q (w 0x2c240ea85f50662 0x6ac22889e71fc2 0x1e240cd811d14aa 0x22fc59388f5027a) (w 0x24fc49a893b00ca 0x1db42038da7103a 0x3840c180290cf6 0xd2014c4590136))) (q (q (w 0xefc1988a451232 0x25cc5358213023a 0x22045e690bb05aa 0x2b8c47d88f1046e) (w 0x1a643b985f70822 0x2bac57a8ab915ae 0x26c22c81830052 0x3322014c0ad007a)) (q (w 0x9944ee8ae11c2e 0x4394342409b8f22 0x3fa41b386ed0576 0x3dc00785150bda) (w 0x1e643ba89c50f96 0x2b601e80f50ac2 0x11c426a84430745 0x602070c62318ca)))))))) (q (q (q (q (q (q (w 0x38404d84071052 0x191411b86932062 0xd3c05682bb0ee2 0x15840308097007a) (w 0x3024213802908b2 0x2e1c3a2833c80c3 0x23c204dc799023a 0x183c70b8791071e)) (q (w 0x29dc52986992016 0x2b65388a7914ea 0x11ec33d83851369 0x2abc5668ad90122) (w 0x24622c803d0ac2 0x3863ba81f3067d 0x7ac193844316b9 0x11ec4b484711366))) (q (q (w 0x2b2c0ba8e4b0c1e 0x158422c809b015a 0x19ec3b6803d012e 0x19140dd40f581c2) (w 0x11ec4d240f78d26 0x3dc52e8a59070a 0x38433d840701ea 0x26c03080ad0122)) (q (w 0xf4014856108b2 0x20740324029812e 0xa400440618eda 0x1a0a004c01f004e) (w 0x7e323827704d2 0x9e034806f059d 0x9dc1d3845f0569 0xa616487a504f2)))) (q (q (q (w 0x2b12032c06f1891 0x1be55a80090b22 0x2aa048c1cd0295 0xb8c0428cb50096) (w 0x2160d18c130872 0x26e1db83490369 0x20742488b6b1b7d 0x2b60bd898a8157)) (q (w 0x2b1a03cc79b00f1 0x25c53840e18016 0x325c33a40979312 0x3a5207ac34f04ca) (w 0x1d4464540f78012 0x165407b413d9dd2 0x5d67838aac81ef 0x29ba0bdc555001d))) (q (q (w 0x75c4d34181838e 0xf40c48aea8307 0x3d1c25e418980de 0x82c31e86092162) (w 0x66e105825505e6 0x5d41df856114bd 0x3dc2c780ac82eb 0x164404b41ab8012)) (q (w 0x1bc00480f7015a 0x3dc82780ac812f 0x116403741b58012 0x15c407a41b9836a) (w 0x13640c4851700c2 0x25c00480f7015a 0x2b42c88ab90372 0xa82030c00901ee))))) (q (q (q (q (w 0xf410081151e5e 0x258a07ac3bf0f36 0x36242df85cd0b02 0x1eec3a380f5139e) (w 0x6e452c83bf170e 0x101c2c88773036a 0x163c08680970a2e 0x1bc00480f7015a)) (q (w 0x2b42c88ab900c2 0x2b2030c00901ee 0x3d607b80090b22 0x3d408ac03d155d) (w 0xdbc556418980de 0x2b426c8a3d0312 0x66c22c8561012e 0x2407b81ab021a))) (q (q (w 0x3d403781b500c2 0x56425a82cc8313 0x76c0be815b02ae 0x23dc42289cf0476) (w 0x226444d8f57179a 0xefc26584c91126 0x29642ef829f1496 0x261455889ad0aea)) (q (w 0x25c26c8a3d0a2e 0x1e3c0d5810d0336 0x191400480f7015a 0x5d422c81150d26) (w 0x3d40da80610312 0x16bc086400980de 0x7e3d2801e80c3 0x29ea037c5a50011)))) (q (q (q (w 0x2bd457889590262 0x25e36286c1026e 0x312c22b81a707c9 0x24bc00b840106a2) (w 0x243c18925164e 0x1c5453540f58f7e 0x4c44cc40f78262 0x169456641158666)) (q (w 0x4c88b41578012 0x4c535415b8012 0x5f60098aea82eb 0x3a092c12507b5) (w 0x4c57e41898c0e 0x69e00989de8337 0x2b5a0d5c0131505 0x21c04241b58026))) (q (q (w 0x6e62a8844e810b 0x220ddc01315e9 0x1d9c37f41c18b52 0xb6c3a541c78012) (w 0x22a42268f9f16d2 0x1eac4928b27125e 0x243c180170ece 0x736377849c8393)) (q (w 0x101c3df81c90ce9 0x380c1ec803a8393 0x1a9c24286d90ef6 0x26d201dc3630c8e) (w 0x2b5a0c8cae90322 0x3de0cd801301ee 0x2aaa0ebc01315c5 0x2b42022ca71008a)))))) (q (q (q (q (w 0x30fc502825d0bea 0x22a40048017089a 0x7664928b27125e 0x2aa20f3c0131591) (w 0x4c08141e98a2e 0x29c41f18aaa8207 0x7c62d6800883db 0x6aa04bc097159d)) (q (w 0x85c55640f781ee 0x4c55c41fd935a 0x84600989bc841b 0x2aac53882d114b1) (w 0x1d9c2038180842f 0x6620c0c0090f06 0x180c5cf8b170442 0x22dc28785d10ae2))) (q (q (w 0x3f1c63589e708c6 0x1efc3c18767002e 0x26220ccc4510012 0x266a0f8c1f10382) (w 0x1a6c55e42218026 0x2403e82239552 0x8a60048bab03e2 0x14ec014811909c9)) (q (w 0x1e9400f8321077a 0x16a4557401f83e2 0x24114801f0053 0x29c32689348233) (w 0x15ac2b880d90fc2 0x12dc203867506d6 0x74c8768ddb089a 0x58c189820b065e)))) (q (q (w 0x26143b380170f7e 0x1e1c1a781f1026a 0x240098dd91bba 0xc640f0880083a7) (w 0x1fe42fa89630e32 0xfa42c085510dbe 0x2400b83d9001e 0x2002114c1f10856)) (q (w 0x190c38c831903aa 0x154436f87f90bea 0x1ec1ec800f08da 0xdc876842b089a) (w 0x7c400b81d31bd2 0x376408c8ddd0d1a 0xc7400482230026 0x74e0048bab0012)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,39553070139976034612735857433304835918872956878872),(2,421970241705587918949327415112471710703635),(3,4828276049761850214149356396328515541492031512),(4,983093),(5,139104932773974),(6,1148557008570081332),(7,14631420108),(9,2089081),(10,119860593524871),(11,1056889),(12,1121520017173307552),(13,100609676443681),(15,1040457420285321256),(17,2576175539736011313429877187059736),(18,1835033),(19,950343643813781641),(20,15436030054),(21,2596440602763943589763812707000349),(23,6789122481387425939496),(24,12953264180),(25,140204443902004),(26,9798992004),(27,1139534415212847257),(28,9003056068993060470933),(29,76473081517835373267820585),(30,2040039),(34,9334484886447974703157),(35,11437526295343385714695),(37,7674638256168252833927),(38,76473007694820935024934952),(41,626465669888562842399253364760),(43,15436669071),(45,136354475474968),(46,574473698805677192465142054952),(48,15033376841),(50,9150274191577006022776),(51,139104865665144),(53,1139534412393979956),(54,84121834545192),(55,794677),(56,84121834528808),(57,84122371432488),(58,648593671881523241),(59,1148554810553204776),(60,136904567087144),(61,1040455223410811033),(62,1040449723704746024),(63,69521536631036238330249279),(65,1148544913942257870),(66,2810193378061855516080963661631723765637455925),(68,14647012062339440762884),(69,119860929085644),(70,711654513232584737),(71,1121520012541624372),(72,4503165397588498834970622282596392),(73,1245281),(74,9371806280889344049310),(75,115461787295715459842441302),(76,708140088780875086135868735505),(77,1013416031312617617),(78,39549218668359811749198233164028362793),(79,1004420928095117408),(82,11437553313092724973609),(83,11693429366127789335075840473754886709850700767250),(84,4503205020737253030085446568378502),(85,314474553264276580078841200688),(86,117655797940248),(88,16644243480),(92,14020390257524848025653),(95,29233489781371813320028865361350662802112445145106),(96,136354475475064),(97,1062177338530972410665328869395),(98,589389166433523642832739108047851985559556),(99,1491011),(100,127008962437172),(101,14362542104),(102,76473634987712128990503090),(103,8560081958505124519973),(104,10603446297),(105,968376734759198867),(107,3456776133339973017135667245935961229827940358),(109,8302021239695863947414),(110,139103322087612),(111,1135030816055353497),(112,136903559970902),(113,574473397533592605974364102696),(117,84122639949876),(118,707149264204210309),(120,86321931657268),(121,84122639835188),(122,113945944534655914513539103),(123,567521730890563648),(124,702643465285042229),(127,12953460776),(129,139102583242873),(130,8486515703683749240985),(131,9408875429215654789326),(132,9334881261495541506100),(133,9150598493086072537208),(134,1835104),(135,609140250887782074881512988724),(137,5152281742740121750094793346826382),(138,1013416029232005144),(140,6751981265019434606632),(143,1711438235534319676),(144,1040453574142976132),(145,4665511348961063143014308028604566),(146,1139537714687516712),(147,2596462902913688551228468728619046),(148,114852675792889671651434541),(149,968374534258720808),(150,93696436957029485011869727),(151,9076694401206528942132),(152,139103321989175),(153,316951037510577737357691641897),(155,7181353014),(158,1139538264443289764),(159,38387859353240412939870237),(160,549710364511162460422177718324),(161,302206466937805720125092042900195741319176),(163,38388006981236196735442973),(169,7932928701997742456872),(171,126458870415413),(173,15033417781),(174,76775349870732974551834664),(176,76472491059876182766100630),(177,38690238463192239662604317),(179,10201538584),(180,1387141674270367773),(181,136905574121687),(182,63140926257734657715683433578685120556),(183,125354526933065),(185,125905154768936),(186,100064014835766),(189,119860794867857),(190,126452293902438),(191,62642465764267981188646744037108670486),(192,34896920129756052148408557316846387822767640838150),(193,7084252321032924553241),(194,15033630744),(195,1245305),(196,1013432526134952140),(197,574473698252265859756737200168),(198,8191322743262508384308),(199,9298154414233064145051),(200,1035896090862026780),(201,9335065932723656007825),(202,316951037953304099828477124655),(203,66800826099900788803485832),(204,2576175534899164242260449407795231),(205,138546921832569),(208,139648178307193),(211,86869875302430),(213,105561572974656),(214,16980295766),(215,2596462902913688551228468929945641),(216,864777999537676313),(217,6288175926842787762340842975961129),(218,123153759019104),(219,1148552610590761175),(220,15101280465),(221,8456708203),(222,1072164286016540534145626316841),(223,314474552710676099483480530992),(224,598069),(225,106115288473640),(226,316951037916437633276406325289),(227,1387144423317872660),(228,762609452206721453886154399797),(230,4549869270968191055434630009641360353405714476),(231,557139516531424126707732455557),(233,68912645993709286285811752),(235,125352782274660),(236,7647042894578307240754746445193269),(238,16644833400),(241,64986551926765506207490088),(242,63776629951444050058035345),(243,117656200880214),(244,14362312776),(246,139094663954496),(247,7563885732483227066408),(248,1245237),(249,1148557009576796375),(251,124826313813719212006162494),(252,4665511348960878531441340158517289),(254,9335065866193605034012),(258,74357239909512896970981529),(259,66498484090637877402304657),(262,8456708168),(263,74961333605192469249458216),(264,85770363674652),(267,544988336302325814),(270,9002857885865545457716),(271,17046683769),(272,83571340419096),(274,6789122479188067000360),(275,1031410636598706216),(276,344404307499942024888133379475071905996831),(287,6789226065828122787972),(288,95118829191208),(290,90718635196456),(291,9002839860471919697972),(293,15638241320),(294,125905692565556),(295,1013429777355866272),(296,125905155432500),(297,9335124485017309995060),(299,1026915284114505769),(301,8596957448203126874152),(305,93696104699460626541699079),(307,2596457951153752716572166793347108),(310,38388006918185803495940137),(313,1108012517094187048),(314,100616522227752),(316,15638257704),(317,574473698252265853157117050920),(318,127008962355252),(319,819750800901324841),(320,123708816728209),(322,1035927981061619753),(324,9150449853405432553513),(325,12483674284),(326,1148544913673740328),(329,14362550358),(332,1148554809278431447),(333,8523409190179820527769),(337,11879702568),(338,8301863579623441440808),(339,73753072007977181578166312),(340,8194861038366854468184529692860454),(342,6789194543930004275240),(343,8560118009300832780328),(345,8560118003803140194344),(346,609136623815170812868958421032),(347,8560118009300698333224),(348,15033098265),(351,139100905914420),(353,21270224056100978138143382098443239432),(356,101717107744808),(358,32702415023542671729326757736682564768141433520132),(361,101717106917416),(363,138555177050236),(364,101715093651496),(366,6936804518167793008680),(368,136901613223976),(371,8301863581822665949236),(372,2311098319362070171003226719466445747760826454418290622488),(373,9150449853405433364521),(378,7932924198398114988072),(380,252559717098202302111119622148),(382,7646782895130054670844387771531317),(383,9150598476591250210840),(384,12483698728),(386,13134550210374361489413),(387,519972726879302066632230407426301267116063),(388,4787163702715595939796693677932606),(389,689131016531509288),(391,64986552030352146531819652),(392,7932955736791659372584),(393,1026906485068472348),(399,93997819861729392307134505),(402,10469974044),(404,980468157966578024442530897951),(405,1148557007630098484),(406,138003139313814),(407,1013428126611644569),(410,9076766458802043297844),(412,16711688232),(413,1139548157161881652),(418,9150553418602596302968),(419,8486470648441861120040),(421,8486502191232848289833),(428,12282388532),(429,12550823988),(430,12013690932),(433,127008962699471),(434,945824880326294207710267711535),(441,195728371441768),(442,71939794170730649237241908),(443,8560329705974398378119),(444,103914923008052),(445,846777896022474804),(446,9002857885867223318580),(447,37783396506504934417932317),(448,9002839868169239298100),(449,9002857882567748780084),(452,1396149973036613654),(457,96718788228421267012952081),(458,1040453574142902404),(460,1148554810553278516),(461,38690090862210358861701158),(462,69521425950588288814538902),(463,76473708689116732104900728),(464,76473561164703735578198173),(468,14093889002892570574913),(470,3833774070472906473797053997129790),(471,337592013149264528660112318194820608917520),(472,101717107744820),(473,136901614297140),(474,8302003193411047399448),(476,16711614504),(477,2596462902913983726134355124682784),(481,8117504253867792105581),(483,1148557009710850100),(484,1139537164662259740),(485,136901614051380),(486,7261652348468857451956025294110743),(488,9408807852128613900340),(489,1835129),(490,139103724937409),(491,532361975107836975897043599390),(492,139103322218702),(494,9408852905717811847220),(496,8191322755906690662532),(501,62644372528648775822812339073657937951),(504,689131016531525672),(505,64984411928786175843958808),(508,139104932782120),(519,20106723629176317131498320186482860038),(522,140204176163038),(524,1148555909259911376),(525,8301904131263286157352),(526,103916399468596),(527,139100906020916),(528,16710697024),(529,8301904132362797785128),(530,1121531562514907176),(533,139103322202327),(534,139102986289204),(535,8449410521610939695156),(536,7121271961105254645893),(537,139100905775156),(538,4095636603756207259692),(539,1013430877068910796),(541,37783396443433098956677168),(543,9298010295745312423989),(544,84122438541352),(547,139652339056761),(548,1026904286045216792),(556,16711360552),(557,93696436957034982704324649),(560,139103590424753),(561,2596462902913983654076761086853152),(562,12819341489),(564,123709689569425),(565,124825944802264998271033414),(566,1139534415682830551),(567,105015240130715),(568,1148544363716599998),(569,21270102396309607775916315100403965969),(570,74356280539203979342659716),(572,12483698833),(573,77078319195397383284564121),(574,136903627317300),(575,923324245542609030),(576,9408979023553499947060),(577,1144019871287656606),(578,139103724937380),(579,96718788228421268288118801),(580,519972726879294638690464212009996689719340),(586,1148557007630352436),(587,96718788228420167501340689),(592,8560118008750942519336),(593,4095636594410358423596),(594,2031768),(595,12214804534),(600,968387732626989209),(601,126456051998839),(603,765085332285368784425711026229),(604,609136625549358437523426361487),(606,123709689569486),(611,2596462901098639416655118619377684),(614,9076838541685451817000),(617,15302434948),(620,2072663),(621,1004401133798776884),(622,12027664488512367419398),(625,604184865318258786297902702644),(629,74357940935341591244529716),(630,7932816108158431928453),(631,124826092412252981700255763),(632,15053020595190753755202),(634,9076766462650870865972),(638,136904298946775),(639,4686036011203080994878),(645,114852675792889672658165829),(648,855785096552194183),(649,11363757329598632009769),(651,1015895),(662,13208332683068297371689),(673,999917328870596761),(676,15435874329),(686,136349643104280),(701,1031427681042202664),(704,123709823328401),(706,122060220711062),(719,139646433157145),(737,609140250887782074881311670324),(740,628949711360505988119847649435),(745,11602063193991935350354824634216382410221104119837),(749,10201342025),(763,16711983319),(765,139102583455768),(767,123315119551120690450546719),(768,7932969247588931018900),(770,34894779011852227108851717953745211829852907749406),(773,93091752515155400356765716),(782,15301640279),(791,8377402724799867251619418779992086),(792,16912449657),(793,1031444175261311109),(804,15436906723),(809,107598714970261185723138084),(810,9002857885867223064628),(812,136904768413748),(815,309521584181288422752305537053),(819,421971238626495623837783361260723659489286),(826,11363757335096324431892),(827,2596405942860879737304711298285585),(828,131407277514886),(829,138555176222816),(830,74357424422001724364054665),(834,13208364209366676987945),(849,38690312250158638896160815),(850,122060220588179),(862,136353803845657),(867,13208422760010325221414),(885,316950433342644675346402902038),(889,1603340847884836937),(902,12214255641),(905,7646782895130054670844387771473973),(933,767558490841733636093177479189),(935,117659958976566),(944,8560320694376492990597),(956,16712114228),(958,16980549684),(959,16443547700),(969,1135033558257049705),(987,1099005318041018564),(992,11843345687452890603540),(994,136904231796822),(1003,134698496884788),(1013,9002857885867558862900),(1020,1139538264174731440),(1022,6287839163020111044943508718927876),(1026,33249260523579137388331049),(1033,140203706269886),(1045,1148518520964980788),(1048,1769950938648330244),(1049,1787965337157812228),(1050,2109551357672841624852033526038545),(1052,1823994134176776196),(1056,5111771392894879038907413972549684),(1059,3547445),(1063,21104030033899525819814915468903825468),(1064,1744450650623841049373604325670916),(1068,3514649),(1071,139653412757623),(1073,136905573982392),(1075,3383583),(1086,3449129),(1087,3481897),(1088,3547433),(1090,15385156547615750807578),(1091,1783483730447679532),(1094,1842030525603495980),(1098,51180267766099007765533847600513851412),(1099,15089999660526313381934),(1102,136902083084340),(1103,11437445230550093045801),(1108,3547447),(1111,14942340130748496445506),(1119,3547457),(1120,8191322730618124664967),(1127,14610298737421724516418),(1131,3416405),(1136,9076811512390771531929),(1139,1139536614906896436),(1145,3416421),(1150,31133566412661804285370376),(1152,1022420481855488052),(1153,3481959),(1156,9371914347487110922366),(1161,1139534415212568733),(1164,828750302635278469),(1172,38388007003775639375847484),(1174,1135011021691519029),(1176,314473344264642967556124303377),(1180,968361341596360756),(1199,1117020816129425449),(1212,1139534414541717664),(1215,139101979516980),(1218,548888),(1219,93695551328666361425813529),(1225,7708107969703015867665382482886701),(1236,96718788372538105765789725),(1249,1139542110049198132),(1250,140204712845519),(1260,14093884498194371297374),(1271,2596448046424512667958534423838752),(1280,76473708689113982856069240),(1296,314473344264642967556124311583),(1303,1139548159778988084),(1310,1134992872366907445),(1315,968358592548855860),(1318,1032480683002407281767987314748),(1320,8301958157964865118341),(1323,125352446599209),(1334,9076622340864584368191),(1335,419247152002633912475140212974033521770502),(1351,9150409303414520447096),(1356,8523220018653901873302),(1362,8301863581822666064020),(1363,7932955736241568268438),(1369,14905446623357811671084),(1394,8227819882754733834302),(1401,12886147136),(1407,96718788228420168440864797),(1410,7932928701997742448692),(1413,115457138711705834291126303),(1415,85771907293237),(1416,671075930386694168),(1417,3383607),(1419,3416445),(1420,140203706269907),(1421,123709823836367),(1427,3383679),(1428,1031424930250530868),(1430,9408663727593414115380),(1431,4686036011203483729982),(1432,628947897897719350260078379060),(1435,77078356052838589326934068),(1436,136353804714048),(1437,8301863582922177691784),(1440,14093884498192558989367),(1441,4686035980413466705949),(1442,869283249036984350),(1444,1032478867289171909012273487901),(1445,455608181404255965171851526174),(1459,139103590383803),(1462,12544330956260445290516),(1463,2629943),(1471,139103590645948),(1479,9113736533432499208244),(1482,3088693),(1484,2596448046424512667958534558154784),(1485,1121523864993734708),(1493,126459139006569),(1496,14130782456952109006880),(1501,725165861937872960),(1502,725163659088871452),(1505,2596448045819606860647566506450961),(1506,2596448045819606860650316225044509),(1507,10920940888539839766533),(1508,9334881253798960111668),(1509,1013428126947205273),(1510,3383655),(1515,139103322226893),(1517,140204444647608),(1518,1148541613997547673),(1520,631424381885793075820741197876),(1522,9002853371271070253108),(1524,2031641),(1526,549710363109187388973622886534),(1533,16711606324),(1537,824242854582845526),(1538,2576175539735826751410799137669158),(1539,1121498015665127448),(1542,11437553318590417354790),(1547,314473344264642967556124303389),(1548,6789122481387425824901),(1549,2109531549725444853037173026586632),(1550,136903627644980),(1557,316951037953259041289128001574),(1558,83572547723273),(1559,11363487112520941248532),(1561,11363716799950899028004),(1562,940942028977764200924332826669),(1570,5152281742740121736583994464714894),(1571,314474553374930038865783070751),(1579,869299193499615293),(1580,2576175535806817837663254319800352),(1587,7932955736241568268447),(1589,2596457951153752788629761435336736),(1598,68627683121558699099494753616242483238),(1602,7932969247039242313863),(1605,1139538264443338916),(1607,85772108103701),(1609,21270224098195474827458447551657934879),(1612,3265784895412335993024545364082736),(1613,12885893184),(1616,1387144423049437213),(1620,68009604521225754697244822),(1623,93696104915636158239940630),(1628,1878071421746716701),(1633,17046896766),(1635,8191075032088595030158),(1636,93696104744499372399837215),(1638,7674552683927042113669),(1640,113260906021007),(1649,316932297389270077608584019990),(1653,8302025743298712887456),(1654,314473344264642967556929617951),(1658,113260906135695),(1665,3137895),(1666,933445176853336168330711982121),(1667,1144019871287582878),(1671,3121509),(1678,79167588868105),(1687,1035927977974374454),(1691,8302025743298712567953),(1700,2064508),(1701,123709488226464),(1704,1013430327111319709),(1705,2535603289261842402432283144724521),(1715,126451958226985),(1716,139105000005820),(1718,9076843046387410083975),(1722,140204511650014),(1724,11806488233050628382752),(1728,1148541614467629206),(1730,9371810785588952809630),(1734,1135012671898640540),(1747,114852638899398225093468220),(1761,1134992872836702269),(1770,1144014365272825887),(1771,316950433490380760820528521248),(1773,1026907584580100126),(1774,1026920778719633462),(1775,1035913684323213340),(1779,8302003220901925413017),(1781,15033376840),(1799,886400735277397602011667947561),(1816,1013431976647172249),(1818,8523409190181364228249),(1829,1148541614467260561),(1841,1040449725315408017),(1849,9150553435095270621214),(1850,7647018130938571280943393435738153),(1852,93091900341310668878880788),(1853,287233222680611878381157646344),(1862,13245293703768039637030),(1866,14362001433),(1876,96720596288596104649867319),(1877,108202698242201285109932073),(1879,9076811514592210657427),(1888,1148538315932745878),(1891,140204444647656),(1894,11437445232199360462895),(1896,7674638256168252850309),(1899,114852675792889672121196597),(1904,126457864577158),(1914,8301863596116719902856),(1919,9076811512392851906713),(1933,139650191532151),(1935,16711983288),(1936,139104932782264),(1937,828750302635262087),(1959,96718788498638895332106272),(1960,16913186940),(1972,122060220211335),(1974,38388006981236198748717085),(1975,4523294292652238978202860016558118),(1981,16643981337),(1991,66497856775238581711192197),(1997,8117414155483744403489),(1999,11437553318590417379350),(2001,123709823385745),(2002,96718788507646094452449305),(2005,981897982155882520),(2007,314474553190408538990576066592),(2008,1013428127551135879),(2009,981889732597473426),(2015,284377893893036945809181798646465561298794058120052742),(2017,999917328065290393),(2026,1040455223410417811),(2032,96718788228421267818274845),(2033,8301827550826086908040),(2037,1753209),(2040,2031713),(2044,8264848494286016135264),(2047,9076870068535266394247),(2054,1004404982089474194),(2058,11363649248705133297709),(2059,1013398437112283152),(2074,9076843046387410395302),(2075,9150598491985956544632),(2078,1062963875161702575),(2082,16643981399),(2083,2031703),(2088,1013431426018943123),(2097,39553315465867901123831022353452373601292562612230),(2100,309517049787010571166598676524),(2108,9371959419221404950654),(2110,1835095),(2129,316951036920110767672687640608),(2145,8302016732800856014902),(2146,1108005919286091926),(2152,864796144030818462),(2156,96718788507646093580116000),(2168,1035933475532513344),(2169,1144040757646008425),(2170,8302034753246813429905),(2173,96718788507646094452588591),(2174,4990047236500344072464791652958343),(2179,16644243576),(2186,1108009218089869462),(2190,96718788228421267012968465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755182 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22111c4191ae9 0x70452c422b9fd6 0x108c04a841a8383 0x52a04ac29b01fe) (w 0x45c1008fd50882 0x29c4e7422d83e2 0x8b42d4857101b2 0x113425b836d01aa)) (q (w 0x26143b38017080e 0x241a781f1026a 0x2560e18094814f 0x9cc04a80a71935) (w 0x7c400480130f46 0x37540239062814f 0x704053821e8463 0x2400986470c96))) (q (q (w 0x46411581d3021a 0x2409286308233 0x74c08c810d024b 0xd208cc0090052) (w 0x44408d84410862 0xa4c0f841c1805e 0x261438984a683a7 0x240f8807d026a)) (q (w 0x7c403e84a6846b 0x35c30542378012 0x7c409a8985027e 0x1134023834f108e) (w 0x1d9c3d5892f1152 0x3aa206bc009002e 0x8ee06e87f907ee 0x137c88a800f0c62)))) (q (q (q (w 0x8dc7cf81d901f6 0x22fc13c87a3046a 0x1d9c3d5892f1152 0x7c403e8f1b002e) (w 0x12420ecc0090026 0x3754664804705f2 0x1411e822d13be 0x101c33a8c3301aa)) (q (w 0x4d44c28767002e 0x40540098f1b03e2 0x3262002c009069e 0x1fe432183f70632) (w 0x3c1ec855101ba 0x140cd842b00f6 0x7640dd81d702ea 0x24bc45f88a9108e))) (q (q (w 0x4643b380170f56 0x7c403e8f1b04f2 0x106a002c0090026 0xcbc07f8095125a) (w 0x7c403e80090026 0x243ec8c9b012b 0x29a401b8a528377 0x76604a8a8083af)) (q (w 0x75c0ec85a90089 0x6ec0f8800900fa 0x275a002c1d3000a 0x110c22883a511c2) (w 0x11ca0ddc7a7023a 0x6ec17e8191080a 0xb2408e82a512d6 0x1eac0f88135130a))))) (q (q (q (q (w 0x4c42f80170ece 0x35c0c841bb8012 0x211c0dd8a610392 0x1d9c00b87ab125e) (w 0x4c42f817d0232 0x1401441bb8012 0x3062002c10d0012 0xb240178c0300e2)) (q (w 0x70c0e0402f83e2 0x152c30982228383 0x5c11a87aa83b3 0x88e00487830ece) (w 0x191c32580a714a5 0x4943ec8223012a 0x74c0028119003e 0xf9c0ae843e814f))) (q (q (w 0x8540e184ad0836 0x92c19780ff006e 0x140f881bb14f2 0x57600481d30026) (w 0x364116823113bd 0x211c203867501aa 0x2544978a831152 0x4941a787d90f56)) (q (w 0x7c0538f1b02ea 0x5c0e9801302ba 0x4d44c280090ece 0x14325811903e2) (w 0x7e0e081f0800b 0x20a002c0050219 0x164c002408383b2 0x82400f40958012)))) (q (q (q (w 0x19a42d28094803f 0x33c60240958012 0x1efc3b3801704ce 0x29e203834f0012) (w 0x17fc07a89931119 0x1d9c00b845119da 0x1efc0f88135130a 0x24bc45f84070012)) (q (w 0x114427f8927162e 0x1d9c20387e10a1e 0x2400b87bf1dae 0x190a067c927162e) (w 0x3d66a5842b097a 0xc9410586310bd6 0x35c03781f1021a 0x8ac009885f0af2))) (q (q (w 0x430a08cc009012a 0x297421586431636 0x4fc4d285eb0416 0x7c41158a5d0012) (w 0x5762158104824b 0x29a452e8125138e 0x1bc04a81f10232 0x326c00441198456)) (q (w 0x3d208cc119024b 0x8440ddc5eb0416 0x6ac0cd81b51942 0x211c0f8811902ea) (w 0x217c3b387ab125e 0x2400b80950026 0x48a08cc22b00de 0x181408b86110886)))))) (q (q (q (q (q (w 0xdfc2e689c7177a 0x24a408f80cf0a1e 0x101c1b28ed714ba 0x7c409a89850392) (w 0x249c58b892f108e 0x1d9c3d58925164e 0x5c04a801310be 0x8ac2bc80050012)) (q (w 0x2e40378c9b0f7e 0x1eac4938b170232 0x254009885f0ece 0xca205cc009002e) (w 0x3d3c21d8c350112 0x261422580bf071a 0x23cc45f81f1026a 0x3b342038927162e))) (q (q (w 0x39c06c88a9069e 0x1eac49788470cea 0x254009885f0ece 0x24205fc009002e) (w 0x1d2c08b86110886 0x35410580bf034e 0x6d465086750422 0x46405c81750356)) (q (w 0x22a4423806f000a 0x5c0f887ab125e 0x4c42f85790ece 0x24600480950456) (w 0x1a3c55b81fd1555 0x15e403780050d2a 0x2e600480910456 0x10140ed80e5098d)))) (q (q (q (w 0x243b380170172 0x2aac0ae89ce8173 0x1434a80b9156e 0x2540f8800900de) (w 0x34bc048822b0af2 0x43c404880950012 0x2e60488009012a 0x7c409a87670045)) (q (w 0x2e4004822b0af2 0x34dc0c490f48047 0x155c0f780a70b9a 0x6640f0896300e6) (w 0x2aac10581bf0632 0x25409a89851bbe 0x1a5434784070d1a 0x8ac2bc8009000a))) (q (q (w 0x19ac0fb407383e2 0x1cc7f0802b116a 0x254009885f002e 0x1422684070012) (w 0x1812015c22b0af2 0x29c4a585dd0ba2 0x5c0af84410006 0x4c42f8135130a)) (q (w 0x15e4002844d0012 0x2f2c02b81cb1562 0x2aac3088201012a 0x8ac0f889cf022e) (w 0x1ce0b18dde8007 0x184402b81130006 0x273c5e581170402 0x1a54351802b1556))))) (q (q (q (q (w 0x7c401180050d1e 0x4c2bc8095002e 0x24434680090456 0x25469780b90f7e) (w 0x2487880910012 0x2448798091012a 0xe0048013012a 0x7e115801f03e1)) (q (w 0x8e4d880371375 0x2b5410a80ff095d 0x16a40f6402b8386 0x5a41fb802b0123) (w 0x1eac49788470916 0x254009885f0ece 0x7c0118009002e 0xc92015c1f10456))) (q (q (w 0x4047df8413003e 0xe3402386030d82 0x261422e8c47165e 0x2c5c42381f1026a) (w 0x24bc454834f124e 0x1efc00b87670f56 0x2404a801310be 0xb466380f8808f)) (q (w 0x45c3088b3b00ae 0x26744d88bcb0c02 0x2d140e1822b012a 0x54a053c01f03e2) (w 0x240538e7901aa 0x7c45a281c30456 0x24bc423802b008e 0x217c3b380170f56)))) (q (q (q (w 0xae00480950026 0x25400480450f25 0x1401586950916 0x11611585790012) (w 0x7c04a801700e5 0x1143df80090056 0x24009806f043e 0xe00484a70006)) (q (w 0x96a00fc13f0011 0xc4415682b51a0e 0x3bc7fc831904ea 0x2eec105814f1442) (w 0x1d9c01781d5068e 0x2404a80130af2 0xc08e87a70592 0x694037822b03e2))) (q (q (w 0x2400f83248057 0x1bc2d48216803f 0x1160048003070e 0x1e9c04a867d0881) (w 0x8ac0f88003023a 0xac00f8044808f 0x35444a8b988057 0x5c17a814f03aa)) (q (w 0x254009885f0ece 0xc08e87a70592 0x116004822b03e2 0x112039c06f0219) (w 0x2ef420287ab172a 0x1cc02382f51696 0x4c42f8767002e 0x4741648009012a))))))) (q (q (q (q (q (q (w 0x1bc11581f10006 0x82c017402b8056 0x2403781b5005f 0xc115857903e2) (w 0xd842208044814f 0x24bc423800303e2 0x4c42f87670f56 0x10140048017012a)) (q (w 0x6d41528972808b 0x110c5cc89a903d6 0x8442028045074a 0x1eac49788bf014e) (w 0x1d9c00b802b0356 0x2404a801310be 0xc08e87a70592 0x2aaa015c22b03e2))) (q (q (w 0x1bc0028695005e 0x8ac2bc81f10012 0x2ada017c02b0006 0x11440ed82290332) (w 0x10140f88135130a 0x11477a83d6808b 0x2eac6ef804701c6 0x14347869521e2)) (q (w 0x25400480730c56 0xc16483870af2 0xac346822b03e2 0x4d401583f3005e) (w 0x7c400183870012 0x11c17a40058456 0xc11581f1042a 0x26d2001c073000a)))) (q (q (q (w 0xc4d289a708b6 0xae06281a6800b 0xc00b831b21f5 0x1d9c537802f8012) (w 0x240f88135130a 0x24c2023c003185e 0x3e7c1d789c7064e 0xc3b387a903e2)) (q (w 0xac0ba40958012 0xd400e809515ea 0x3ec08881171152 0x1eac0a68f23125e) (w 0x5c3d48f1b0512 0xc09a89850ece 0x82c0bc80090026 0x3a015c1f100e6))) (q (q (w 0x7c41058d37040e 0x14943a283a0812b 0x542c482c1058e 0x3ec44608051201a) (w 0x67404a80750022 0x18c42f58f8f0346 0xc00483f7080e 0x7c4105814b222a)) (q (w 0x29e2d489ce812b 0x17ac2d48fa312c5 0xbc24b80cf0c62 0x4dc1058095014e) (w 0x24bc45f8579070e 0xc3b387830f56 0x7c408e8009002e 0xbe039802b0f4e))))) (q (q (q (q (w 0x101c7c785eb0c61 0x7c4105800907ee 0x2e625e863a812b 0x18440f88bcb19d6) (w 0x25c42218486817f 0x17342f48da71952 0xc3b38017017e 0x1e9c88a820b0012)) (q (w 0x244c0f88bcb023a 0x1a9401a81e5012a 0x2f2c3088eff00a2 0x249c45f8b17005e) (w 0x5c3c187ab125e 0x52c3d380090ece 0x1cc105802b023a 0x16a4106402b83e2))) (q (q (w 0xae0158009005f 0x29a44ee8bc312e1 0xc0048767002e 0x3da4303801512f2) (w 0x1ea4144815100d2 0xfdc08d8fb10416 0x15e41d48181008e 0xd401f8135130a)) (q (w 0x249459388bf185e 0x1e0c3d5892f108e 0x2400b80030ece 0x3540f880e901de) (w 0x2a9a04ac0730056 0xd0c237817706be 0x2cc025819f19ea 0x44744b88469010e)))) (q (q (q (w 0xc00b89dd08a2 0x542f4820b0012 0x3ec408d87a7222a 0x51400a897903e2) (w 0x2543d3830f222a 0xea40c0804707ee 0x22fc4238b27185e 0x1e0c3d5892f124a)) (q (w 0x4d44c28767002e 0x82c2bc80090006 0x1cc7d8803f01aa 0x3a407780350236) (w 0x25ca04ac1f10056 0x5d40a88bc300d2 0x1d9c00b87a90512 0x1cc10580130006))) (q (q (w 0x3a407780350236 0x2540d381f10056 0x1f044f740c58012 0x5c19381e1092e) (w 0x33e00480030ece 0x11e421d835f14d9 0x2cc0258cf50632 0x33c4b99079010e)) (q (w 0x4c06a819b080e 0x5140048095034e 0x445400a820b061e 0x3ec408d80c50f4e) (w 0x3a4077803500e6 0x17a407a81f10056 0x3143d39115002a 0x46c0398fb10416)))))) (q (q (q (q (q (w 0xac07480ef006a 0x17a405f404b83e2 0x46c02580db002a 0x3a407780351f62) (w 0x7c4039820b0056 0x24053801f002b 0x29a200fc009005e 0xa6c00280d706fe)) (q (w 0x542bc87a90512 0x22a40f88073003e 0x1d9c3c187ab125e 0xae00480170006) (w 0x2fc2e68da70c61 0x28f401587a7222a 0x7c1008117002a 0x249c58b81f100e6))) (q (q (w 0x5c3b387830f56 0x1ce4166402b8012 0x182c53080bd0002 0xd402381c7185e) (w 0x14406a840501ae 0x2cec0a68919000a 0x26143d482890536 0x80408b8015026a)) (q (w 0x7c400f8bcb09aa 0x211c45488bf00e6 0x2c9c1d48bcd125e 0x1d9c3c187ab124a) (w 0x2400b85790006 0x38d454c80a88003 0x9c5f681f91f66 0x804001814b1182)))) (q (q (q (w 0x45c3d391150d4a 0x7c430885430eb6 0x319c29e8cd0800b 0x1a945f68fb303a2) (w 0x65c05083d8804f 0xb401381cf08d2 0x1d6c0028b0f01f2 0x1e9c3528543222a)) (q (w 0x2f2c00a802b0002 0x18440f88201022e 0x4c10f8073003e 0xa000c1250012) (w 0x7c408e814b00ea 0x1f1c1ff8b48800b 0xe3420781010cce 0x26141a7845d04c6))) (q (q (w 0x22a449381f1026a 0x1d9c3c187ab125e 0x5600480170006 0xc00486a11bd5) (w 0xec1368ab6803f 0x359c52b820d14b2 0x2434b86a1003e 0x1200fc0010006)) (q (w 0x29442f4847f010a 0x154402289ad0416 0x2aac88a803b001e 0x1e9c34e89cf00de) (w 0x1a8410681f1023a 0x295c323837706c6 0xc0048d670d1a 0x1eda002c01f0002))))) (q (q (q (q (w 0x3bfc1ca87450c66 0x3c0378aab0c22 0x295c1b18005218a 0xc00086a11ace) (w 0x7c08e87a70012 0x43508a7103e2 0x274a000c0030012 0x6d45668a5d025a)) (q (w 0x1bc002c0030012 0x2ba465c89b4803f 0x7a013c009002e 0x40f881b3006e) (w 0x3c6c3d5892f1152 0x5c00187670026 0x1fc44f401f8012 0xc0378ae915aa))) (q (q (w 0x40f881ff022e 0x118462b81688057 0x5840378acb0046 0x211c44f81bd0886) (w 0x24945e6892711e6 0x7c401b81ff022e 0x1eac49788a90056 0x2400b80030ece)) (q (w 0xac01b81570002 0x24bc454800103e2 0x2400b87670f56 0x240098f1b003e) (w 0x227c22e80a6803f 0x1bc002832f004e 0x22a4493800103e2 0x4c78d87ab125e)))) (q (q (q (w 0x2400b80030ece 0x732002c01f0fb2 0x17d404f89d90a0e 0x110c22a839d111a) (w 0x99444f81bd0736 0x4d44c28767002e 0x2f344938b1711e6 0x242898925164e)) (q (w 0x22a400180a5108e 0x7c40ff8117125e 0xcbc01340238002 0x7c40378023159a) (w 0x143ec89270002 0x4c78d87ab003e 0x1600480170ece 0x7fc1ce861102b5))) (q (q (w 0x3ec221800103e2 0x1c657889f034e 0x144c0028af515d6 0x15e40f88135003e) (w 0x1eac49788471152 0xc3b380131e36 0x182002c009002e 0x424581f103ae)) (q (w 0x14003ca590012 0x297419789a4803f 0x40f8806f1972 0x4c78d87ab124e) (w 0x8e00480170ece 0x26ea002c005003e 0x137c2584015802a 0x9e1978ad4803f)))))))) (q (q (q (q (q (q (q (w 0x3dc0f889dd002a 0x56000848b0012 0x24000848b0121 0x2bc400a402b80de) (w 0x81200ac06f0056 0x7c40158ad5004e 0x403780050f46 0xcbc1924005802a)) (q (w 0x2400b81f11972 0x1d9c3d589270002 0x1bc002810d002e 0x1600480131e36) (w 0x140114007800e 0x26c03a4005800e 0x85448c8151190a 0x41db800300e6))) (q (q (w 0x160f88005023a 0x58c4d6832f1bd5 0xf5455b87bf002e 0x7c40008d6714ae) (w 0xc00286a1041a 0x169410b40078012 0x122c00286a1000e 0x74c00480030002)) (q (w 0xd2000c0090b26 0x17d473a400380d2 0x1e000847c800b 0x1092004c00109d5) (w 0x1c7200ac00105c2 0x92c09e402388f2 0x2d9a013c00102e6 0x262a015c001083e)))) (q (q (q (w 0x2c4c63e402d8526 0xe3412f8ab2806f 0x12245a0403b8712 0x1163df90d91af2) (w 0xabc15984650a21 0x92c000827505a6 0x12e26a8eaa808f 0x9ea028cb130c5d)) (q (w 0x13fa030c03500e2 0x113434b87ab000a 0x9947b78e74800b 0x29ca034c44d0d2e) (w 0x1be000898b0062 0x240403684a1057d 0x92c2428c8b00c2 0x40b9877f048e))) (q (q (w 0x2e6c2c7829280e3 0x24c0008ff10d66 0x1dfc271837a80e7 0x145c070407f8002) (w 0xa4c2ce81e8810b 0xac14586f904a6 0x246000827d1a92 0x1c600082d900e1)) (q (w 0x9c1ec854b0099 0x40398071131a 0x136000837c804f 0xe0a038c0010701) (w 0x41bd40938002 0x26e00080ea812b 0xd7204fc00101e5 0x43bc40a18002))))) (q (q (q (q (w 0x2a6000877c814b 0xd62059c0010efd 0x41ad40bd8002 0x316000841c817f) (w 0x942067c0010499 0x41bc40d78002 0x386000843281b3 0x1faa071c0010fad)) (q (w 0x460340e58002 0x3a6000882a81cf 0xafa075c0011081 0x449c40ef8002) (w 0x3d6000832a81e7 0x25fa07bc0010675 0x44e140f98002 0x406000865481ff))) (q (q (w 0x291a089c001145d 0x447341198002 0x47e0008b048237 0x2ca2091c0011139) (w 0x459641258002 0x4de0008b30825b 0x2e3a09ec001166d 0x45e4413f8002)) (q (w 0x54e0008be0828b 0x2fea0abc0010859 0x460e415b8002 0x57e0008b1082bb) (w 0x3220b0c0010b85 0x404740c98002 0x58e0008374811f 0x1962097c001025d)))) (q (q (q (w 0x413e41698002 0x5e600083b082ef 0xf2a0c0c0010765 0x407841898002) (w 0x65e0008be481e3 0x4220a0c0010281 0x40c641098002 0x66600082e0831b)) (q (w 0xc20b9c00102e5 0x416c40318002 0x67e000821c8337 0x14a035c00100d5) (w 0x412240538002 0x6e000801a8367 0xb4a0dec00107a1 0x412041bf8002))) (q (q (w 0x70e00083988383 0xcd2019c0010065 0x412341c78002 0x73600082268393) (w 0xf1a0e7c001054d 0x42bd41d18002 0x75e00082dc83a7 0x43a0ecc00105cd)) (q (w 0x4095410f8002 0x79600084948257 0x1202006c0010019 0x426641e98002) (w 0x7be000842e83db 0x13d20f8c00107b9 0x426d41f78002 0x7e60138d488003)))))) (q (q (q (q (q (w 0x3524039811b0219 0x1a5c03487aa8237 0x7f63c880170eca 0x1c10985571401) (w 0x35a426a832c83ff 0x3ec39c83f71d56 0x22ec1c4838b091e 0x21e443f8b13179a)) (q (w 0x25bc1938063052a 0x276c34c81db03fe 0x4140fe89b9156a 0x19a4226810d0856) (w 0x1c08d82650f22 0x352403985170526 0x3dbc1f5411b83f2 0x1eac08289c908ba))) (q (q (w 0x5c3b286970856 0x1c08d8a7f14ea 0x19a403980310526 0x99428b8d490f22) (w 0x7f44cb411b83f2 0x17ec08a85f71306 0x3524039811b131a 0x624790411583f2)) (q (w 0x7e60178afa8237 0x145c1498007001a 0x17ec0f9899a801b 0x1cc059800d131a) (w 0x1622006c1151a92 0x17409f80390eae 0x18403682b300b2 0x5cc0cd80b30392)))) (q (q (q (w 0x166823802c8073 0x2fc03884590072 0x18403682b70602 0x19a4059819b0392) (w 0x2c201cc24b02e6 0xe412580b302d6 0x66409f801480bb 0x1744c58593132e)) (q (w 0x560b9824b0072 0xa01cc0730219 0xe078814b01da 0xba025c04b1795) (w 0x1760188c9b03fa 0x2ea030c1e10ced 0x35c040819708f2 0x2cc0328003068a))) (q (q (w 0x264c0b6406581e2 0x25141aa88bf162e 0x2c2c61583f71296 0x161482885f50346) (w 0xc5c02b80af0146 0x5940a5828b08f2 0x464088828503de 0x155c03280110142)) (q (w 0x694241806112de 0x1fcc55a876b0c96 0x29fc40e844d0f7e 0x3c41058031000e) (w 0x2c4c1a68c0c8023 0xa540c788790126 0xaf406b83270c76 0x17c03a896f1dc2))))) (q (q (q (q (w 0xc4608c450396 0x184407980570296 0x444ed8bcb022e 0x1f64059820b01e2) (w 0x1fcc018800714fe 0x276c5e6804a8023 0x369c0ed8739126a 0x177c2068faf180a)) (q (w 0x1bb437880111372 0x19a43df881d035e 0xc453f82650ed6 0x1c02e8ab50d32) (w 0x18c2068c1a8023 0x26e4221832703d6 0x183c23d847112de 0x1a640088afb1c96))) (q (q (w 0x1c02e8a7f156a 0xc413287d90cd2 0x142c5e38b6c8023 0x41a444383071066) (w 0x1cec1aa804905d2 0x30341c4899309de 0x235c58b8b270cda 0x1bbc45f88a91102)) (q (w 0x249c4928d050de2 0x1efc22681c5125e 0x164c2238b390f56 0x5c00986970736) (w 0x9943b587910f52 0x12e0c48f1e8093 0xda02ec0ad208a 0x17201bc2650f22)))) (q (q (q (w 0x4406380310092 0x3600680150072 0x32c00685f70161 0x64c5bf400d801a) (w 0x2f145e183f712d6 0x6446b3810513ae 0x5c6a4842b0122 0x58c37c828a8023)) (q (w 0x444c8401582ee 0x545738a790eca 0x4c40d6802b0bee 0x352428b86d9004e) (w 0xc645a1401180e6 0x36344da8aeb0316 0x73409f807f03da 0x1f640b9824b0336))) (q (q (w 0x102c21a40158062 0x213c27f8b2f07fa 0x57c1fb8f9a804f 0x1edc28d851f064a) (w 0x3c5a180ab0776 0x2cbc00486a1051e 0x1a0c81a86ed0516 0x1efc00b80b304ba)) (q (w 0x1a9c0bb8647089a 0x9fa024c7a306c6 0x1a0c7ff802705ee 0x31c59786ed0d82) (w 0xd4757800e80cb 0x2dc7688d6d010e 0x155c10587a31fc6 0x1844276812080db))))))) (q (q (q (q (q (q (w 0xc9c4b1806d0972 0x1c607887a30632 0x44540b186db001d 0x338c1dd80fb0dda) (w 0x11340098f1b002e 0x81a039c7a306c6 0x31400787b70a36 0x258c03684790012)) (q (w 0x2cc25c89cf03c2 0x1e8c1b186a70c8e 0x35c3b0400981e2 0x45c30890c50242) (w 0x1d63d183630d4e 0x191c038800900e5 0x2603a83630d4e 0x177c038c1db1f5d))) (q (q (w 0x273c0048dc3135a 0x12403286a100ea 0xa432386a70f46 0x1dac3ec87bf089a) (w 0x4400980151e36 0xa004c00d0072 0x333423c890901a6 0x25cc80b855700da)) (q (w 0x112c32f8bc30422 0x8340d384b90d42 0x1a9c1b187a300ea 0x54004817d0c8e) (w 0x5c00680110ed6 0x326c01c80131e36 0x262c9802d0062 0x1dac2ef840d00e1)))) (q (q (q (w 0xd41a290fc802b 0x35443b040298f46 0xd8c10586a701ae 0x4642b285c88093) (w 0x3c402480290142 0x2bec00a89b90416 0x1e8c03a808313b6 0x2b9c53f86470d4e)) (q (w 0xc43ec80b30bee 0xe4006801100ba 0xf405840098012 0x2600680091322) (w 0x261a006c0890ff9 0x462268fa516de 0x22fc45482a90921 0x225c00886051296))) (q (q (w 0x1bc437788af09e2 0x174422682650f22 0x2fa400440298bba 0x3a5400440398bee) (w 0x2601c80090b2a 0x299a01cc4d5006d 0x12600485f7094e 0x299c02585951301)) (q (w 0x240248a5b0e9e 0x26240478ab48013 0x12e33d8af88093 0x49c39a8e8d0d8d) (w 0x564442405d8f1a 0x1461e6805080cb 0x1b64cb815d1305 0x19a028cbcd00a1))))) (q (q (q (q (w 0x2b4a033cf51010a 0x79c5624071836a 0x1d61fb8bc480e7 0x82c0ec820f0299) (w 0x13b203fc19b01e2 0x265a040c121013e 0x6ac53f40838442 0x4940e48034810b)) (q (w 0x240df81730166 0x2409580b10113 0x23e004824b02d2 0x222048c5930059) (w 0x74c0b98997008e 0x23c04880790012 0x2262d680478012 0x242d580791569))) (q (q (w 0xe92023c089008e 0x1e622184511ce6 0x71c23a832d01ed 0x4940bc8c03021e) (w 0x1e9c2bc80bd0166 0x772015c02b0012 0xac252408987a6 0x3f0a047c48b1a92)) (q (w 0x2f4092817908ea 0x359a048c0090f4e 0x28600480470192 0x43c2218ae50121) (w 0x1e9c059817903ee 0x2840c380918012 0x103410840a18916 0x58422180f11732)))) (q (q (q (w 0x4940bc8c0303ee 0x1e9c00d848b0166 0x4c42f80170ed6 0x15e4050817d0d2e) (w 0x68402380090192 0x28604780a10026 0x3c4055cf6d1371 0x2a3c0fb81610886)) (q (w 0x122c059812502f2 0x23c3b587a70036 0x28488380090142 0x2d42a7817a811f) (w 0x2bc10d823e815f 0x13c072846505de 0x3c40678ec100aa 0x3a423a812d006a))) (q (q (w 0x7dc0878153037a 0x2cc0928179151e 0x243d3848b017a 0x304050808f15f6) (w 0x7c4883404f8142 0x23c57d8009009e 0x1acc0b4404f8142 0x13c047c00900ab)) (q (w 0x4342c7802c809f 0x13c02c40a1809e 0x2842c8804880b3 0x164027802d0f52) (w 0x16402786bc80b3 0x19a027c0590b2a 0x13a02ccf510206 0x29d2027c00900aa)))))) (q (q (q (q (q (w 0x13c0188a7f0b4a 0x244540405580b6 0x29e453f802b0d2e 0x13c00480c90062) (w 0xbfc4c1402b808e 0x2402780550056 0xc459c4009805a 0xae02785790aba)) (q (w 0x13c04280310105 0x23c5f4802b0012 0x6cc18581488013 0x51407980f103ea) (w 0x195a015c19b022e 0x70414540478ca6 0x26c08c809507da 0x1e2027c1d7006a))) (q (q (w 0xe2202ac7a7017a 0x160c07d84d5063e 0x4da02dc2650b0e 0x1c4c44067823a) (w 0x22203cc0890b4e 0x1e603c85db000e 0x17485186d10ba5 0x10346358c590022)) (q (w 0x1a4c40e87bf0ed2 0x432008c265089a 0x163c04487c500f2 0x1e60cc83b880bb) (w 0x2ab202ec05d0219 0x23e00480858b52 0x1c048c16f1559 0x2455e808f15be)))) (q (q (q (w 0x2160428ade811f 0x55c0978de707b1 0x1fcc0bc81c700ce 0x19e3d3805d0152) (w 0x187204ac1e303b1 0x672047c08f0012 0x3c4105846d0002 0x17ac01580e10212)) (q (w 0x3ec401a40018336 0x3740eb819f001e 0xae215819b0152 0x352c4a883d91f45) (w 0x2bfc5cc81d503c2 0x24bc45f802b07ee 0xd600080170f56 0x1742158105014d))) (q (q (w 0x54448c830a8137 0x80408b811f0143 0x113401a40b18336 0x1743c1808f0ec6) (w 0x9e411d800e8167 0x2cc04d842b00f6 0x1eac49788bf00ba 0x5c3c1808f0ec6)) (q (w 0x2ce215824e8137 0x26e6a4809b030d 0x1fe45d5807b001d 0xac21580ef0546) (w 0x112405ac0090d1a 0x246a4805d0136 0xfdc4bc80b28137 0x25ac5e280b78426))))) (q (q (q (q (w 0x254205dc0170792 0x3c2c080dd00ea 0x447405d807b07b2 0x1d60dd842b002e) (w 0x190a05dc10513ad 0x3c2a880dd075a 0x1d405d807b07b2 0x1eac49788bf0856)) (q (w 0x344434075802e 0x10241fd831b0177 0x22a42268bc5182e 0x5c3c187ab125e) (w 0x1740348074817f 0x1d8c34e87ab089a 0x1d600b8783011e 0x11c39886cf0611))) (q (q (w 0xc6426583050472 0x155c4ba8c17017e 0x261488e894f00a6 0x23cc49788bf089a) (w 0x1d8c34e87ab124e 0x11e02e80170f06 0x25d47318393129d 0x244c5eb8991001e)) (q (w 0x1e0c00b80690856 0x184449788bf089a 0x1d4023897700ba 0x1eac4928b27012e) (w 0x5c3f9809b0d3a 0x352404787630f06 0x11e02e862b005a 0x271c1fb81db1925)))) (q (q (q (w 0x19c01580b5134a 0x2c40008783002e 0x61c047876300ba 0x2e6405b895a8003) (w 0x22fc228911d03b6 0x5c3c187ab125e 0x1740dd8067134a 0x8045eb80b280a7)) (q (w 0x14c4e380698c22 0x1a743b1805d00ce 0x11c0008187011e 0xfc2000cd49005a) (w 0x82c0ec88c1023e 0xc92016c19b01e2 0x17d401687830cbe 0x29c02e844d09fe))) (q (q (w 0x252023c05d0162 0x540af83130416 0x23c023869b1bb6 0x2402e80b10336) (w 0x3f0c097818c808f 0x17d401689a50f4e 0x1e0c228865f09fe 0x17405880a700ba)) (q (w 0x14e0048ddc805b 0x24029807d1755 0x3fac0008047005a 0x840208850805b) (w 0x6a414a8291181a 0x1140bf831b04be 0x11340028b41004e 0x220445488bf130a))))))))) (q (q (q (q (q (q (q (w 0x249c58b8129125e 0x2c9c1d480010f7e 0x1d8c34e87ab124a 0x1600b8783011e) (w 0x9c2fa86690695 0x71c1d3844309fe 0x4740bc90d903ee 0x22fc05e801b0f4e)) (q (w 0x1d8c34e87ab125e 0x129c00b8783011e 0xea40008985000a 0x1a743d58925164e) (w 0x1e0c0478763005a 0x60c38feb002e 0xf643f2854b2079 0xd140a7400581de))) (q (q (w 0x3fc15681b301b2 0x1b7c3fc871f039e 0xe7c236810b0c6a 0xac07782a3000a) (w 0x161200bc3f90336 0x8bc26a81410276 0x1ec5738e7b11fa 0x11b45eb83d90166)) (q (w 0x2ea010c0070ede 0x22d445b8b1300ca 0x20d424782330472 0x3740ab83f705ee) (w 0x84306810b07b2 0xc9c55a84c500c6 0x2bb44b789b903c2 0x17400381ff0376)))) (q (q (q (w 0x122010c44d0f1a 0x299c01080278d3e 0x46c034806713b6 0x1746a480e3002e) (w 0x26e200bc985011e 0x2c403f89db002a 0x294431402180ba 0x860cd80210057)) (q (w 0x299c4dc801b028d 0x174058807f13b6 0x1da40cd80210056 0x43d2010c08f002e) (w 0x1c2ab82070216 0x219c04c402b81e2 0x22d4161825f0946 0x447403180610776))) (q (q (w 0x554015896f064e 0x1c226878d033a 0xb602e820b01e2 0x1da43ee8d0f0de5) (w 0xc1c18c8bb08083 0x10436786d10e3a 0x19a4099895f0dda 0x20743df8dd7089a)) (q (w 0x137c04e40458012 0x11457380478dee 0x40dc085854b1f62 0xff401685cd0bd2) (w 0x1efc6eb838707ee 0x26e455a808f103a 0xb602e8007002a 0x152c07d801d07c1))))) (q (q (q (q (w 0x230431d803b001a 0x180c45788cf1626 0x17442ee88b50bea 0x3ebc24984630b9a) (w 0x1da43df8dd7005a 0x11343c6881d011e 0x26e410580f115da 0x7602e8007002a)) (q (w 0x251426983c31499 0x42c5858a51010e 0xac87a83f70bea 0x69455a84c50aae) (w 0xae004805d000e 0x22a447983050019 0x1b44183894b128a 0x19140ca8041110e))) (q (q (w 0x8a006c78d0f7e 0x3437686cf07be 0x2b9c4af81330082 0x354c0858fb1008e) (w 0xac2e685e9206e 0x25bc2ab8ab5098a 0x1efc047801d03c2 0x2bb42268387103a)) (q (w 0x17400380151372 0x40dc05c400d8012 0xc9c47e8ae7003e 0x52c001805f12de) (w 0x1c07880db01e6 0x135408b82010c22 0x20457340039796 0x369c4b78935006e)))) (q (q (q (w 0x10345a185df064e 0x2f2c26a80031372 0x9c00689db0c22 0x1da402e8985000e) (w 0x1134010808f002e 0x2ac0788aa48007 0x6c08e817900aa 0xc003805d14ce)) (q (w 0xe04780170ed2 0x13f42f580f9086d 0x200c6818684801b 0x1ef419b871f0dda) (w 0x1b7c32187e70432 0x55c2fa8fab0aa2 0x13f4052846d1636 0x1e240ad898100f2))) (q (q (w 0x174006803d1322 0x23c401c8544802f 0x1b3c07b86f30146 0x1200dc7e907ea) (w 0x6a002c0ef066e 0x5c400287e90e12 0x8643a9875b0aca 0x152c3068d4b00b6)) (q (w 0x1fcc241801707b2 0x1a3403c84fd0f32 0x19140ad898102d6 0x34052803d1322) (w 0xc9c0a1400580ba 0x80c4a78c2d002f 0x5ac34686110032 0xf44c88265014a)))))) (q (q (q (q (q (w 0x6e03c815b1302 0x253c1da801512e9 0x1416b881d00c2 0x994226801b12ee) (w 0x1e44c8868d1302 0x2940b5815b0092 0x2b40018997007a 0x23c02e848b0002)) (q (w 0x40188c9a8003 0x1c53f400382ce 0x1bc001806d0062 0xe2d680018002) (w 0x18ac02583f91ef5 0x40412b804c800b 0x44c006875505d6 0x4c41c380e100d6))) (q (q (w 0x157c061400d8012 0x1374461883106ae 0x14b470781390086 0x23cc4818859060a) (w 0x261c45088a5114e 0x26b46478aaf0c8a 0x4d45f485ab007a 0x77c07e8387018e)) (q (w 0x1e342268005001a 0x4d4071862b0096 0x5c4b1400d80ba 0x2abc10182651a3a) (w 0x2fa42d5803d0032 0x1400680d10c22 0xc000808f089a 0x48c53f400580ba)))) (q (q (q (w 0xc0258131000a 0x1c32002c05d0c56 0x147bd800d82b6 0x2b12002c0030002) (w 0x5ac7bd400b8016 0x2c00280e30d1a 0x402e862b0096 0x1b4418340058006)) (q (w 0xa458b894b0fba 0x261c0d788a11152 0x1da43df805d0c56 0x113440e8387018e) (w 0x40018f7a8017 0x3f4375800a8007 0x2ac4557881d1bae 0x40478421139e))) (q (q (w 0x16ac01e878d0f7e 0xa04007400b8002 0x2c0ea81b11a96 0x1e40ae80050002) (w 0x5602e800309fa 0xc03c800b0009 0x2340c189c88017 0x409a80150016)) (q (w 0x2aba005c00302ba 0x108455889ad0022 0x31c047805d0c56 0x7ec2d5803d070e) (w 0x2c308801903aa 0x402e800300f2 0xc000800d000a 0xc052816a800b))))) (q (q (q (q (w 0x474a80050d1a 0x71c6c2804e8003 0xc409587a703ee 0x161a283948007) (w 0x2005d0470001 0x1644000400d8b2a 0x2c3d4805d0092 0xc44cb4001801a)) (q (w 0x27c112400b94fe 0x3608f80a1068a 0x460cc819b132d 0x4200ac0090109) (w 0x46000819b0442 0x20c6a4803507a5 0x54347876f00b2 0x5d422586690966))) (q (q (w 0x2c41e940178002 0x4c00b89df0033 0x5e000808300b2 0x202c007813d0199) (w 0x7a40f289c503a2 0x1924245879f0152 0x24007cafb0cd2 0x5c57d80f50002)) (q (w 0x16b40008d4900b2 0x2b140078af8802f 0x2bec07a80090002 0x400b8ac515f2) (w 0x3e00b8af909b2 0x11aa00bc001005d 0x15dc6c088d509aa 0x3ac37680d50276)))) (q (q (q (w 0x41c3ad85591632 0x177c0db80df08e2 0x3455a8691098a 0x1c403f860f1372) (w 0x265c56287911fe2 0x4400b8afb14ce 0x1da43ec86690916 0x360008015001e)) (q (w 0x360068f7b0b5a 0x4114006400f8b26 0x64001400d801e 0x6fc0b3801300e6) (w 0x16b400685930002 0x265c0f881dc8007 0x4001800d15f6 0x4114000807317d2))) (q (q (w 0xa340ee40038006 0xc5738afb158a 0x5c82280170002 0x29403b8ab88007) (w 0x3600180010332 0x29443185911591 0x66405280770002 0x682001c003001a)) (q (w 0x40018a830062 0x2a006c00115f6 0x3400980031ef6 0x66403b8a828017) (w 0x4001800b014a 0xc19c800a8007 0x29c401889888007 0x3600081f88017))))))) (q (q (q (q (w 0x1902007c0131569 0x461058e310372 0x4c57c80e303e5 0x5e0f884a4802b) (w 0x27c868843d0125 0x204c20a87550fa6 0x2b9c37a8d75000a 0x8bc43e829504ca)) (q (w 0x112c24788351172 0x1f6456f869f034a 0xc9c55a806314ce 0x1034725896f03d6) (w 0x29fc30780111372 0x3404480150026 0x22a002c0090006 0x3bfc5ee91150aa2))) (q (q (w 0x37c00289db022e 0x1f64307879f0026 0x12940068089002a 0x160068089002e) (w 0x140398591001d 0x330a002c001001a 0x360028001000e 0x1400380250309)) (q (w 0x2c64221805a800f 0x242007c0031026 0x2642008c0090066 0x1c3407340138a92) (w 0xaa46168294802b 0xfc7b48839015e 0x3ec2c280570cf2 0x22a41b983050712)))) (q (q (q (w 0x21e447883570a46 0x144402808b120e 0x1bb437d87110d0a 0x1e44132800f00b6) (w 0x11c4221868d0c8a 0xf400980090006 0x13f406380330f32 0x60430782990022)) (q (w 0x540528ec717b6 0x340038bdb0302 0x2bca001c005014a 0x14001800d0066) (w 0x1ea483e80ac8007 0x3a52003c0050006 0x1e00180070572 0xc3d48e950159))) (q (q (w 0x16540244003800a 0xc2c880070f52 0x162458003800a 0x2b22003c0310005) (w 0x26001800102ba 0x2c0ae859100dd 0x1c00180050106 0x1c25240058002)) (q (w 0x142cf8008800f 0x2940e18001000e 0x3000e 0x0) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h42 h44 h100 h106 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755182 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3236,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z810,Z4001,Z810,Z810⟩,Z1507,Z2401⟩,⟨⟨Z284,Z3515,Z284,Z284⟩,⟨Z984,Z4077,Z984,Z984⟩,Z1601,Z2641⟩,⟨⟨Z524,Z3787,Z524,Z524⟩,(R u21 Z1142 21),(R u101 Z1898 101),Z2849⟩,⟨⟨Z697,Z3924,Z697,Z697⟩,Z1338,Z2214,Z2999⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3271,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4021,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1536,Z2426⟩,⟨⟨Z335,Z3574,Z335,Z335⟩,⟨Z1025,Z4099,Z1025,Z1025⟩,Z1640,Z2667⟩,⟨⟨Z551,Z3841,Z551,Z551⟩,Z1193,(R u101 Z1939 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z722,Z3943,Z722,Z722⟩,Z1388,(R u44 Z2233 44),(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3331,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z920,Z4040,Z920,Z920⟩,Z1552,(R (R Z2486 u108 108) u128 128)⟩,⟨⟨(R u1 Z411 1),Z3620,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u85 Z1062 85),Z4127,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z597,Z3880,Z597,Z597⟩,(R u120 Z1223 120),(R u101 Z1999 101),(R u121 Z2931 121)⟩,⟨⟨Z764,Z3962,Z764,Z764⟩,Z1431,(R u101 Z2311 101),(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z158,Z3454,Z158,Z158⟩,⟨Z943,Z4058,Z943,Z943⟩,Z1582,Z2590⟩,⟨⟨(R u42 Z475 42),Z3719,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R u85 Z1103 85),Z4146,(R u85 Z1103 85),(R u85 Z1103 85)⟩,Z1809,(R u120 Z2794 120)⟩,⟨⟨Z647,Z3905,Z647,Z647⟩,(R u121 Z1277 121),(R u57 Z2080 57),(R u57 Z2947 57)⟩,⟨⟨Z785,Z3981,Z785,Z785⟩,(R u21 Z1449 21),Z2358,Z3181⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3253,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z815,Z4006,Z815,Z815⟩,Z1514,Z2411⟩,⟨⟨Z289,Z3522,Z289,Z289⟩,⟨Z989,Z4083,Z989,Z989⟩,Z1605,Z2645⟩,⟨⟨Z532,Z3797,Z532,Z532⟩,(R u85 Z1157 85),(R u37 Z1908 37),(R u120 Z2886 120)⟩,⟨⟨Z701,(R Z3928 u100 100),Z701,Z701⟩,(R Z1362 u28 28),(R Z2220 u108 108),(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3280,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4026,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1540,Z2434⟩,⟨⟨(R Z349 u69 69),Z3579,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1033,(R Z4104 u100 100),Z1033,Z1033⟩,(R Z1655 u128 128),Z2675⟩,⟨⟨Z557,Z3860,Z557,Z557⟩,(R Z1205 u56 56),Z1958,(R u57 Z2916 57)⟩,⟨⟨Z731,Z3947,Z731,Z731⟩,Z1392,(R u44 (R u42 Z2237 42) 44),Z3052⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3341,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z925,Z4044,Z925,Z925⟩,Z1558,Z2537⟩,⟨⟨(R u65 Z441 65),Z3658,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u85 Z1068 85),Z4132,(R u85 Z1068 85),(R u85 Z1068 85)⟩,(R u42 Z1729 42),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z612,Z3884,Z612,Z612⟩,(R u120 Z1228 120),Z2026,(R u121 Z2935 121)⟩,⟨⟨Z771,Z3966,Z771,Z771⟩,Z1435,(R u101 Z2322 101),(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z172,Z3463,Z172,Z172⟩,⟨Z954,Z4063,Z954,Z954⟩,Z1586,Z2594⟩,⟨⟨Z486,Z3752,Z486,Z486⟩,⟨(R u85 Z1107 85),Z4152,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u44 Z1820 44),Z2798⟩,⟨⟨Z654,Z3910,Z654,Z654⟩,(R Z1309 u28 28),(R Z2112 u106 106),(R u57 Z2951 57)⟩,⟨⟨Z789,Z3985,Z789,Z789⟩,(R u85 Z1481 85),Z2370,(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3260 u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z820,Z4013,Z820,Z820⟩,Z1518,Z2415⟩,⟨⟨(R Z297 u69 69),Z3547,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1011 u28 28),Z4087,(R Z1011 u28 28),(R Z1011 u28 28)⟩,(R Z1628 u28 28),Z2650⟩,⟨⟨Z542,Z3817,Z542,Z542⟩,(R u85 Z1169 85),(R u37 Z1915 37),(R u120 Z2892 120)⟩,⟨⟨Z709,Z3933,Z709,Z709⟩,(R Z1366 u28 28),(R u44 (R u42 Z2225 42) 44),(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3319,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z894,Z4031,Z894,Z894⟩,Z1544,Z2463⟩,⟨⟨Z400,Z3596,Z400,Z400⟩,⟨Z1038,(R Z4108 u100 100),Z1038,Z1038⟩,Z1659,Z2682⟩,⟨⟨Z562,Z3866,Z562,Z562⟩,(R u120 Z1215 120),(R u101 Z1985 101),(R u57 Z2923 57)⟩,⟨⟨Z751,Z3952,Z751,Z751⟩,Z1423,(R u44 Z2241 44),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3424,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z929,Z4049,Z929,Z929⟩,Z1563,Z2563⟩,⟨⟨(R u65 Z450 65),Z3668,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1076,Z4136,Z1076,Z1076⟩,(R (R Z1760 u100 100) u106 106),Z2770⟩,⟨⟨(R Z616 u108 108),Z3896,(R Z616 u108 108),(R Z616 u108 108)⟩,(R u57 Z1242 57),(R u120 Z2051 120),(R u121 Z2939 121)⟩,⟨⟨Z775,Z3971,Z775,Z775⟩,Z1439,(R u42 Z2335 42),(R u121 Z3143 121)⟩⟩,⟨⟨⟨Z181,Z3493,Z181,Z181⟩,⟨Z968,(R Z4067 u100 100),Z968,Z968⟩,Z1591,Z2615⟩,⟨⟨Z497,Z3775,Z497,Z497⟩,⟨(R u85 Z1111 85),Z4158,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u37 (R Z1888 u5 5) 37),Z2824⟩,⟨⟨(R Z666 u69 69),Z3916,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1313,(R u44 (R u42 Z2130 42) 44),(R u57 Z2955 57)⟩,⟨⟨Z796,Z3991,Z796,Z796⟩,(R u85 Z1490 85),(R Z2377 u106 106),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3265,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z824,Z4017,Z824,Z824⟩,Z1529,Z2420⟩,⟨⟨Z309,Z3568,Z309,Z309⟩,⟨Z1020,Z4092,Z1020,Z1020⟩,Z1634,Z2657⟩,⟨⟨Z546,Z3830,Z546,Z546⟩,Z1182,(R u101 Z1935 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z718,Z3938,Z718,Z718⟩,Z1375,(R u44 Z2229 44),(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3325,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z899,Z4035,Z899,Z899⟩,Z1548,(R (R Z2482 u108 108) u128 128)⟩,⟨⟨Z404,Z3616,Z404,Z404⟩,⟨(R u21 Z1044 21),(R Z4113 u100 100),(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u37 (R u1 Z1678 1) 37),(R u120 Z2691 120)⟩,⟨⟨(R Z586 u28 28),Z3875,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1219,(R u101 Z1995 101),(R u57 Z2927 57)⟩,⟨⟨Z757,Z3958,Z757,Z757⟩,Z1427,(R u37 Z2291 37),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3437,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z933,(R Z4053 u100 100),Z933,Z933⟩,Z1570,Z2568⟩,⟨⟨(R u42 Z469 42),Z3710,(R u42 Z469 42),(R u42 Z469 42)⟩,⟨(R u21 Z1080 21),Z4141,(R u21 Z1080 21),(R u21 Z1080 21)⟩,Z1782,(R u120 Z2790 120)⟩,⟨⟨Z621,Z3901,Z621,Z621⟩,(R u121 Z1265 121),Z2064,(R u121 Z2943 121)⟩,⟨⟨Z779,Z3976,Z779,Z779⟩,Z1444,(R u42 Z2342 42),Z3158⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3508,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z979,Z4072,Z979,Z979⟩,Z1597,Z2626⟩,⟨⟨(R Z510 u106 106),Z3782,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u21 Z1130 21),Z4165,(R u21 Z1130 21),(R u21 Z1130 21)⟩,(R u101 Z1892 101),(R u120 Z2839 120)⟩,⟨⟨Z671,Z3920,Z671,Z671⟩,Z1331,Z2170,(R u121 Z2976 121)⟩,⟨⟨Z806,Z3997,Z806,Z806⟩,Z1501,Z2388,Z3232⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3237,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z812,Z4002,Z812,Z812⟩,Z1511,Z2402⟩,⟨⟨Z285,Z3517,Z285,Z285⟩,⟨Z985,Z4078,Z985,Z985⟩,Z1602,Z2642⟩,⟨⟨Z528,Z3789,Z528,Z528⟩,(R u21 Z1144 21),(R u101 Z1901 101),Z2850⟩,⟨⟨Z698,Z3925,Z698,Z698⟩,Z1339,(R Z2217 u108 108),(R u57 Z3000 57)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3274,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z4022 u100 100),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1537,Z2427⟩,⟨⟨Z336,Z3575,Z336,Z336⟩,⟨Z1026,Z4100,Z1026,Z1026⟩,Z1643,(R Z2668 u56 56)⟩,⟨⟨Z554,Z3854,Z554,Z554⟩,Z1194,(R u101 Z1940 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z723,Z3944,Z723,Z723⟩,Z1389,(R u44 (R u42 Z2234 42) 44),(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3333,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z922,Z4041,Z922,Z922⟩,Z1553,(R (R Z2487 u108 108) u128 128)⟩,⟨⟨Z429,Z3644,Z429,Z429⟩,⟨(R u85 Z1064 85),Z4128,(R u85 Z1064 85),(R u85 Z1064 85)⟩,Z1712,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z603,Z3881,Z603,Z603⟩,(R u120 Z1224 120),(R u101 Z2000 101),(R u121 Z2932 121)⟩,⟨⟨Z765,Z3963,Z765,Z765⟩,Z1432,(R u101 Z2313 101),(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z160,Z3456,Z160,Z160⟩,⟨Z944,Z4059,Z944,Z944⟩,Z1583,Z2591⟩,⟨⟨Z476,Z3721,Z476,Z476⟩,⟨(R u85 Z1104 85),Z4147,(R u85 Z1104 85),(R u85 Z1104 85)⟩,Z1811,(R u120 Z2795 120)⟩,⟨⟨Z648,(R Z3906 u100 100),Z648,Z648⟩,(R u121 Z1280 121),(R u121 Z2102 121),(R u57 Z2948 57)⟩,⟨⟨Z786,Z3982,Z786,Z786⟩,(R u21 Z1452 21),Z2359,Z3183⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3257,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z816,Z4008,Z816,Z816⟩,Z1515,Z2412⟩,⟨⟨Z291,Z3524,Z291,Z291⟩,⟨Z990,Z4084,Z990,Z990⟩,Z1606,Z2646⟩,⟨⟨Z534,Z3799,Z534,Z534⟩,(R u85 Z1166 85),(R u37 Z1910 37),(R u120 Z2888 120)⟩,⟨⟨Z704,Z3930,Z704,Z704⟩,(R Z1363 u28 28),(R Z2221 u108 108),(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3285 u56 56),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4027,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1541,Z2435⟩,⟨⟨(R Z352 u69 69),Z3589,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1034,(R Z4105 u100 100),Z1034,Z1034⟩,(R Z1656 u128 128),Z2677⟩,⟨⟨Z558,Z3861,Z558,Z558⟩,(R Z1206 u56 56),(R u37 Z1961 37),(R u57 Z2918 57)⟩,⟨⟨Z747,Z3948,Z747,Z747⟩,Z1393,(R u44 (R u42 Z2238 42) 44),(R Z3074 u28 28)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3351,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z926,Z4045,Z926,Z926⟩,Z1559,Z2541⟩,⟨⟨(R u65 Z443 65),Z3661,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1069 85),Z4133,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u42 Z1732 42),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z613 u108 108),Z3886,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1229,(R u120 Z2045 120),(R u121 Z2936 121)⟩,⟨⟨Z772,Z3967,Z772,Z772⟩,Z1436,Z2325,(R u121 Z3132 121)⟩⟩,⟨⟨⟨Z173,Z3465,Z173,Z173⟩,⟨Z956,Z4064,Z956,Z956⟩,Z1587,Z2601⟩,⟨⟨Z488,Z3756,Z488,Z488⟩,⟨(R u85 Z1108 85),Z4153,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u44 Z1827 44),Z2804⟩,⟨⟨Z657,Z3911,Z657,Z657⟩,(R Z1310 u28 28),(R u44 (R u42 Z2121 42) 44),(R u57 (R u42 Z2952 42) 57)⟩,⟨⟨Z791,Z3986,Z791,Z791⟩,(R u85 Z1482 85),Z2371,(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3261 u128 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z821,Z4014,Z821,Z821⟩,Z1519,Z2416⟩,⟨⟨(R Z298 u69 69),Z3563,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1013 u28 28),Z4088,(R Z1013 u28 28),(R Z1013 u28 28)⟩,(R Z1629 u28 28),Z2651⟩,⟨⟨Z543,Z3820,Z543,Z543⟩,(R u85 Z1170 85),(R u101 Z1932 101),(R u120 Z2897 120)⟩,⟨⟨Z711,Z3934,Z711,Z711⟩,Z1367,(R u44 (R u42 Z2226 42) 44),(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3321,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z896,Z4032,Z896,Z896⟩,Z1545,Z2465⟩,⟨⟨Z401,Z3613,Z401,Z401⟩,⟨Z1039,(R Z4109 u100 100),Z1039,Z1039⟩,(R u37 (R u1 Z1666 1) 37),(R u120 Z2684 120)⟩,⟨⟨Z564,Z3868,Z564,Z564⟩,Z1216,(R u101 Z1986 101),(R u57 Z2924 57)⟩,⟨⟨Z752,Z3953,Z752,Z752⟩,Z1424,(R u44 Z2242 44),(R Z3100 u128 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3425,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z930,Z4050,Z930,Z930⟩,Z1565,Z2564⟩,⟨⟨Z455,Z3670,Z455,Z455⟩,⟨(R u21 Z1077 21),Z4138,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R (R Z1762 u100 100) u106 106),Z2771⟩,⟨⟨(R Z617 u108 108),Z3897,(R Z617 u108 108),(R Z617 u108 108)⟩,(R u57 Z1245 57),Z2052,(R u121 Z2940 121)⟩,⟨⟨Z776,Z3972,Z776,Z776⟩,Z1440,Z2339,(R u121 Z3144 121)⟩⟩,⟨⟨⟨Z184,Z3495,Z184,Z184⟩,⟨Z969,Z4069,Z969,Z969⟩,Z1592,Z2616⟩,⟨⟨Z499,Z3776,Z499,Z499⟩,⟨(R u85 Z1112 85),Z4159,(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u101 Z1889 101),(R Z2829 u56 56)⟩,⟨⟨(R Z668 u69 69),Z3917,(R Z668 u69 69),(R Z668 u69 69)⟩,(R Z1314 u28 28),(R u44 (R u42 Z2132 42) 44),(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨Z797,Z3992,Z797,Z797⟩,(R u85 Z1493 85),(R Z2380 u106 106),Z3211⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3267,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z827,Z4018,Z827,Z827⟩,Z1530,Z2421⟩,⟨⟨Z331,Z3569,Z331,Z331⟩,⟨Z1022,Z4094,Z1022,Z1022⟩,Z1635,Z2661⟩,⟨⟨Z547,Z3833,Z547,Z547⟩,Z1187,(R u101 Z1936 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z719,Z3939,Z719,Z719⟩,Z1378,(R u44 Z2230 44),(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3326,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z901,Z4036,Z901,Z901⟩,Z1549,(R Z2483 u108 108)⟩,⟨⟨Z405,Z3617,Z405,Z405⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4124,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2697 u100 100)⟩,⟨⟨Z592,Z3876,Z592,Z592⟩,Z1220,(R u101 Z1996 101),(R u57 Z2928 57)⟩,⟨⟨Z761,Z3959,Z761,Z761⟩,Z1428,(R u101 Z2304 101),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3439,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z934,Z4055,Z934,Z934⟩,Z1571,Z2580⟩,⟨⟨Z471,Z3712,Z471,Z471⟩,⟨(R u21 Z1083 21),Z4142,(R u21 Z1083 21),(R u21 Z1083 21)⟩,Z1785,(R u120 Z2791 120)⟩,⟨⟨Z622,Z3902,Z622,Z622⟩,(R u121 Z1268 121),(R u57 (R u42 Z2067 42) 57),(R u121 Z2944 121)⟩,⟨⟨Z780,Z3978,Z780,Z780⟩,Z1445,Z2345,Z3173⟩⟩,⟨⟨⟨(R Z193 u100 100),Z3509,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z980,Z4073,Z980,Z980⟩,Z1598,Z2627⟩,⟨⟨Z512,Z3783,Z512,Z512⟩,⟨(R u21 Z1131 21),Z4166,(R u21 Z1131 21),(R u21 Z1131 21)⟩,(R u101 Z1894 101),(R u120 Z2840 120)⟩,⟨⟨Z684,Z3921,Z684,Z684⟩,Z1335,(R u44 Z2177 44),(R u121 Z2977 121)⟩,⟨⟨Z807,Z3998,Z807,Z807⟩,Z1503,Z2389,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3251,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z813,Z4003,Z813,Z813⟩,Z1512,Z2404⟩,⟨⟨Z287,Z3519,Z287,Z287⟩,⟨Z986,(R Z4079 u100 100),Z986,Z986⟩,Z1603,Z2643⟩,⟨⟨Z529,Z3791,Z529,Z529⟩,(R u21 Z1145 21),(R u101 (R Z1904 u69 69) 101),Z2851⟩,⟨⟨Z699,Z3926,Z699,Z699⟩,Z1340,(R Z2218 u108 108),(R u57 Z3001 57)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3276,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4024,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1538,Z2430⟩,⟨⟨Z344,Z3577,Z344,Z344⟩,⟨Z1028,Z4101,Z1028,Z1028⟩,Z1644,(R Z2672 u56 56)⟩,⟨⟨Z555,Z3858,Z555,Z555⟩,Z1196,(R u101 Z1941 101),(R u57 Z2914 57)⟩,⟨⟨Z724,Z3945,Z724,Z724⟩,Z1390,(R u44 (R u42 Z2235 42) 44),(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3337,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z923,Z4042,Z923,Z923⟩,Z1554,(R u57 Z2490 57)⟩,⟨⟨(R u65 Z434 65),Z3654,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 Z1065 85),Z4130,(R u85 Z1065 85),(R u85 Z1065 85)⟩,(R u42 Z1726 42),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z605,Z3882,Z605,Z605⟩,(R u120 Z1226 120),Z2009,(R u121 Z2933 121)⟩,⟨⟨Z767,Z3964,Z767,Z767⟩,Z1433,(R u101 Z2317 101),(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z161,Z3458,Z161,Z161⟩,⟨Z945,Z4060,Z945,Z945⟩,Z1584,Z2592⟩,⟨⟨(R u42 Z478 42),Z3722,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u85 Z1105 85),Z4149,(R u85 Z1105 85),(R u85 Z1105 85)⟩,(R Z1813 u100 100),Z2796⟩,⟨⟨Z650,Z3908,Z650,Z650⟩,Z1282,(R u121 Z2106 121),(R u57 (R u42 Z2949 42) 57)⟩,⟨⟨Z787,Z3983,Z787,Z787⟩,Z1470,Z2365,Z3204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3258 u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z818,Z4011,Z818,Z818⟩,Z1516,Z2413⟩,⟨⟨Z293,Z3525,Z293,Z293⟩,⟨Z995,Z4085,Z995,Z995⟩,Z1608,Z2647⟩,⟨⟨Z539,Z3810,Z539,Z539⟩,(R u85 Z1167 85),(R u37 Z1911 37),(R u120 Z2889 120)⟩,⟨⟨Z705,Z3931,Z705,Z705⟩,(R Z1364 u28 28),Z2222,(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3317,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4028,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1542,(R u44 Z2448 44)⟩,⟨⟨Z353,Z3591,Z353,Z353⟩,⟨Z1036,(R Z4106 u100 100),Z1036,Z1036⟩,(R Z1657 u128 128),(R u120 Z2678 120)⟩,⟨⟨Z559,Z3862,Z559,Z559⟩,Z1213,(R u37 Z1970 37),(R u57 Z2919 57)⟩,⟨⟨Z748,(R Z3949 u100 100),Z748,Z748⟩,Z1421,(R u44 (R u42 Z2239 42) 44),Z3087⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3352,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z927,Z4047,Z927,Z927⟩,Z1560,Z2545⟩,⟨⟨(R u65 Z447 65),Z3663,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 Z1073 85),Z4134,(R u85 Z1073 85),(R u85 Z1073 85)⟩,Z1757,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z614 u108 108),Z3887,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1235,Z2046,(R u121 Z2937 121)⟩,⟨⟨Z773,Z3968,Z773,Z773⟩,Z1437,Z2329,(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z175,Z3467,Z175,Z175⟩,⟨Z959,Z4065,Z959,Z959⟩,Z1588,Z2606⟩,⟨⟨Z491,Z3762,Z491,Z491⟩,⟨(R u85 Z1109 85),Z4156,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u44 Z1833 44),Z2806⟩,⟨⟨Z660,Z3913,Z660,Z660⟩,(R Z1311 u28 28),(R u42 Z2124 42),(R u57 Z2953 57)⟩,⟨⟨Z793,Z3987,Z793,Z793⟩,(R u85 Z1487 85),Z2375,(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3262 u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z822,Z4015,Z822,Z822⟩,Z1520,Z2417⟩,⟨⟨Z305,Z3564,Z305,Z305⟩,⟨(R Z1014 u28 28),Z4089,(R Z1014 u28 28),(R Z1014 u28 28)⟩,(R Z1631 u28 28),Z2655⟩,⟨⟨Z544,Z3823,Z544,Z544⟩,(R u85 Z1171 85),(R u101 Z1933 101),(R u120 Z2901 120)⟩,⟨⟨Z714,Z3935,Z714,Z714⟩,Z1372,(R u44 (R u42 Z2227 42) 44),(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3322,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z897,Z4033,Z897,Z897⟩,Z1546,Z2470⟩,⟨⟨Z402,Z3614,Z402,Z402⟩,⟨Z1040,(R Z4111 u100 100),Z1040,Z1040⟩,(R u37 (R u1 Z1672 1) 37),(R u120 Z2686 120)⟩,⟨⟨Z565,Z3873,Z565,Z565⟩,(R u120 Z1217 120),(R u101 Z1987 101),(R u57 Z2925 57)⟩,⟨⟨Z753,Z3954,Z753,Z753⟩,Z1425,Z2276,(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3427,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z931,Z4051,Z931,Z931⟩,Z1566,Z2565⟩,⟨⟨Z459,Z3707,Z459,Z459⟩,⟨(R u21 Z1078 21),Z4139,(R u21 Z1078 21),(R u21 Z1078 21)⟩,Z1765,(R Z2776 u56 56)⟩,⟨⟨Z618,Z3899,Z618,Z618⟩,(R u57 Z1248 57),(R u120 Z2053 120),(R u121 Z2941 121)⟩,⟨⟨Z777,Z3973,Z777,Z777⟩,Z1441,(R u42 Z2340 42),(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3500,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z970,Z4070,Z970,Z970⟩,Z1595,Z2618⟩,⟨⟨Z502,Z3778,Z502,Z502⟩,⟨Z1128,Z4160,Z1128,Z1128⟩,(R u101 Z1890 101),(R u120 Z2837 120)⟩,⟨⟨(R Z669 u69 69),Z3918,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1325,(R u44 (R u42 Z2133 42) 44),(R u121 Z2973 121)⟩,⟨⟨Z804,(R Z3993 u100 100),Z804,Z804⟩,Z1496,Z2382,Z3213⟩⟩⟩,⟨⟨⟨⟨Z35,Z3268,Z35,Z35⟩,⟨Z830,Z4019,Z830,Z830⟩,Z1532,Z2424⟩,⟨⟨Z333,Z3570,Z333,Z333⟩,⟨Z1023,Z4097,Z1023,Z1023⟩,Z1637,Z2662⟩,⟨⟨Z548,Z3835,Z548,Z548⟩,Z1188,(R u101 Z1937 101),(R u120 Z2908 120)⟩,⟨⟨Z720,Z3940,Z720,Z720⟩,Z1381,(R u44 Z2231 44),(R u121 Z3036 121)⟩⟩,⟨⟨⟨Z87,Z3327,Z87,Z87⟩,⟨Z903,Z4037,Z903,Z903⟩,Z1550,(R (R Z2484 u108 108) u128 128)⟩,⟨⟨Z406,Z3618,Z406,Z406⟩,⟨(R u85 Z1060 85),Z4125,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u101 (R u65 Z1698 65) 101),Z2700⟩,⟨⟨Z593,Z3878,Z593,Z593⟩,(R u120 Z1221 120),(R u101 Z1997 101),(R u57 Z2929 57)⟩,⟨⟨Z762,Z3960,Z762,Z762⟩,Z1429,(R u101 Z2307 101),Z3105⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3446,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z936,Z4056,Z936,Z936⟩,Z1572,Z2588⟩,⟨⟨(R u42 Z472 42),Z3713,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u21 Z1085 21),Z4143,(R u21 Z1085 21),(R u21 Z1085 21)⟩,Z1787,(R u120 Z2792 120)⟩,⟨⟨(R Z643 u5 5),Z3903,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u121 Z1271 121),(R u57 (R u42 Z2070 42) 57),(R u121 Z2945 121)⟩,⟨⟨Z782,Z3979,Z782,Z782⟩,Z1446,(R u42 Z2346 42),Z3179⟩⟩,⟨⟨⟨Z261,Z3510,Z261,Z261⟩,⟨Z982,Z4074,Z982,Z982⟩,Z1599,Z2630⟩,⟨⟨Z518,Z3784,Z518,Z518⟩,⟨(R u21 Z1133 21),Z4167,(R u21 Z1133 21),(R u21 Z1133 21)⟩,(R u101 Z1895 101),(R u120 Z2841 120)⟩,⟨⟨Z694,Z3922,Z694,Z694⟩,Z1336,(R u44 Z2179 44),(R u121 Z2979 121)⟩,⟨⟨Z808,Z3999,Z808,Z808⟩,Z1504,Z2392,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3252,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z814,Z4004,Z814,Z814⟩,Z1513,Z2409⟩,⟨⟨Z288,Z3521,Z288,Z288⟩,⟨Z988,(R Z4080 u100 100),Z988,Z988⟩,Z1604,Z2644⟩,⟨⟨Z531,Z3792,Z531,Z531⟩,(R u85 Z1156 85),Z1905,Z2858⟩,⟨⟨Z700,Z3927,Z700,Z700⟩,Z1341,(R Z2219 u108 108),(R u57 Z3003 57)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3277,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4025,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1539,Z2432⟩,⟨⟨(R Z347 u69 69),Z3578,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1031,Z4102,Z1031,Z1031⟩,(R Z1654 u128 128),(R u120 Z2674 120)⟩,⟨⟨Z556,Z3859,Z556,Z556⟩,Z1199,Z1957,(R u57 Z2915 57)⟩,⟨⟨Z728,Z3946,Z728,Z728⟩,Z1391,(R u44 (R u42 Z2236 42) 44),(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3339,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z924,Z4043,Z924,Z924⟩,Z1557,(R u121 Z2516 121)⟩,⟨⟨(R u65 Z437 65),Z3656,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 Z1066 85),Z4131,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u42 Z1727 42),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z608,Z3883,Z608,Z608⟩,(R u120 Z1227 120),Z2011,(R u121 Z2934 121)⟩,⟨⟨Z769,Z3965,Z769,Z769⟩,Z1434,(R u101 Z2320 101),(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z163,Z3460,Z163,Z163⟩,⟨Z946,Z4062,Z946,Z946⟩,Z1585,Z2593⟩,⟨⟨(R u42 Z479 42),Z3724,(R u42 Z479 42),(R u42 Z479 42)⟩,⟨(R u85 Z1106 85),Z4151,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R Z1814 u100 100),Z2797⟩,⟨⟨Z651,Z3909,Z651,Z651⟩,Z1288,(R u121 Z2109 121),(R u57 Z2950 57)⟩,⟨⟨Z788,Z3984,Z788,Z788⟩,(R u85 Z1475 85),Z2369,(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3259 u128 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z819,Z4012,Z819,Z819⟩,Z1517,Z2414⟩,⟨⟨(R Z294 u69 69),Z3545,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z996,Z4086,Z996,Z996⟩,(R Z1627 u28 28),Z2649⟩,⟨⟨Z541,Z3816,Z541,Z541⟩,(R u85 Z1168 85),(R u37 Z1913 37),(R u120 Z2891 120)⟩,⟨⟨Z707,Z3932,Z707,Z707⟩,(R Z1365 u28 28),(R u44 (R u42 Z2224 42) 44),(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3318,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z883,Z4029,Z883,Z883⟩,Z1543,Z2459⟩,⟨⟨Z380,Z3595,Z380,Z380⟩,⟨Z1037,(R Z4107 u100 100),Z1037,Z1037⟩,(R Z1658 u128 128),(R u120 Z2680 120)⟩,⟨⟨Z560,Z3864,Z560,Z560⟩,Z1214,(R u37 Z1972 37),(R u57 Z2922 57)⟩,⟨⟨Z749,Z3951,Z749,Z749⟩,Z1422,(R u44 Z2240 44),Z3093⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3408,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z928,Z4048,Z928,Z928⟩,Z1562,Z2562⟩,⟨⟨(R u65 Z449 65),Z3665,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4135,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R (R Z1759 u100 100) u106 106),Z2753⟩,⟨⟨(R Z615 u108 108),Z3895,(R Z615 u108 108),(R Z615 u108 108)⟩,(R u57 Z1239 57),(R u120 Z2047 120),(R u121 Z2938 121)⟩,⟨⟨Z774,(R Z3969 u100 100),Z774,Z774⟩,Z1438,(R u42 Z2330 42),(R u121 Z3138 121)⟩⟩,⟨⟨⟨Z178,Z3488,Z178,Z178⟩,⟨Z967,Z4066,Z967,Z967⟩,Z1589,Z2613⟩,⟨⟨Z496,Z3763,Z496,Z496⟩,⟨(R u85 Z1110 85),Z4157,(R u85 Z1110 85),(R u85 Z1110 85)⟩,Z1841,Z2823⟩,⟨⟨(R Z665 u69 69),Z3915,(R Z665 u69 69),(R Z665 u69 69)⟩,(R Z1312 u28 28),(R u44 (R u42 Z2128 42) 44),(R u57 (R u42 Z2954 42) 57)⟩,⟨⟨Z794,Z3988,Z794,Z794⟩,(R u85 Z1488 85),(R Z2376 u106 106),Z3209⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3263,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z823,Z4016,Z823,Z823⟩,Z1527,Z2418⟩,⟨⟨Z308,Z3566,Z308,Z308⟩,⟨(R Z1015 u28 28),Z4090,(R Z1015 u28 28),(R Z1015 u28 28)⟩,(R Z1632 u28 28),Z2656⟩,⟨⟨Z545,Z3825,Z545,Z545⟩,Z1180,(R u101 Z1934 101),(R u120 Z2904 120)⟩,⟨⟨Z715,Z3937,Z715,Z715⟩,Z1373,(R u44 Z2228 44),(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3323,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z898,Z4034,Z898,Z898⟩,Z1547,Z2476⟩,⟨⟨Z403,Z3615,Z403,Z403⟩,⟨Z1041,(R Z4112 u100 100),Z1041,Z1041⟩,(R u37 (R u1 Z1677 1) 37),Z2688⟩,⟨⟨(R u44 Z569 44),Z3874,(R u44 Z569 44),(R u44 Z569 44)⟩,(R u120 Z1218 120),(R u101 Z1988 101),(R u57 Z2926 57)⟩,⟨⟨Z756,Z3956,Z756,Z756⟩,Z1426,(R u37 Z2278 37),(R Z3102 u108 108)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3428,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z932,Z4052,Z932,Z932⟩,Z1569,Z2567⟩,⟨⟨Z465,Z3708,Z465,Z465⟩,⟨(R u21 Z1079 21),Z4140,(R u21 Z1079 21),(R u21 Z1079 21)⟩,Z1773,(R Z2777 u56 56)⟩,⟨⟨Z619,Z3900,Z619,Z619⟩,(R u57 Z1251 57),(R u120 Z2057 120),(R u121 Z2942 121)⟩,⟨⟨Z778,Z3974,Z778,Z778⟩,Z1442,(R u42 Z2341 42),Z3155⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3505,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z971,Z4071,Z971,Z971⟩,Z1596,Z2619⟩,⟨⟨(R Z507 u106 106),Z3780,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1129,Z4161,Z1129,Z1129⟩,(R u101 Z1891 101),(R u120 Z2838 120)⟩,⟨⟨(R Z670 u69 69),Z3919,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1328,(R u42 Z2142 42),(R u121 Z2974 121)⟩,⟨⟨Z805,(R Z3994 u100 100),Z805,Z805⟩,Z1500,Z2385,Z3220⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3270,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4020,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1533,Z2425⟩,⟨⟨Z334,Z3572,Z334,Z334⟩,⟨Z1024,Z4098,Z1024,Z1024⟩,Z1638,Z2663⟩,⟨⟨Z550,Z3837,Z550,Z550⟩,Z1190,(R u101 Z1938 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z721,Z3942,Z721,Z721⟩,Z1384,(R u44 Z2232 44),(R u121 Z3037 121)⟩⟩,⟨⟨⟨Z88,Z3328,Z88,Z88⟩,⟨Z906,(R Z4038 u100 100),Z906,Z906⟩,Z1551,(R Z2485 u128 128)⟩,⟨⟨(R u1 Z408 1),Z3619,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u85 Z1061 85),Z4126,(R u85 Z1061 85),(R u85 Z1061 85)⟩,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z596,Z3879,Z596,Z596⟩,Z1222,(R u101 Z1998 101),(R u121 Z2930 121)⟩,⟨⟨Z763,Z3961,Z763,Z763⟩,Z1430,(R u101 Z2310 101),(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z141,Z3449,Z141,Z141⟩,⟨Z941,Z4057,Z941,Z941⟩,Z1580,Z2589⟩,⟨⟨Z473,Z3715,Z473,Z473⟩,⟨(R u21 Z1086 21),Z4145,(R u21 Z1086 21),(R u21 Z1086 21)⟩,Z1808,(R u120 Z2793 120)⟩,⟨⟨Z645,Z3904,Z645,Z645⟩,(R u121 Z1274 121),(R u57 (R u42 Z2074 42) 57),Z2946⟩,⟨⟨Z783,Z3980,Z783,Z783⟩,Z1447,(R u42 Z2348 42),Z3180⟩⟩,⟨⟨⟨Z262,Z3512,Z262,Z262⟩,⟨Z983,Z4076,Z983,Z983⟩,Z1600,Z2639⟩,⟨⟨Z522,Z3786,Z522,Z522⟩,(R u21 Z1140 21),(R u101 Z1896 101),(R u120 Z2842 120)⟩,⟨⟨Z695,Z3923,Z695,Z695⟩,Z1337,Z2196,(R u121 Z2981 121)⟩,⟨⟨Z809,Z4000,Z809,Z809⟩,Z1506,Z2398,Z3235⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
