import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2712254 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 97318390276241) (lf 53332555702301) (lf 3309861)) (node (lf 97316511015049) (lf 94905178124558541550665754) (lf 61029942616103) (lf 3424615)) (node (lf 52231030431771) (lf 1441187619047604256) (lf 1144045712428351662) (lf 139648580960286)) (node (lf 1384489) (lf 16040845519) (lf 8523833403) (lf 1384489))) (node (node (lf 13221666949) (lf 12550824083) (lf 1826911) (lf 3326257)) (node (lf 29139004465157) (lf 35738221977629) (lf 66527500755017) (lf 3449251)) (node (lf 53330676293649) (lf 12027664488512367419398) (lf 811059) (lf 117661166649416)) (node (lf 8560118005452542083208) (lf 14027399313) (lf 139105067049149) (lf 8560118005452542083208))) (node (node (lf 13356032135) (lf 11437260579116744491030) (lf 123710025097375) (lf 3408193)) (node (lf 118209782145171) (lf 9298023808194401632412) (lf 128108608430249) (lf 3506559)) (node (lf 125905692598437) (lf 936859236700815496) (lf 8389566517) (lf 125905692598437)) (node (lf 7315365933) (lf 1761367) (lf 2089185) (lf 7315365933))) (node (node (lf 24740957921293) (lf 106115288719541) (lf 6913040483) (lf 3211601)) (node (lf 18143888236565) (lf 106115691372719) (lf 15906676941) (lf 2080894)) (node (lf 56628540137479) (lf 14832771277) (lf 16712130743) (lf 56628540137479)) (node (lf 11879702695) (lf 1794139) (lf 3293443) (lf 11879702695)))) (node (node (node (lf 9798992004) (lf 11879653521) (lf 15101305051) (lf 3408169)) (node (lf 7674638256168252850316) (lf 16845889723) (lf 128108608413863) (lf 3342701)) (node (lf 8191210140627843104918) (lf 55530505183301) (lf 1941713) (lf 123157516910646)) (node (lf 10920688686960707141640) (lf 12396644407632502292552) (lf 17114816699) (lf 10920688686960707141640))) (node (node (lf 1543577607) (lf 11363716799950764785700) (lf 69825498701855) (lf 3506485)) (node (lf 12147925139) (lf 33538661785629) (lf 66527500738601) (lf 3187075)) (node (lf 123705863954577) (lf 127008023060679) (lf 2023635) (lf 125358687682646)) (node (lf 163831125229612) (lf 1761491) (lf 14093884496544902529086) (lf 163831125229612))) (node (node (lf 40134925950983) (lf 11437512784544503480342) (lf 140202699579599) (lf 3547567)) (node (lf 118209782145159) (lf 35738356211743) (lf 136904835899561) (lf 1294366)) (node (lf 99517413499013) (lf 1044949476249731208) (lf 8121147495) (lf 99517413499013)) (node (lf 11611185293) (lf 122609976533143) (lf 2072801) (lf 11611185293))) (node (node (lf 95118293082253) (lf 136902151184567) (lf 59930162520101) (lf 3293533)) (node (lf 51129237020685) (lf 140200551866551) (lf 139104127393965) (lf 105563585773596)) (node (lf 100617059377319) (lf 15906611405) (lf 16577781975) (lf 100617059377319)) (node (lf 16040583343) (lf 16846135515) (lf 3449251) (lf 16040583343)))) (node (node (node (lf 2483200005) (lf 3557187603) (lf 139103053766813) (lf 3162411)) (node (lf 5570207763) (lf 1548349) (lf 9076870068535266394278) (lf 3482023)) (node (lf 18144022470673) (lf 15369576645) (lf 1007733) (lf 138550679928886)) (node (lf 10920940892388331913224) (lf 114912858284177) (lf 68727732019293) (lf 10920940892388331913224))) (node (node (lf 4765048839) (lf 101716973740181) (lf 69825364418591) (lf 3424567)) (node (lf 12147925125) (lf 106115557187741) (lf 136904835916005) (lf 3416479)) (node (lf 1351717) (lf 118211393151111) (lf 1859795) (lf 138553498501216)) (node (lf 12483674284) (lf 14430134419) (lf 17114816735) (lf 12483674284))) (node (node (lf 110510650499207) (lf 101717107859607) (lf 9371954918371161129118) (lf 3227975)) (node (lf 32437673631771) (lf 69823216705591) (lf 15638012073) (lf 1572928)) (node (lf 1026915284316102788) (lf 1695949) (lf 8523800663) (lf 1026915284316102788)) (node (lf 8707709976289488437388) (lf 1108007568553951382) (lf 2040001) (lf 8707709976289488437388))) (node (node (lf 918828892453707908) (lf 136901614280873) (lf 107598678058756990325784612) (lf 3375457)) (node (lf 85837127663781805736230924) (lf 140200551833759) (lf 69826438291503) (lf 139648446742556)) (node (lf 127005875314855) (lf 6375989319) (lf 8121147497) (lf 127005875314855)) (node (lf 35737416605737) (lf 14967070875) (lf 3178765) (lf 35737416605737)))) (node (node (node (lf 13221568645) (lf 12550840499) (lf 16980353229) (lf 3309867)) (node (lf 10403111059) (lf 33539064504349) (lf 1908841) (lf 3252619)) (node (lf 53328528793617) (lf 13758931077) (lf 974899) (lf 125357211287616)) (node (lf 101716168335497) (lf 14027432137) (lf 14020088513050675347516) (lf 101716168335497))) (node (node (lf 10134610055) (lf 828761849185206420) (lf 123710025195679) (lf 3211583)) (node (lf 47832447049751) (lf 106115557073053) (lf 15638257865) (lf 3359103)) (node (lf 55528894275589) (lf 1035941177416278150) (lf 8389599349) (lf 139653278580836)) (node (lf 3288702989) (lf 14765670548) (lf 17114833145) (lf 3288702989))) (node (node (lf 110512261177481) (lf 9076653869361651925142) (lf 6510338081) (lf 3244363)) (node (lf 120407194837147) (lf 69823216607263) (lf 68726792429613) (lf 1867876)) (node (lf 56628003282983) (lf 6241755205) (lf 7986667575) (lf 56628003282983)) (node (lf 4228243495) (lf 6510272585) (lf 3187075) (lf 4228243495))) (node (node (lf 113810124972175) (lf 1116998273120780456) (lf 1062977070778040484) (lf 3391845)) (node (lf 8117414157133615939732) (lf 1581121) (lf 16040911055) (lf 123155906297886)) (node (lf 127005875298439) (lf 16040730831) (lf 8523849851) (lf 127005875298439)) (node (lf 106114751783081) (lf 68725987057755) (lf 3277079) (lf 106114751783081))))) (node (node (node (node (lf 1106053) (lf 11879686289) (lf 68725987057693) (lf 3211559)) (node (lf 6493974569610265067656) (lf 12819341499) (lf 108203214782563847118798918) (lf 3457383)) (node (lf 86441664234464075638292494) (lf 1441187618913386528) (lf 1958125) (lf 105565330604086)) (node (lf 26940786663461) (lf 8781650092566125265038) (lf 16980599003) (lf 26940786663461))) (node (node (lf 13221798021) (lf 837769598330101906) (lf 69825498701915) (lf 3375413)) (node (lf 1243008891726479364) (lf 68723839311925) (lf 66527500754985) (lf 3473785)) (node (lf 88521357631633) (lf 118211393167559) (lf 111830139851395718072385586) (lf 123158724870216)) (node (lf 8560118009301034123400) (lf 15101206673) (lf 1139548160517701820) (lf 8560118009301034123400))) (node (node (lf 7305658333200028598407) (lf 11437512784544503578662) (lf 140202699612375) (lf 3440961)) (node (lf 100615985488007) (lf 9298023808193998979228) (lf 16712016101) (lf 3539327)) (node (lf 99517145063557) (lf 8560226109437932765320) (lf 7852564533) (lf 99517145063557)) (node (lf 11879686309) (lf 5839052823) (lf 2089153) (lf 11879686309))) (node (node (lf 42333143965709) (lf 101717107974313) (lf 15504023779) (lf 3293521)) (node (lf 51129505521691) (lf 106115691372703) (lf 15906676909) (lf 86871887822876)) (node (lf 10846928735012546469894) (lf 14832738501) (lf 17114783975) (lf 10846928735012546469894)) (node (lf 12819226791) (lf 6376104027) (lf 3326211) (lf 12819226791)))) (node (node (node (lf 1089541) (lf 1466419) (lf 123709890977949) (lf 3424553)) (node (lf 7674638256168252850312) (lf 12550824091) (lf 127008828350631) (lf 3211631)) (node (lf 8191210140627843072142) (lf 1459208065542299652) (lf 1908913) (lf 125356540198966)) (node (lf 10920940892388331929636) (lf 12396576851988690042896) (lf 16846119099) (lf 10920940892388331929636))) (node (node (lf 2617319431) (lf 11363716799950764785684) (lf 69825364451415) (lf 3522869)) (node (lf 99516339626117) (lf 68723570810925) (lf 57731139051561) (lf 3219847)) (node (lf 106113677893777) (lf 118210990497927) (lf 2023603) (lf 126458199326806)) (node (lf 1433773) (lf 1794259) (lf 14093884496544902398014) (lf 1433773))) (node (node (lf 40134925950981) (lf 101717107957927) (lf 122609976598687) (lf 3293509)) (node (lf 819742003734659206) (lf 69823350956087) (lf 128108474212521) (lf 1376296)) (node (lf 125906229502117) (lf 647245) (lf 8121147479) (lf 125906229502117)) (node (lf 15906218149) (lf 135804653068439) (lf 2072769) (lf 15906218149))) (node (node (lf 112710479126669) (lf 136901614297257) (lf 59930430971941) (lf 3342685)) (node (lf 51131384569877) (lf 140200551866527) (lf 1135037413527748780) (lf 123155772080156)) (node (lf 96218610196615) (lf 1695823) (lf 16577781943) (lf 96218610196615)) (node (lf 1450033) (lf 14832853147) (lf 3514795) (lf 1450033)))) (node (node (node (lf 4630683653) (lf 3959873587) (lf 15101305037) (lf 3195179)) (node (lf 10134659219) (lf 35738222026805) (lf 8781695141208057757862) (lf 3359091)) (node (lf 35736342749213) (lf 13490495621) (lf 958515) (lf 139650191573046)) (node (lf 97318121824421) (lf 15101206735) (lf 68727329366109) (lf 97318121824421))) (node (node (lf 10134560903) (lf 101716973625493) (lf 69825364353055) (lf 3522871)) (node (lf 810733704834072708) (lf 103916399665309) (lf 128108608659657) (lf 3441021)) (node (lf 29140078370853) (lf 127007486173319) (lf 1859763) (lf 139653010145376)) (node (lf 1417261) (lf 14698569875) (lf 17114816703) (lf 1417261))) (node (node (lf 110512261111943) (lf 105015642742935) (lf 1843297) (lf 3293511)) (node (lf 50029859676187) (lf 69823216705567) (lf 136904835670185) (lf 1638472)) (node (lf 1026919682631049348) (lf 1794255) (lf 8523800631) (lf 1026919682631049348)) (node (lf 3288719399) (lf 1108003719927611542) (lf 1843393) (lf 3288719399))) (node (node (lf 17043571204103) (lf 136902151184553) (lf 107598678076771388835266596) (lf 3408225)) (node (lf 88521223397525) (lf 140200551768223) (lf 69826438094895) (lf 92369580261406)) (node (lf 127004935774343) (lf 7449731143) (lf 1693419988264583272) (lf 127004935774343)) (node (lf 35737416572945) (lf 14698569883) (lf 3457297) (lf 35737416572945)))) (node (node (node (lf 11074117765) (lf 12148170899) (lf 14832738461) (lf 3326251)) (node (lf 7748434236364146507923) (lf 68723570860085) (lf 66527500755045) (lf 3375481)) (node (lf 53330676293663) (lf 15369543813) (lf 1007715) (lf 126456722931776)) (node (lf 101716168319113) (lf 114912724066449) (lf 14020088513050675216444) (lf 101716168319113))) (node (node (lf 11208351879) (lf 846776247694688404) (lf 123710025162959) (lf 3277119)) (node (lf 10256777031044682629126) (lf 103915996946589) (lf 15638257833) (lf 3383707)) (node (lf 10773348923201055662084) (lf 1035945575865442438) (lf 8121131109) (lf 136354877866086)) (node (lf 7315267629) (lf 14094467220) (lf 2089213) (lf 7315267629))) (node (node (lf 756683911430455428) (lf 9076626847213796245654) (lf 6510321697) (lf 3260747)) (node (lf 120407060603027) (lf 96111964126363120197550110) (lf 68726792233005) (lf 1884262)) (node (lf 30239321546759) (lf 7315497029) (lf 17114800375) (lf 30239321546759)) (node (lf 7449468967) (lf 8120967255) (lf 3227907) (lf 7449468967))) (node (node (lf 96217938911367) (lf 1531963) (lf 1044961022799544484) (lf 3424613)) (node (lf 8117414157133615890572) (lf 35738356260913) (lf 16040911023) (lf 125354929586206)) (node (lf 819750800968704134) (lf 14966972615) (lf 8389615707) (lf 819750800968704134)) (node (lf 11879702697) (lf 53332555816989) (lf 3490077) (lf 11879702697))))) (node (node (node (node (lf 1204357) (lf 106114751733905) (lf 68725718491165) (lf 3227943)) (node (lf 7674566190327676371080) (lf 12685107355) (lf 108203214782563847118798886) (lf 3178861)) (node (lf 86441664369572614550798358) (lf 7121298999747529801888) (lf 1958121) (lf 109963377180726)) (node (lf 57727112241189) (lf 1712209) (lf 16980598971) (lf 57727112241189))) (node (node (lf 7231862348606289805445) (lf 1482805) (lf 69825498701911) (lf 3391797)) (node (lf 99516339626131) (lf 68723839311917) (lf 57731273269289) (lf 3506553)) (node (lf 106113677910173) (lf 127007486189767) (lf 2056439) (lf 138551887888456)) (node (lf 8560118009301034107016) (lf 5839151123) (lf 2089087) (lf 8560118009301034107016))) (node (node (lf 1122313) (lf 11437512784544503578646) (lf 122610245099679) (lf 3473729)) (node (lf 118208171532423) (lf 1564735) (lf 15638241481) (lf 1179664)) (node (lf 125906229469349) (lf 1044945627757707400) (lf 2023543) (lf 125906229469349)) (node (lf 12685025453) (lf 52232641372183) (lf 2072825) (lf 12685025453))) (node (node (lf 9887797121270329483268) (lf 136901614297269) (lf 15436906723) (lf 3277139)) (node (lf 51129505521685) (lf 140200686117047) (lf 139104127590605) (lf 98966515908636)) (node (lf 10847144907794660253702) (lf 15906480325) (lf 17114783959) (lf 10847144907794660253702)) (node (lf 11745419407) (lf 6376087635) (lf 3350935) (lf 11745419407)))) (node (node (node (lf 1409359877) (lf 3691421747) (lf 16980353243) (lf 3457321)) (node (lf 7674638256168252833928) (lf 16845856923) (lf 131407143297191) (lf 3285391)) (node (lf 8191210140077751713934) (lf 13758963909) (lf 1071986469257216176) (lf 126456051843126)) (node (lf 10920940888539839889416) (lf 123709085573321) (lf 1144052860663316666) (lf 10920940888539839889416))) (node (node (lf 2617434119) (lf 11363716796102272647188) (lf 69825364451359) (lf 3359031)) (node (lf 10537312389) (lf 68723570810909) (lf 66527500509225) (lf 3375485)) (node (lf 123705863938193) (lf 127007083520135) (lf 2056419) (lf 125359358771296)) (node (lf 1532077) (lf 1728659) (lf 14093884496544365527102) (lf 1532077))) (node (node (lf 40134926016521) (lf 105015777091751) (lf 140202699579551) (lf 3342661)) (node (lf 963857191810515078) (lf 69823350956079) (lf 16712016073) (lf 1474612)) (node (lf 125906229436549) (lf 745551) (lf 8121147447) (lf 125906229436549)) (node (lf 12684992653) (lf 1108007568553951430) (lf 16980385985) (lf 12684992653))) (node (node (lf 112711552868493) (lf 106115288703145) (lf 107598678076773038304280644) (lf 3211615)) (node (lf 85837127663781805736280084) (lf 105015642808479) (lf 1957999) (lf 125354795368476)) (node (lf 127005338443943) (lf 6376005711) (lf 16577650871) (lf 127005338443943)) (node (lf 35737416622121) (lf 14967070931) (lf 3547567) (lf 35737416622121)))) (node (node (node (lf 10000343173) (lf 3691405331) (lf 16980386013) (lf 3244331)) (node (lf 10403094675) (lf 35738222026781) (lf 9076843046387410583718) (lf 3391859)) (node (lf 53328528793629) (lf 125907571875973) (lf 1007735) (lf 109964048269376)) (node (lf 101716168335525) (lf 123709085573265) (lf 68726792364093) (lf 101716168335525))) (node (node (lf 11208302727) (lf 846777897163571364) (lf 105784551419033653416149022) (lf 3391803)) (node (lf 1237015) (lf 106115557138605) (lf 128108608659625) (lf 3506557)) (node (lf 55528894308389) (lf 127008023044231) (lf 1728691) (lf 126459138850916)) (node (lf 3288703013) (lf 14832672917) (lf 17114587327) (lf 3288703013))) (node (node (lf 110510650499205) (lf 7010591510958326464662) (lf 6510338141) (lf 3162443)) (node (lf 87421711769747) (lf 69823216672815) (lf 1941613) (lf 1753174)) (node (lf 1368103) (lf 14631420108) (lf 7986798679) (lf 1368103)) (node (lf 4228259887) (lf 1108007568553853078) (lf 1144052860462039232) (lf 4228259887))) (node (node (lf 87420906365063) (lf 864792845495992488) (lf 107598678076773038304034852) (lf 3490145)) (node (lf 6936696433977169445004) (lf 9371810785588751548590) (lf 1648378493358686254) (lf 105563719991326)) (node (lf 100617059360903) (lf 7449862223) (lf 136905708339384) (lf 100617059360903)) (node (lf 11215841098488869093392) (lf 9224371956933029675162) (lf 3178773) (lf 11215841098488869093392)))) (node (node (node (lf 13221601413) (lf 12550856883) (lf 16980353181) (lf 3178801)) (node (lf 1220629) (lf 68723570860061) (lf 57731273498697) (lf 3408249)) (node (lf 35736342732817) (lf 1026932878649892996) (lf 1007699) (lf 138551351017536)) (node (lf 8560118009301034123428) (lf 14027432081) (lf 14020088513050138345532) (lf 8560118009301034123428))) (node (node (lf 11208417415) (lf 846777897163456660) (lf 140202833862871) (lf 3350935)) (node (lf 100615985488019) (lf 9298023808194401697964) (lf 136904835915977) (lf 3408255)) (node (lf 99517413531813) (lf 1646665) (lf 8121131061) (lf 138553901154406)) (node (lf 4094009381) (lf 120960373522580) (lf 2089209) (lf 4094009381))) (node (node (lf 900812293645844612) (lf 9076653869361651826838) (lf 12986944728738600452128) (lf 3293515)) (node (lf 120407194820755) (lf 96114251522628260181950494) (lf 1639370194458083372) (lf 2031736)) (node (lf 56628540153895) (lf 7315628109) (lf 16712130791) (lf 56628540153895)) (node (lf 7449600047) (lf 8120885321) (lf 3252619) (lf 7449600047))) (node (node (lf 44533509398541) (lf 4228358203) (lf 1062977070777794724) (lf 3539301)) (node (lf 1302559) (lf 1441187619047702576) (lf 16040714415) (lf 126454441230366)) (node (lf 1035923583082487942) (lf 16040714439) (lf 8389615675) (lf 1035923583082487942)) (node (lf 11879702673) (lf 68725718605853) (lf 3522847) (lf 11879702673))))) (node (node (node (node (lf 1204359) (lf 12953460905) (lf 12839366271999406604316) (lf 3309863)) (node (lf 7674638247921714299016) (lf 16845873339) (lf 108203214755541699262988326) (lf 3309933)) (node (lf 122606352326799) (lf 1613893) (lf 1958097) (lf 117659958689846)) (node (lf 57727649128485) (lf 53331750395921) (lf 17114816731) (lf 57727649128485))) (node (node (lf 1105927) (lf 11363464594523139899412) (lf 69825498701903) (lf 3424565)) (node (lf 10537312403) (lf 68723839311901) (lf 66527500738633) (lf 3539321)) (node (lf 123705863954589) (lf 113812943986823) (lf 2023651) (lf 123159664394326)) (node (lf 385069) (lf 1522266157846519826) (lf 14093884496544902529118) (lf 385069))) (node (node (lf 22541129293831) (lf 11437512780695877238806) (lf 140202699612319) (lf 3522881)) (node (lf 118209782210711) (lf 69823350956091) (lf 15638241449) (lf 1277980)) (node (lf 125905424130181) (lf 1044949476249747592) (lf 8523817079) (lf 125905424130181)) (node (lf 12684992677) (lf 135804653068487) (lf 16980582593) (lf 12684992677))) (node (node (lf 86321394720901) (lf 106115288719529) (lf 1876069) (lf 3178845)) (node (lf 51131384602653) (lf 105015911309471) (lf 139104127590573) (lf 100066027552796)) (node (lf 10847144912193109417990) (lf 13758931085) (lf 17114783927) (lf 10847144912193109417990)) (node (lf 16040452263) (lf 14967087323) (lf 3416479) (lf 16040452263)))) (node (node (node (lf 4630585349) (lf 3959857203) (lf 14832853149) (lf 3522857)) (node (lf 1543675923) (lf 9224227824150620029082) (lf 9076870068535266394310) (lf 3342703)) (node (lf 1318945) (lf 125907840344261) (lf 974965) (lf 136351656640566)) (node (lf 10920940892388331929608) (lf 14027448521) (lf 2072701) (lf 10920940892388331929608))) (node (node (lf 4764917767) (lf 11363716799950764670996) (lf 69825364418639) (lf 3408183)) (node (lf 12147990677) (lf 106115557187765) (lf 15638257893) (lf 3391869)) (node (lf 864779649745649808) (lf 127008023109831) (lf 2056403) (lf 126458870415456)) (node (lf 1532079) (lf 14698602707) (lf 14093884494345342271550) (lf 1532079))) (node (node (lf 92918464454791) (lf 105015777091735) (lf 140202699514015) (lf 3211591)) (node (lf 1269787) (lf 69823350956063) (lf 16712016041) (lf 1490998)) (node (lf 810742502202318980) (lf 181425459019852) (lf 8523800679) (lf 810742502202318980)) (node (lf 15906349229) (lf 999917328870719638) (lf 2040033) (lf 15906349229))) (node (node (lf 112711552835717) (lf 136902151184565) (lf 107598678076773038304280612) (lf 3318163)) (node (lf 85837127663781805736280076) (lf 140200551833775) (lf 69826438291535) (lf 138548935098396)) (node (lf 100616656707719) (lf 7449747535) (lf 2039929) (lf 100616656707719)) (node (lf 35737416622097) (lf 16846151899) (lf 3383707) (lf 35737416622097)))) (node (node (node (lf 11074084997) (lf 12282405043) (lf 15101304989) (lf 3260715)) (node (lf 12013707411) (lf 68723839311931) (lf 9076870068535266164902) (lf 3424627)) (node (lf 35736342749201) (lf 15369609413) (lf 974931) (lf 123158187999296)) (node (lf 101716705222823) (lf 14027448465) (lf 14020088513050675347548) (lf 101716705222823))) (node (node (lf 13355786375) (lf 846777897163571348) (lf 123710025195735) (lf 3522875)) (node (lf 30238650327047) (lf 106115557138589) (lf 16712016103) (lf 3539325)) (node (lf 55528894341157) (lf 963883583378350214) (lf 1126035161941164210) (lf 138553766936676)) (node (lf 4094042157) (lf 14765670596) (lf 9408965512754617893054) (lf 4094042157))) (node (node (lf 110512261111941) (lf 9076653869361651925158) (lf 53332690051105) (lf 3195211)) (node (lf 102815008792731) (lf 69823216672799) (lf 68726792429645) (lf 1835104)) (node (lf 30239724216359) (lf 1679437) (lf 7986798647) (lf 30239724216359)) (node (lf 7449485359) (lf 9076798001593970114710) (lf 3162371) (lf 7449485359))) (node (node (lf 96217938927759) (lf 1116998273120780468) (lf 1062977070778040516) (lf 3514795)) (node (lf 8117288054694580748428) (lf 9371810785588751483038) (lf 17114718439) (lf 109961766567966)) (node (lf 127005875364007) (lf 14966989007) (lf 2056315) (lf 127005875364007)) (node (lf 11215908654132681342992) (lf 1810525) (lf 3227927) (lf 11215908654132681342992)))) (node (node (node (lf 11074183301) (lf 12282388627) (lf 9298167940976811278492) (lf 3211569)) (node (lf 29139004465171) (lf 35738221977645) (lf 57731273498665) (lf 3424633)) (node (lf 53330676293661) (lf 1630279) (lf 1007667) (lf 139650862661696)) (node (lf 8560081976655523119240) (lf 15101206729) (lf 14020088509751603462204) (lf 8560081976655523119240))) (node (node (lf 13355901063) (lf 1499191) (lf 123710025162911) (lf 3375425)) (node (lf 118208171532435) (lf 9298023808194401697948) (lf 136904835915945) (lf 3441023)) (node (lf 95119098552453) (lf 1044949476249747652) (lf 8389566565) (lf 139653412798566)) (node (lf 7315234853) (lf 14765555860) (lf 17114800321) (lf 7315234853))) (node (node (lf 15944059559941) (lf 9076653868811560468630) (lf 1013431976714698912) (lf 3342667)) (node (lf 1286173) (lf 106115691405495) (lf 16980484325) (lf 2064508)) (node (lf 56628540203047) (lf 14027432133) (lf 16712130775) (lf 56628540203047)) (node (lf 7449468943) (lf 8120967241) (lf 3260675) (lf 7449468943))) (node (node (lf 82209907429036952849072140) (lf 4228341787) (lf 1892455) (lf 3359079)) (node (lf 52229017165847) (lf 1441187619047702560) (lf 140203773452463) (lf 138549069316126)) (node (lf 1035927981531652230) (lf 13893165199) (lf 8523833435) (lf 1035927981531652230)) (node (lf 106114751766697) (lf 68725987057741) (lf 3227941) (lf 106114751766697))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d0608982c905fd 0x95612a852b04b9 0x2ac0a482bb0479 0x1d0e10b825884bb) (w 0xb5c3a2c5790b55 0x14742d547478aa6 0x1ac433c45178a2e 0x159422483cc8a3b)) (q (w 0x1d2635d862c8cf3 0x1aba3a5c4290e8d 0x14cc248474d8d62 0x147c122474f8a56) (w 0x29c00447518b56 0xedc1dc80210ea7 0x1d5e29783b88eab 0xce23acc20d0489))) (q (q (w 0x1d6e1e783d10ad2 0x1ab43aec6bb0d71 0x8ec0cd82368ebf 0xf3c29483d48ec3) (w 0xf5621d8323079f 0x2c43b1c3130775 0x1d9e23084828ecb 0x1da635c86bb0d35)) (q (w 0x195a3b5c6b10c81 0x1aec338476d8d56 0x1a4c29146718d72 0x15742ba46938bde) (w 0x1a84313476f897a 0x1dce19580428ee3 0x1b3c36582670da1 0x19d633b86748eeb)))) (q (q (q (w 0xf4a33bc76b0c49 0x9cc36e47778652 0x1b423bcc6cb0da2 0xeda3bdc6cb04da) (w 0xcac1e7477d861a 0x1e0616585aa8eff 0x1cb23c1c6bb0c7d 0x1d2431f47858936)) (q (w 0x1e2629582368f0f 0x8b23c5c30d077d 0x144c113478d841a 0x15842ba4227845e) (w 0x17ac2fd422f89a6 0x1864337865c8f1f 0x96a3c8c1a9069e 0x86c11b479382de))) (q (q (w 0x2a400447958152 0x1e6619580088f2f 0x186e0d485e50c35 0x1e6e31286b10d39) (w 0x9623cec3a90771 0x1484238479f8ace 0x117433887468f43 0x17de34c85f68ce3)) (q (w 0xd523d1c41d0771 0x1e9e20787a58836 0x1ea61a2835f068d 0xf4a3d5c6b10c49) (w 0x29c1df47ad8656 0x125a3d7c30d0836 0x9523d8c1710ad6 0xba40d847b382d2))))) (q (q (q (q (w 0xc043c186b885d3 0x11ce23986d88d73 0x190c3c1c6a10d3d 0xc043dbc5730f6b) (w 0x19fe35d867e8f73 0x6a23ddc57f0b55 0x5cc0d146198c32 0xd8c1aa47bd8982)) (q (w 0xfd23e0c3e70f7f 0x3c206dc3b301b6 0x15b412d47c38806 0xcbc19287208f8b) (w 0x1f263c382fe8f8f 0x1d523e5c7710d65 0x1a8435947558f4e 0x1f3e3e5859a8f9b))) (q (q (w 0x2c43cb47d1844e 0x1f4e201859a8f2f 0xb041a480170475 0xc341df841906c2) (w 0xeac1d683550012 0xfa429b42c18a6a 0x241aa821b0fab 0xeec1dc8313061a)) (q (w 0xefa160c7970582 0x106c18687d7815a 0xeac1d683550012 0x106c3c547d98eaa) (w 0x1f761d583550fb7 0x166a3efc3290da9 0xfa420f47e187ee 0xeec1dc87550632)))) (q (q (q (w 0xeec3e083b88fc7 0xfbc2d8858c8f83 0x8c429b45b1835e 0x902118c5b10f82) (w 0x1e1e16487410f0e 0x9043f2c7490d59 0x15e4165853f0b36 0x16dc18d86e10db2)) (q (w 0x2405887e30776 0x2d43c386c9017e 0x1b1c3ad82a70806 0x1b7c1d487550462) (w 0x8fc17c845304ea 0xbfc22d859a8463 0x18b435d863f0d5a 0x15e416585530486))) (q (q (w 0x8c60c082308d77 0x154c2cd87e50485 0x1b823c3c5790596 0x1f9e16587e38b7a) (w 0x1ab42f7862d0492 0x1b1c15384030b36 0x16c41e880b50dbe 0x147c1d487550a6e)) (q (w 0x8c410585130a32 0x55411f817b03c6 0x1b3a118c1810082 0x1fae36687e984ca) (w 0x4d428684e10db1 0x117411381eb070a 0x190433986270606 0x1abc35985e70bd2)))))) (q (q (q (q (q (w 0x15dc2cd809d06aa 0x100c21087c107de 0x1b1c3ad8537023e 0x150415182510496) (w 0xea436f86cf0eaa 0x171402082310fd6 0xfbe16582428463 0x1d6a118c2310ae9)) (q (w 0x8ac05a809d0f82 0x17a43168627048e 0x166c35686b30bde 0x154c3638403055a) (w 0x1d542a08579041a 0x1b7c36686cf0dc2 0x9bc13485bf0b8e 0x8c41d485750da2))) (q (q (w 0x1b54197804102aa 0x1224246848b0fbe 0x1f2412142318aba 0x1f8c3adc5530596) (w 0x1b3408f82a1041a 0x5c413886c70d9e 0xea40aa86cb0eaa 0x15bc2ae85750ef2)) (q (w 0x122436a832f0082 0x1dac35742318462 0x190a3e4c2ff0ed7 0x1aea3efc60b0d42) (w 0x184235dc2a30a82 0x1aec36f47ed8d52 0x8342de85c50dc2 0x11ea3f7c1550d9e)))) (q (q (q (w 0xe6c1aa47f18622 0x7cc1d5850d0d8a 0x1b1c181875503d6 0x166c26a840308b6) (w 0x17a432086b30b32 0xe6e31286270bce 0x4c409a87f10db1 0x1b7c2bc839a8bd3)) (q (w 0xe6e2de85c50dc2 0x8a2313c3ab06a9 0x139431347f38736 0x161418884770a6e) (w 0x15042a186df0db2 0x241b287d689cb 0xeac1d685a306aa 0x1b1c2c28755083a))) (q (q (w 0xa4415182a10dbe 0x6a43f685f086cb 0x7b40f981f100ca 0x19042fd830301de) (w 0x1ad406785e70bd6 0xb0c2cd828f0d5e 0xbe406f8403023e 0x106c3eb406584f6)) (q (w 0x171436f80650d8e 0x14bc1d680090016 0x1961868357044a 0x3be04e839b044d) (w 0x17a418680650776 0x14da032c36509ca 0xd541d5827b8b16 0xd943f9851f00ca))))) (q (q (q (q (w 0x1b2c0d885e909ca 0x1fbc13581770496 0x15d4245848d0082 0x1b4c19284890aba) (w 0x3ba032c23107b2 0xfa436f83b90a82 0x17a41d585370b06 0x89c3e786de8587)) (q (w 0xedc04e83f70832 0x17a407743578776 0x18240f5818881df 0x11400b85e703a2) (w 0x166c15f83490d5e 0xfdc20d836906c2 0x1bc36f80ef077e 0xd5c1d680090b8a))) (q (q (w 0x89417c87f30a3e 0x11618685e9035a 0x1b7c36c84e708ed 0xc3402285410a86) (w 0x5ec12582c306aa 0x6ac2ba81550302 0xc341cc8348808b 0x88c04b87c080df)) (q (w 0x1b842c385370b6e 0x1d54363811f0eb6 0x83403783550756 0x1b2c0cc81710d9e) (w 0x15742ba8155008a 0xd52022c1ad044a 0x14bc1d585a309d2 0x1b7c3638755083a)))) (q (q (q (w 0x11414882a30542 0x1234244804100ca 0xf6436983250916 0x16e417a40458462) (w 0xbe415183650dbe 0x1b1c1d5875480cb 0xbfc037811f06aa 0x18b42f7863f00ca)) (q (w 0x156410682430332 0x9340f186cf04ea 0x5541128045058a 0x12242ae85750082) (w 0x8c41ec86d3064a 0x2bc3ee404585f2 0x6ac0d782c10eaa 0x1b3411f827102f6))) (q (q (w 0x10417c80450fd6 0x12242ae85750916 0x8c41ec86d3064a 0x1963e78228808b) (w 0x25e2a082ad0806 0x15e404b87d90d8d 0x1b8436f85e9041a 0x16fc2e386cd0d9e)) (q (w 0x1de4368826f04d2 0x15d43698325008a 0x15742b7823107b2 0x11624584890082) (w 0x1b22077c10d0d91 0x1db4345410d8236 0x6be27a8189869e 0x9d2111c1310315))))))) (q (q (q (q (q (q (w 0xb3c18042318ba2 0x1a84318424b8236 0x16ac121824d8d7e 0x185434c85da84df) (w 0x1a8430542bf8002 0xb0e10682288583 0xfd217ac2170471 0x90a1abc0d90822)) (q (w 0xe6e2a98365841a 0x26a1f4c5e50bc5 0x71c0d844898436 0x1d0c11c823705ce) (w 0x294004448b842e 0x85c11b84e58156 0xa9c36687eb0d8e 0x139e11f82910546))) (q (q (w 0xe6a274c1350315 0xb5c137439b8596 0x14be2bc85530852 0x166a2c2c4e108ed) (w 0x19dc17f45b98f92 0x5ea2e3c22b0b7f 0x6c20cbc1e1032e 0x1dac2cc45e38b12)) (q (w 0x17742ed80008bcb 0x177606b81088bb7 0x1a3a13dc3af04f5 0xd6c2cb45e98c36) (w 0x17be10b82348bd7 0x18ca2f8c5ed0c1d 0x5b40d845fb8bda 0x17b62f6862a8c13)))) (q (q (q (w 0x17ba15fc2bf0351 0x99417a460b8296 0x183e30a81a885eb 0x6c230ac659069d) (w 0xacc0d842af855e 0x3641fa42b38576 0x8da315c587088e 0x154c1f7462d838e)) (q (w 0x17be13285ee87df 0x16aa318c2650e85 0x175c00046338a3e 0x1a4430645d78bb2) (w 0x156416482488bb3 0x92428c82408c1b 0x13d416385e88483 0x9262d385ab03ba))) (q (q (w 0x17a604e83f70771 0x16e232cc31b08f5 0x15e43ad82cb0a26 0x1dae28f859a8eab) (w 0x189435787c18456 0xc6c1df45e78bce 0xeb410f85368c4b 0x29c06a809a8d5f)) (q (w 0x1f5e17585b68f9f 0x150435a86290f81 0x1ad606c80f88c53 0xf422dfc5bf0451) (w 0xa2c29b47c18752 0x1db4336428b851a 0xa1415e428d869e 0xaf62c487d6850b))))) (q (q (q (q (w 0xaba336c1f30605 0x10fc22f42af856a 0x1f5e18383be8edb 0x1cce02285cf0e65) (w 0x1cca3ecc3a90775 0xb3c2d547338b7a 0x148423747dd8862 0x34c3c847ed845a)) (q (w 0x1a8435f40d181a2 0x6ac0d682f681a7 0x12c42318494835b 0x1f3433d47ef8aba) (w 0x10ec1e647f38b32 0x3041d883d28feb 0x30400447f78ada 0xac415c81b08ff3))) (q (q (w 0xfc020825a8563 0x13bc27887908573 0x1ff61cf83488ff7 0x1d1a3ffc4630921) (w 0x1a8433d48018862 0x34e06986808cf7 0x15d2341c6910d05 0x1a7a401c55d0962)) (q (w 0x35c147469f8f9a 0x5400b823c81af 0x1f3601e817a851f 0x1252402c1e304a6) (w 0xfa40004807806e 0x3c403080d087d3 0xf3a030c11101da 0x5e412d40d1886e)))) (q (q (q (w 0x202e03b810a9013 0xbda045c0750115 0xbbc174480d8506 0x203e0a6823885d3) (w 0x85c3a181e304b5 0x204e23084849023 0x20363a188111019 0x191a316c62d0471)) (q (w 0x122c40646478c92 0x203610b82371022 0x54240ac5790b35 0x205e11c83bb0622) (w 0x20661cf84b9068d 0x206e01a803b0105 0xee2340c6a10d01 0xc3c23b481d882a))) (q (q (w 0x118c247481f89c2 0x17f632485fc9043 0x2062411c5790b51 0x15e43ee4825865a) (w 0x1f7416786b88fbb 0x6c0e481508d73 0x18c62b086308037 0x1e32413c55f0ae9)) (q (w 0x14c3de478d8a7a 0x20a62a385aa8f7b 0x8ba3c0c5530f01 0x2e4306422f84d6) (w 0x1f762a887dc8c1b 0x1ae2137c55304dd 0x204424546b98aa2 0x17862f080008917)))))) (q (q (q (q (q (w 0x6a2000c5df0001 0x184c0d445df8c22 0x6a630b81a88c23 0xa02309c6350501) (w 0x19541a742818c6e 0x18d632b834e8c2f 0xd3a31bc65b069d 0x197c1a746558cba)) (q (w 0xe9e33283a6869f 0x148a32bc6950a45 0x1ac430945238d2e 0x195e35886568c27) (w 0x148a2f9c6910be5 0x192414045238d42 0x177e35485de8503 0x184230bc6a90c2d))) (q (q (w 0x1aac31a46118d56 0x17fe34c85fe8c6b 0x1942302c6990c09 0x1a3400046498d32) (w 0x6a634681a88003 0x192a31bc68d0c6d 0x19bc329464b8cde 0x194e33786628ca3)) (q (w 0x178232dc66f0cd1 0x19bc32a45e18cde 0x188631e86208cab 0x11d231ec1350fd9) (w 0x1e84114465d826a 0xb3c3dc465f826a 0xa8415186ee8cc7 0x84410782be8ccb)))) (q (q (q (w 0x131418883488cd3 0x5c0a8466f873e 0x197a346c2390c5a 0x197e2a187ab0a3a) (w 0x1a4616480b90489 0x91234ac56b0929 0xb5c40086c30bf6 0x1a5e2a580b9041a)) (q (w 0x8342b9879b0455 0x1a86174879e8d33 0x1aa62b987b505fd 0x13441a346ab859e) (w 0x1edc3a046b1873e 0x1e6e0a182388e83 0x1b9615182a70dc9 0x1e7e29c853b0e6d))) (q (q (w 0x1e8637b82c90e09 0x118c27b81710921 0x96a3dac567098e 0x1ede2b680c91036) (w 0x165a3dcc01f0469 0x14743a6846f0a36 0x108c3dd47ed8a7e 0x20060ae88128f77)) (q (w 0xd5a06bc21901ad 0xd5e2c18445075e 0x20ae1d880bf0135 0x29605280d50436) (w 0x54206ac5d90d45 0xd9c03841518386 0x20b60ae84868bb3 0x1074417c0af0771))))) (q (q (q (q (w 0x19e61918678883b 0xd52418c4190ef9 0x147c1214833888a 0x19c02a808c906b) (w 0x22e028808a906f 0x20e603a80690105 0x1dfa41dc2d30b55 0x7418e477f818a)) (q (w 0x2bc07d83bd06ce 0x1eb606287ac86cf 0xa7441ec57d0b35 0x20fe2b285b6853b) (w 0x210605f80c50011 0x16a2421c0c90ff1 0x9e2422c1d503ae 0x211e11e823b042e))) (q (q (w 0x7540e988351089 0x7dc2ef861c83a7 0x15a419483cc906b 0x212e29084869093) (w 0x20f2426c1d50485 0xbc243484f852e 0x1184236402f805a 0xd641ae847490a3)) (q (w 0x2156230802e90a7 0x20ba42bc2c705fd 0x11a434948598752 0x8c00444698b22) (w 0x35606a81908b23 0x216e2b284f7092d 0x16aa42ec0c704bd 0x16042d4485f884e)))) (q (q (q (w 0xeec1b1841e90c3 0x1a0e34186a290c7 0x1a8e03c83970111 0x219632a868709b9) (w 0x215a347c68f09e9 0x7c430c4857852e 0x5dc248486783da 0x153c27a486989f6)) (q (w 0xb72435c5ab0b5a 0x14c424742dd8c76 0x12e419484f707ae 0xc043ef818e8c77) (w 0x21b629685b68fbf 0x216c31d848f100a 0x18ee194856909ee 0x86c054862d102d))) (q (q (w 0x3241e948058eca 0xbfa40bc56d0656 0x1604435485b8c8e 0x18d43c8868b058e) (w 0x21ae32182fe8d17 0x16b62d785150b59 0x1d74122851f0f01 0x155c40045af8e92)) (q (w 0x21c63ae85aa90df 0x121a31dc4b90c75 0x118424f880106e6 0x21221b9c15d0aae) (w 0xca41a348018752 0x2d418f83ce9093 0x21d625c884890e7 0xee41dd83630639)))))))) (q (q (q (q (q (q (q (w 0x21e600280a910ef 0xe5c20f81230109 0x205243dc35300f2 0x21f616587c98f92) (w 0x1efe1dc87bf0775 0x16e620182a70b71 0x19522f2c5e505fd 0x185243fc4270846)) (q (w 0x125a211c4270846 0x16a23e3c4f90f8e 0x13b42d648818aa6 0xf5c29884949107) (w 0x2216191835487af 0x3d2416c5571059 0x91207ac23b0036 0x16ba443c63f0e92))) (q (q (w 0xea43b245af8aa6 0xc8c22583cc9113 0xfc418688849117 0x26c1dd87c107a6) (w 0xea410d80a9017e 0x223e0288346911b 0x157c44688890011 0x16be16585ae911b)) (q (w 0x125424781e702f5 0x1441d0834682f7 0x224605483ba83cf 0xd023dcc7b9046d) (w 0xec400448938066 0x225e2bc85a6912b 0x157c1d487ad1119 0x2bc1598236911b)))) (q (q (q (w 0x6c29a823a9133 0xc2426b846c8037 0xc419043098a7e 0x226e0b0824688db) (w 0x124244ec4430799 0x156c2d2848f0e66 0x1cce15185988ab7 0x16362d982890b19)) (q (w 0x20221c3c38708b9 0xd440345b38ad6 0x5d60ba8254900f 0x2026271814b08f1) (w 0x227e24780450921 0x11da450c46308f1 0x1d12451c4b108c6 0xea41e948a58aa2))) (q (q (w 0x12c4231889e914f 0x133441348a98aba 0x22b6194833e9157 0xeda457c3a9076d) (w 0x34c2d448b18622 0x182e15d860a9167 0xee245ac0c9114d 0x41245bc3b70042)) (q (w 0x10a436185fd05ae 0xc4c1df41058e96 0xc9424748b9815a 0x22ee1538814891f) (w 0x15ca45ec56907a5 0x72c0a748bf8d3a 0x1dde2b487769183 0x1fc2461c3110775))))) (q (q (q (q (w 0x17b433e48c588c6 0xf441bd83d28cfb 0xee41b183ba918f 0x218e43183b89193) (w 0xc02443c88705fd 0x13b424148cb83e6 0x233e2bc8780919b 0x23461e6803f07a1)) (q (w 0xcc60628331079d 0x234e164811b0601 0x23562af83a911a1 0xf3c1bb83af06a9) (w 0x157c1a387a907a6 0xf4a01ac035007a 0x13dc2ad4377807a 0x235e21288ce8ab7))) (q (q (w 0x236610685410455 0x1f6246dc2a10455 0xea441848dd8622 0x23861c7834891bf) (w 0xfae1f983eb0771 0xee21f9c43f0efd 0xea43bb48e3875a 0x239e1d688c291cb)) (q (w 0xbf2474c44108bd 0xca424b48eb8596 0xb2c12248ed8ad2 0x23c625f857491df) (w 0x157c0bd80350929 0x91201ac4bd0652 0xc4419f417b816a 0x23ce191838f098a)))) (q (q (q (w 0x19e247ac325068d 0xb1412f46798752 0x23e61d783d091ef 0x11da47dc53108ed) (w 0x2306298847b1182 0x11f247ec1710341 0x15b412f48ff89c6 0x240e0b8825a9203)) (q (w 0x117a482c4cf0ae9 0x138c23c49078842 0x242e13182369213 0x178c15982eb01ad) (w 0x35e10181fd0362 0xf3c1e883351129 0xf8c1a745e38ad2 0x158c24b489586ba))) (q (q (w 0x8c0a7490d89ee 0x121c0ed8162921f 0x19a411544878906 0x15941d7889c8cd3) (w 0x15e415687d2913b 0x2446155859a8fa7 0x167a3bec4130ef9 0x1eac1558229037e)) (q (w 0x157c3e049138e9a 0x1e6e058879a922b 0x1aa23c9c0c90f25 0x1e6a48bc2a70226) (w 0xbfa3cdc263042e 0x5dc3ff49198226 0x18de31b83a68fff 0x169a48dc24d0b51)))))) (q (q (q (q (q (w 0x201248ec579084a 0x12dc2ba4805875a 0x9ac2ba491f8aba 0x2743eb49218ac2) (w 0x248e16782fe8faf 0x156a3ffc56b0ffd 0xea440e455b896e 0x227e2ae889e903b)) (q (w 0x1e4a45ac56d1169 0x156434847938ada 0x19762a1865c8ab3 0x1a62348c5410fa5) (w 0x47c2dc46998a9a 0x74e2a981d28b73 0x1d02355c5470d55 0x150c31e47418a9a))) (q (q (w 0x198e2a386628c7b 0x21ea234c59308d1 0x149c24b459386a2 0x127c43744938926) (w 0x1f4e1d68878892f 0x1a62437c5511239 0x12a439a46998a7a 0x150c23847358946)) (q (w 0xafa43cc461026a 0x75413e808f005e 0x91c0c5822d0452 0x17ec2f885ed06ca) (w 0x9f60ae8557041a 0x9f40c581b70451 0x57410685f10bda 0x9f4006822c84fb)))) (q (q (q (w 0xc2a006c20d0bda 0x4e4116427d86b6 0x21ee3cb83b886b7 0x1aea27fc4ff0b6d) (w 0x147431e46bb841a 0xe9e1f283a68c7b 0x2ea485c2171215 0x24761228243005a)) (q (w 0x24960198037079d 0x1d1c3b4c7690ae5 0x10ac2d347478a8e 0x10bc3c8457f8afe) (w 0x14c41de49278856 0x18ce28c86329253 0x171a495c4c91241 0x16ac28886330236))) (q (q (w 0x592496c2cf0852 0x76c24085e10c0e 0x16bc1cd808f016e 0x1c3205bc7490852) (w 0x1fda240c70b0936 0x241aa86db065e 0x1b64189840d0936 0x205c46183bb0772)) (q (w 0x1b5436983a91062 0x1b7c418c3df0d9e 0x1b742b983db016e 0x16ac28887450b5a) (w 0x440c0809d0852 0xbfc32187830c7e 0x2de08d82cf125a 0x144405b87710451))))) (q (q (q (q (w 0xb3c21486330b56 0x2de167811b10d6 0xf4c1bd83e708a1 0x1ca4462872a8ee3) (w 0x230c39b47218e42 0x1c841d488310e4a 0x1264251818506ca 0x4c42b983db07be)) (q (w 0x1d1436586dd026a 0xb3c21485ab0a22 0x1e0c31f8749013a 0x19043d582290c86) (w 0x18cc08d80b705fe 0xb3c21485ab0a22 0x171436f40b7925a 0xb3c2148745030b))) (q (q (w 0x12d424840b7816e 0x1b3a390c46302e2 0x2412394c4bf1242 0x1b74394870d04d6) (w 0x15142a785470aa6 0x944249472b816e 0x12f43b788e50652 0x1b2c09a86d89063)) (q (w 0x1cac2df86db1152 0x143c2a785470dba 0x16b431984ed016e 0x2de08d8429059e) (w 0x2dc287c85b0d85 0x143205bc11b059e 0x18020e1c1cb0386 0x58a0e5c13b0bc2)))) (q (q (q (w 0x125a0b1c60f0c0a 0x246c1b244978d06 0x18060af84f105aa 0xec42b680c107a1) (w 0x1cae09a822c8d07 0x1ef40d180570011 0x199c20347bd8982 0x440e546178c2e)) (q (w 0x13d20e5c2290456 0x15ac48144f583ae 0x1c862b587208ccf 0x1fea42dc4af0921) (w 0x21ae2d48745085a 0x1a3a462c5790b2d 0x243c23b468f8c36 0xe9432b490388f2))) (q (q (w 0x8404a8008874b 0x1d7431982428043 0x195e353869b0bf6 0x1054482c3a9116d) (w 0x246e10b8256921f 0x11ba1e2c3c50481 0x21620dec1bd0382 0x19dc17e41c1882e)) (q (w 0x57442583ee8cef 0x19fc35385fb0a9e 0x14ec2b9484b8d36 0x144c288826e9243) (w 0x1084137c6570ae6 0x195c2fd83c48a27 0xb2c2a786a71096 0x1041bb43c582ba))))))) (q (q (q (q (q (q (w 0xdde2bc85988083 0x8a2496c3f90ff5 0x8a2497c1350a86 0x13bc2d34931841e) (w 0x105c3b64427884e 0x1a162ef86848edb 0xeb410f80bd0f9d 0x183c0ad85da8f9f)) (q (w 0x24ce0ae824082b7 0x15f62be829b0b31 0x14e42a387690e89 0x5943088602926b) (w 0xb34163861882cb 0x18960568624926f 0xd9249cc51b0909 0x12120c1c2fd0306))) (q (q (w 0x17e249dc1d903ba 0x2482000c91d0002 0x340c645f98a9a 0x232a006c13508c2) (w 0x13642cc491d8242 0x4d41508226927b 0xa7c09b8226927f 0x24f6152893c9283)) (q (w 0x250e25c839f067d 0x124a4a2c4b9067d 0x5e424a48839106 0xb7c17081b0928f) (w 0x20ea4a4c25905bf 0x6ec0c8483b8b02 0x10e03a80429297 0x24c203ac56704bd)))) (q (q (q (w 0x39403f49318536 0x13dc42d407f81d2 0x11da074c56308c6 0x39417f485b895e) (w 0x118c42d40eb81d6 0x253613086ce90b7 0x24324a7c0c304a9 0x504484490d8976)) (q (w 0x50447f4951898e 0x118423748ff898e 0x255617981b092a7 0xbf24abc51f0451) (w 0x72e11481cb036a 0x11c24abc9570b35 0xbcc27f447188c2 0x13440d142f38ac6))) (q (q (w 0xb9c0d844ff8412 0x139436342e785da 0x199e10b866689cb 0x8a24acc16f129d) (w 0x13d417e495b837e 0x17740d844f58b52 0x211417e45dd85ce 0x18b44a4880c92bb)) (q (w 0x16427f495f842e 0x258627d849089ff 0xc12027c04f1071 0x1574478412b8256) (w 0x13e100804e9073 0x806270830f08f9 0x18260d8860912c1 0x72a478c2cd12b9))))) (q (q (q (q (w 0x11ea0e5c6470bda 0x22cc409495d8a4e 0xae615c80089027 0x15d20bfc1e102fd) (w 0x1a1426e44c98992 0x20543af88d68d0b 0x22ce06c80f68ebf 0x23ba15fc161057d)) (q (w 0x25840d848ef841a 0x97c299821d12c7 0xd524b2c56b05ce 0x13b444f496786d6) (w 0x25ae27c849292d3 0xc5618a814d08f5 0x1824b6c4a90db1 0x25aa030c0f100c6))) (q (q (w 0x13e424740f1864a 0x254e24f8952891f 0x10462c184110b45 0x16ac2d382c70ff5) (w 0xbae17589548b47 0x8a22d5c4af1141 0x742ec48a18266 0x199e13186668bb3)) (q (w 0x3c2100c4c50401 0x127c43c40f18972 0x15fe2a8857e90f3 0x23124aac547112d) (w 0x49c3b648c58a72 0x23be2a988ee8edb 0x123a434c56b10d1 0x1504488448f8972)))) (q (q (q (w 0xd6e2a1835a9223 0x109a1ebc56907ad 0x150439944278a9e 0x244e2a089128e67) (w 0x195a300c5530c01 0x14f43a346578aa6 0x168e2a785a28e8f 0x1772027c123009d)) (q (w 0x422405c2e71016 0x47c363496b81b2 0x1b2c25186da92df 0x25b64b686ca92e3) (w 0x1cfa1c6c38d11d1 0x1cba39cc7390936 0x126c36d47858f0a 0x4e433448e98db2))) (q (q (w 0x25ce2a18941044e 0x59a31ec7ab0c79 0x171436e402b8056 0xe561ca845e92eb) (w 0x25de05383ad0f45 0xcb406180510085 0x7c1df404382f2 0x25ee18d865912f3)) (q (w 0x42a4bec3db12e9 0x12cc3f8497f80f2 0x172436b44b388c6 0xb724bec97d1303) (w 0x51c32c42dd8352 0x4fc47e498388c6 0x2f4004824f05ce 0xaa430c48fd8186)))))) (q (q (q (q (q (w 0xf7436949858532 0x2626107822a930f 0x1caa4c5c3db0dad 0xf6c4c0472b8a86) (w 0x26361ec86d29303 0x2218bc31706a9 0xee41968313075a 0x263e25e83470692)) (q (w 0x14c41d688070011 0x263c1dc83bf0032 0x212403c55d097a 0x21618e801d0032) (w 0x28e2eb85f50145 0x4c409a84b30db1 0x100620087908baf 0xd7e1af837906a9))) (q (q (w 0xde632f87d7044d 0x261404f80a10bc1 0x197e33b892e8beb 0x230a33bc20d125d) (w 0x137c18884c511f6 0xd6e050835a8faf 0x23ee20683ab076d 0x19724c2c09d0f45)) (q (w 0x19f4113465d860e 0x103420c83548cfb 0x263e04980b28833 0x362f8815d0019) (w 0x62a4c8c0af0d8d 0x264e0c8802b8056 0x6e1b3801b01f5 0x39e07380e5044d)))) (q (q (q (w 0x23d21b3c0110145 0xc441a143918722 0xf142b944cb8996 0x18ae1d5862a91eb) (w 0x26561a48037067d 0x24624cbc0c304bd 0xe641aa49198542 0x66c1a44999871e)) (q (w 0x265e0bc89969337 0x5c4131856b1235 0x267604780a29237 0xf3234fc69f0ae5) (w 0x13e4410499f8752 0x268606387c09043 0xd441cc85010385 0x55c0ad45018356))) (q (q (w 0x268e26a873282b7 0x176c30a83fd0145 0x10e4204845e8147 0xe5622083948bb7) (w 0x154c16a815f1025 0x110615086aa85ab 0xf3230ac2670f65 0x32a355c43b0646)) (q (w 0x14442cf47b38006 0xfb422845118b3a 0x18aa1f6c3cf07a6 0xaac4504451881e) (w 0x167e29a88c88b3b 0x26a315c3f9069d 0x204e1d8821f0182 0x14d629585350799))))) (q (q (q (q (w 0x2da438c8710c7d 0xa8c05b48a18542 0x33604980cc934b 0x11f24d3c421112d) (w 0x8ac098851f1346 0x183a4d1c2a3044e 0x16aa4d4c3210c92 0x1da42d449ab89be)) (q (w 0x1da629c85790a8e 0x10d24d6c35d0c2d 0x1e42146c4ef051a 0x11b4241443586e2) (w 0x31c405446d890a 0x83415188869017 0x26c621d88d0935f 0x1ae24d9c43711a1))) (q (q (w 0x14c444f46b9822e 0x12dc40383b90a0e 0x255e3a68956936b 0x1eac3a6876b125d) (w 0x19b6090866c8ed7 0x20824abc7ab12ad 0x8c4bc49b7865e 0x230c18888c092f3)) (q (w 0x26ee22288f89373 0x16fe2a082a30b7d 0xeea4dec9990691 0x26fe1d48023003e) (w 0x27064a4821d0361 0x1fd62b4832f0fe9 0x270e1d484090771 0x23604381070119)))) (q (q (q (w 0xd0a083c3ad1121 0x17621a1c32d00a2 0x3542b941c98392 0x3dc14280fa81ab) (w 0xa9c08e8302850b 0x224621b88f88bb3 0x1a742f6874d1345 0x111418b49a38d4e)) (q (w 0x271e20783b8938b 0xee24e4c41708bd 0x16a24e5c3ad0152 0x1d7405188cf06ea) (w 0x18fc008809f005a 0x16fc2e38887080a 0x8343ad887d05fe 0x150416585530af2))) (q (q (w 0x45c465475b854e 0x221e12783d090fb 0x107a3bec3a90ef9 0x1f22465c35106a6) (w 0x22141e947c9859e 0x237c3e08445139b 0x18fa4e7c0c70752 0x21042f149d18b5e)) (q (w 0x210600180b28bc7 0x22d24d0c56d1341 0x15a44db49d3866a 0xc5c270885a936f) (w 0x14e4372874090b7 0x19c621486708dcb 0x267a440c2cb1101 0xb2449949d58abe))))))))) (q (q (q (q (q (q (q (q (w 0x151c34f88149267 0xbc44d49d78a72 0x226e25789b6805f 0x1c2405c1231015) (w 0x24431b4071839a 0xcd445e41cd87ca 0x18de16586a887cb 0x15b410f80c104b5)) (q (w 0x14c19384ca917b 0x26de05687528997 0x235448a80930011 0x2106003884093b3) (w 0x861db802107e9 0x20aa459c40f1165 0xe7404440dd81ba 0xdde29c83768113))) (q (q (w 0xea445b89d90f39 0x4b6096845e9057 0x23924edc2cb1239 0x19524eec3131086) (w 0x166c217893706ba 0x15fc44b85a90b32 0x188c2f6875d0d6e 0xc2a2bfc5790aa2)) (q (w 0xcb44a3400f801e 0xecc3ea49df8ad6 0x8dc12884888767 0x7a412f4489842e) (w 0x1f562b581770ffe 0x3041aa881f066d 0x1a54248825f06fa 0x14dc144858b000e)))) (q (q (q (w 0x15ac2318217075a 0xdf4054848886fb 0xeb429b828b050e 0xa1e10b84630ad6) (w 0x118c0bb88090361 0x8cc4844177850e 0x24c3ea825b0362 0x118c0bb8287042e)) (q (w 0x73c11d437d8ad6 0xdf44b1814b08f2 0x118c2b5828702ee 0x16141aa414b842e) (w 0xa2429b83ab062e 0x123419b803f04be 0x21a440481b1042e 0xfe27c856b08c6))) (q (q (w 0x11da0bbc6590011 0x5e40bb85910a06 0x52c231803f092a 0x5340bb403f8ad6) (w 0x12440bc814d8012 0x5de2b5814b08c6 0xfc4ef83150011 0xfe0a5846302ee)) (q (w 0x52e231814b0299 0x5362b58335128d 0xfe231803f0296 0xfa012c0ab0049) (w 0x15ac4cb403f895e 0x5de06485b28297 0x85c31686a11019 0x73e3a687e082f3))))) (q (q (q (q (w 0x2102143c31708ed 0xeac1dd83b7081e 0x75c1ae81ae8513 0x2054399837507c6) (w 0x1adc41485a905fa 0x1eac2f6875d0c82 0x15e429c85470c46 0xf8c0d743378546)) (q (w 0x20a42d481d706ea 0x1a9c323854705fa 0x1ccc1ae869b0eba 0x14e415188150af2) (w 0x26d21bec69d0e9a 0x255c11383f7013a 0x1d1436186bd0bda 0x15442e786d7084a))) (q (q (w 0x14c41dd44898a82 0x12560f985d8891b 0x166427a835d0311 0x15e42a3853913ae) (w 0x191c2bc859b07c6 0x1d7434e874d0d4e 0x14e42a385730d36 0x6263b4893506ea)) (q (w 0x15dc28d88cd0b6d 0xbf40dd859889eb 0x77444b4585854a 0x104c1aa41dd914a) (w 0x260a32cc4090b67 0x10fc4d044b5896a 0xb8617086148d2b 0x20822bec5410af9)))) (q (q (q (w 0xebc4d94615895e 0x1a862b6885c875f 0x255a2cec5410b39 0x14fc3b547d58a82) (w 0xbe2ab802e8ed7 0x6a006c49f0019 0x444030401b815e 0x1cf424d873680c3)) (q (w 0xe4e1c983828223 0xaac1bb81bf0585 0x1d3435385ed0a72 0xf8c2cd47378d3a) (w 0x2744491457b8af6 0x98416f82568fc3 0x1ffe426818a84c3 0x241aa83330c29))) (q (q (w 0xeec08383690756 0x29c4714333877e 0xdbc1b689548c2b 0x8744a881b086db) (w 0x105c45c436f8a66 0x207e18d87d8901b 0x102e06c840b07e9 0x20861d584091161)) (q (w 0x60e2fd86470305 0x1f7a426c1470349 0x9942ba47df83e6 0xb0c2fa878c90bb) (w 0xf7c39245f58a7a 0x21a64cc83408e4b 0x1d423e2c2170f89 0x6f41bb475185ae)))))) (q (q (q (q (q (w 0x6f63a6851d09b2 0x26da458c42503b9 0xd0e3ed830d0686 0x22b2196c32d111d) (w 0xc641df44bd897a 0x1b0c32389da8633 0x230400b87f0911f 0x223c46b47f18a62)) (q (w 0x22b649385a2911f 0xb86170836f04b1 0x9021b7c0571099 0x574251884b10e6) (w 0x212e35385fb0596 0x118c2c589510c11 0x4b620b812c909b 0x1ffa04bc579012d))) (q (q (w 0x1ffe0ab85fb0be2 0x120a157c2af0d99 0xd642f5437186e2 0x17ae4c086de86b3) (w 0xebe1d789b106a9 0x12be23184af1011 0x160410982d10c25 0x160620786b485a3)) (q (w 0x60e2f681830585 0x20b2069c0d31059 0x2b43b146139352 0x102e21c840a815b) (w 0x161c22180db0f31 0x165432e83be81b7 0x76415f443987ee 0x8342a68759048e)))) (q (q (q (w 0x159422188f8848f 0x1976209878a857f 0xe92193c327067d 0x1a7c1bb43a58422) (w 0x1ad61b484ea8d3f 0xe0a3c5c43b133d 0x1e2a1c1c3230876 0xc944a1478b8646)) (q (w 0x6ae0d584ea90e7 0x2212275c4ed0ed1 0x15b406087f71122 0xddc0df8226919b) (w 0x25e400441bf8556 0x170c37048e39396 0x248e00a80089213 0x1b52393c9810e4d))) (q (q (w 0x15b44e7494387b6 0x24b61ff892c928f 0xb6e308863905b5 0x1c1a31cc46312a1) (w 0x188c19a875d10de 0x82c11082290012 0x21341d587ef0a6e 0xa1c25a8131032a)) (q (w 0x13b428184f908f2 0x1c242a082a3113e 0x173c30487130e22 0x1c0c31c85bd0b8a) (w 0x157413882730d9a 0x88640184b108c6 0x88611082311005 0xc5411983331145))))) (q (q (q (q (w 0x118c2ae84b30622 0x882118c8030962 0x269a110c8030fd2 0x1b5411485e30a32) (w 0x1af435b886f0bda 0xa8c2a087d5102a 0x89a139c9a50d92 0x53404e86d50afe)) (q (w 0x1f3c1d585910772 0xfdc20186c7050e 0x1b844d286c904e6 0xfc36682a30a82) (w 0x118c23c80230262 0x140c23b89030366 0x156c27c86df1256 0x118c44f84ed007e))) (q (q (w 0x1b4411085c50962 0x9441e940238ba2 0x946223896a8443 0x8c139c5cf0dad) (w 0x7140e3819c8047 0x18f404e8438838b 0x71e09a851d0fda 0x1b42143c0c507c9)) (q (w 0xa9430d426984d2 0x4d43d583788667 0xcd41fb876a866b 0xde63b586bc866b) (w 0x1721e9c5310eed 0x1b41ce808d002a 0x20c428384bc80bb 0x2174366406d93ba)))) (q (q (q (w 0xf9615980fa811b 0xde20d5c1ab0a19 0x1b54134886f0546 0x8821bcc6cb0db2) (w 0x1b3c139855d008a 0x8863d388b6808b 0xcbe27c832f0925 0x22e4298848f0f4d)) (q (w 0x9a448f40ad815a 0x80c02e42698d9e 0x24541aa87bf0d8a 0x31c4dd89650cda) (w 0x269419a86c90c82 0x139c02287eb065e 0x12ac4e988270752 0x8c2ae86d90d96))) (q (q (w 0x9a43678273096e 0x1b7c39486d50da6 0x1b4c13983d90b8a 0x12dc2ae885c808b) (w 0x1b4367405d8d9e 0x10e602286d500db 0x10c3e780ad0011 0x19b434886c50d8e)) (q (w 0x1eac2f686410d6e 0x1142ba826b0d96 0x269436482a30aba 0x1b3413485c50dbe) (w 0x1b3c25b827300ba 0x14c44b483788087 0x8c1df83bb07ee 0x89c04e806d04e6))))))) (q (q (q (q (q (q (w 0x171436f82a30086 0x9ac36585d704d2 0x12dc2ae80450aea 0x1b602e86cd0d9e) (w 0x1f3c04d83eb10c5 0xc4c00483ad017a 0x274105814b00da 0xb140218227125e)) (q (w 0x269415184890d92 0x1b7c36c86cb0bae 0x1b342ba826b0872 0x12dc011855d00ba) (w 0x1714367827308a6 0x16f4370804504d2 0x10e11088768047 0x1161aa87a70631))) (q (q (w 0xd1a02ec2a311b1 0x1b61a2849306be 0x1d3417f845b1029 0x235c36186bd0c8e) (w 0x8c2de86e10596 0x9c436682a30a82 0x26e0c0856f0ef2 0x2422287a50c29)) (q (w 0xa1c19782210bc6 0x16e436481550d8e 0x15e416580b70d76 0x1b541d485bd0dc2) (w 0x8c2a082a30136 0x6042b78779097e 0x9cc0c282710d9a 0x5541eb409b9072)))) (q (q (q (w 0x2b6477839b016a 0x1372110c375035d 0x1a1c0d381ed0cbe 0xd741ba8655035e) (w 0x1ccc46785a907c6 0x60c35b86c3102a 0xa8c10685530af2 0x26441dc41838a82)) (q (w 0x1b541d483f70806 0x9a62e886d0835f 0x123218cc3ab138d 0xe5c03c889f010a) (w 0x160420d835509f2 0x12dc04d80af0036 0x484362810d12de 0x201a042c26904e6))) (q (q (w 0x1d34057859707ee 0x1b1435e86c70742 0x223c46b82750b72 0x1b843b782cb0af2) (w 0xbe41ec85bd0da6 0x8fc13486cb04e6 0x14fc36a809b0046 0x554078835486bf)) (q (w 0x1b2430687db0632 0x48c2fd86d3015e 0x1b0c1ec86cd0d8e 0x235c0c185b90d8a) (w 0x1b841658579111e 0x1b2c139847f0b7a 0xde604d802304d2 0xa4406780af01e9))))) (q (q (q (q (w 0x156417f81050416 0x1b1c364810d0172 0x191c16585790b72 0x2e646b86c30bf6) (w 0xe2c369834312cd 0x160422e83d9070a 0x219c14885950ca6 0x109418082ff10ae)) (q (w 0x3d636680af0d8a 0x13e407881970a19 0xe843ed832d06aa 0x8fc04285810ede) (w 0x21605784b70046 0xc741aa80671165 0x24a41cb83a1073a 0x7f41fb889f0a1a))) (q (q (w 0xa44159875f09f6 0x12dc05780f5010a 0x16e4363888f0d8a 0x19d436186470af2) (w 0x1b3405c88d70d82 0x11fc36582cb0306 0x9cc13484d506f2 0x135c3f180230136)) (q (w 0x1b54233853f06be 0x9cc118898c810b 0x1b8416581830d9a 0x21436c84630ab6) (w 0x8c23f86cb0daa 0x8a042c2690136 0xd205cc2690fce 0xd6011823f07a6)))) (q (q (q (w 0xa436984ab031d 0x85405a80bb006a 0x108c12182410bee 0x1a3c26b81ed02ae) (w 0x16a442f8597127a 0x154c2bc874b0e8a 0x1b2c05c802308fe 0x18fc3ae87490136)) (q (w 0x1d3442786430582 0x6bc134853f0c82 0xa613980850782 0x1040cb81ab0f99) (w 0x13e41978397118e 0x2bc464831906aa 0x16e448e86c70d8a 0xea437085790052))) (q (q (w 0x157436585bd0aea 0x163c011809b047e 0x12dc042826904e6 0xa629f84670172) (w 0x1b3423f81830d95 0x26c13480b90052 0xa62de86e10046 0x86413d885b06a9)) (q (w 0x1b3440484fb0362 0x60c23188a91136 0x157423f86cb0db2 0x9a413980230136) (w 0xa405c84b7010a 0x232a011c1850fc6 0xf403640298b8a 0xfe42cd40358066)))))) (q (q (q (q (q (w 0xaac4ad8598807b 0x9c436640418a82 0x2054072822a80db 0xa9c2a0820d0eb6) (w 0x1b4c11786ce810b 0xec405f83d08137 0x2ee08c845c8173 0xe64187899b0401)) (q (w 0x103401083b881eb 0xadc36641058b06 0x63e18b83b68307 0x1b320cbc55f0f15) (w 0x113c4bf41ab8f72 0x7f625c88ec835f 0xf3a10ac77b0d99 0x704366422f817e))) (q (q (w 0x8c605786cc8383 0x1b32138c5410bcd 0x86c36642b78c62 0x2be05783e48437) (w 0x16e408f851f0b8d 0x1b32160c5410542 0x52436642bb8576 0x4f609e86cc8293)) (q (w 0x1b3211ac2350d99 0x97436642398472 0xc763a186cc84bb 0x1b3211bc2370d99) (w 0xad4366426584ca 0x8ee11d86cc856b 0x2ca11ec23d0d99 0x2ac36640b3844a)))) (q (q (q (w 0x2a605486cc8157 0x1b32058c0b10d99 0x9b436642338466 0x50e0a186cc84db) (w 0x1b32196c7610d99 0x85c366426384c6 0x86610c86cc842f 0x9d20a2c1450d99)) (q (w 0x89413b4275844a 0x53e112814e84ef 0x1b320a9c22502a5 0x122c366432f8bde) (w 0xace15986cc8687 0x1b3217ac2f50d99 0x18b4366428f851e 0xde640886cc86bf))) (q (q (w 0x1b321c5c80f0d99 0x2943664397883a 0xe7634686cc814b 0x1b321d8c8470d99) (w 0x201436643d38fa6 0xf963b286cc87af 0x1b321f5c8990d99 0x2164366441d8f2e)) (q (w 0x10e644686cc8847 0x2302223c60b0d99 0x2224366444f844a 0x35e06b86cc88f3) (w 0x1b32244c87b0d99 0x1e6c366448b9216 0x124e4af86cc891b 0x1b32255c94d0d99))))) (q (q (q (q (w 0x199c36644b189ca 0x12d63c486cc8967 0x1b3218ac3150d99 0x6c36644b79236) (w 0x12f6112898e8037 0xa1225fc9cb0d99 0x41c3664285844a 0x13963ca86cc820f)) (q (w 0x1b3201fc03f0d99 0x94366417982f2 0xa261128288804b 0x1b92273c2251081) (w 0x98436644fb844a 0x140e3e286cc84c3 0x1b3228cc2250fe1 0x8944dc455991c6))) (q (q (w 0x12be25786cc844b 0x1b322adc82f0d99 0x4cc11340af815e 0x110629e84408abb) (w 0x15fe2c482190a6d 0x24e20c7c3a9031d 0xa5c19945838a2a 0x162645c87528667)) (q (w 0x16fa2e3c15d0ea9 0xb2c10685e508d6 0x1c6c15185790a7e 0x29c4e145bf8936) (w 0x16fc38c875b0dda 0x1ce42e9810f0222 0x12fc2e0845f020a 0x22140048409086e)))) (q (q (q (w 0xd1c240830d0656 0xea433788490ffa 0x2332082c39f0932 0x241400441118efa) (w 0x4441d488170903 0x16fe44988a68223 0x12f41ea802106a9 0x1df41d48525116e)) (q (w 0x1c40e482348043 0xe413c850b010e 0x14ac1e786b103ce 0xe7c1d7832b124a) (w 0x22444e640718ba6 0xd52043c3af0196 0x34619583d501a2 0x117c2e98071025d))) (q (q (w 0x22dc3be8111073e 0x3441e583a9076e 0x157c45b80b30012 0x1df408883a9010e) (w 0x10dc01088f880e3 0x12fc04983d506aa 0x1202010c77d000e 0x86010807107e6)) (q (w 0x14141fa839306a9 0xe7c22f834701e6 0x3441e580330072 0x843be83a90656) (w 0x29c45c80090a4a 0xe7c3b640718042 0x840538071010e 0xee43be81110752)))))))) (q (q (q (q (q (q (q (w 0x1f942cd40218752 0xb5c15685790eb2 0x14f436486c70dc2 0x1c636e86cf0dbe) (w 0x1b72043c57910d5 0x104c2048355032e 0x275c36f40d18042 0x1d0438f40f391d2)) (q (w 0x3cc39c87010de2 0x1ac419682910ba6 0x1c4068879f0a6a 0x2d405f86ab0a8a) (w 0x19e421d83a90fea 0xfdc20b8885032e 0xd541ea809311ba 0x105420988cd0812))) (q (q (w 0x174c13c40d18042 0x151403880d107ae 0xea405a80bf0d56 0x105c46681970cf2) (w 0x10241aa83d507ee 0x1b3c01084150826 0x1c60108413119a 0xed41a089251245)) (q (w 0xe0c16b84ea81a3 0xcc01c86fd020a 0xeec189800907e6 0x1cec39f870d01a2) (w 0x1c401084150e7a 0xf5433c85cf073e 0x15b4191843b0fea 0x1bca082c3a90d56)))) (q (q (q (w 0x1da416b8573092e 0x1b3c37086df0f3e 0xd1c24c86dd0db2 0x105406580330d62) (w 0x173c1cf80710042 0xc8c1ea88f30cf2 0xea4355856d0a8a 0x1d8c00440cb820a)) (q (w 0x34619183a901a2 0x1c401080cb07e6 0x342065c43b073e 0x32c27683930072) (w 0xf541cf80710042 0x8432c83230876 0x24d41fe828c8043 0x275a01cc9d70ed2))) (q (q (w 0xe61538039080a 0x23f400481c5051d 0x12dc05e80c305ce 0x1c60b882630966) (w 0x15e43a28585124d 0x62c0dd83768197 0x1ec2068c1330556 0x8e2082c3290982)) (q (w 0x4cc4a541118a56 0x13842628476825f 0xd7426e4133861e 0xa8c2a0859b0e66) (w 0x7160ae86ba832f 0x26f20e4c1150ce1 0xd8420f41e7898a 0xab42018270846b))))) (q (q (q (q (w 0xa3e1fd8400851b 0x1b82187c9430dad 0x16f404d86d10ebe 0x1b1c2a082ad0ba2) (w 0x1b5c19e86df0dba 0xf3c187839f0daa 0x230c00a805b097a 0xd541d583e7081a)) (q (w 0xd841cf83a1071e 0x13141888345067e 0x834367405b87ee 0x1b8436f86c7012e) (w 0x2cc25e82bf0d06 0x107c00f86d507ce 0x4cc461813109be 0x149c294895d08ee))) (q (q (w 0x25e22984c50622 0xb7c1b784bd05c1 0xc4447f84c504ce 0x1a44484409b840e) (w 0x1b3c46c85ed0d6e 0x26e156809d0136 0xb7428887cb0f19 0x21fc26e813b0202)) (q (w 0x1f4031805f08ba 0x1a242ff861f03ea 0x186430d860f0c22 0x3b40ea81b904fe) (w 0x25bc18182c10f86 0x128c4b8809b0da2 0x19cc34e878f0ae6 0x152414686290c82)))) (q (q (q (w 0xfdc23382ad0db6 0xd5202fc09d0a7a 0x23cc18888df11f6 0x1b1c02f86df00c7) (w 0x25c36a88dd0652 0x1c9a02fc05b07b6 0x17c36b407d882a 0x5428c88c2812f)) (q (w 0x3ba04dc31100ae 0x7bc17f8061058a 0x16436285d9023a 0x15cc3c7864112e2) (w 0x1b444d1862904e2 0xdfc2a582ad0ba6 0x2741b5887306f6 0xd5436a86df0d8e))) (q (q (w 0x2447380950126 0x19bc41084130136 0x1314188807d012e 0x17c29e805b07ee) (w 0x1f601086d680c3 0x11f202fc05f00c2 0x5400f83490a12 0x7e46e84c50622)) (q (w 0x237400f89d90db9 0x140407a814e803f 0x80426285bd0aea 0x8041a480170dba) (w 0xf9c1e3841f046a 0x841948063003e 0x17c02d84c50622 0x17e02f86dc803f)))))) (q (q (q (q (q (w 0x8c19d85cf0051 0x7e02d801f00be 0x14c099866f083d 0x230c3eb82250a62) (w 0x7c00184e70512 0x2ca001c4c50622 0xefc29883ad12f6 0x13141888003076e)) (q (w 0x14c47083548007 0xeac22780090266 0xedc31286150a62 0x7e00184c50622) (w 0x113c004838f0995 0x131418883ad06aa 0xd541c783268053 0x17e284847680b7))) (q (q (w 0x16c01487531185 0xc00f841b081e 0x79a014c311098a 0x7c20780290136) (w 0xe26283110006 0xc4400181070011 0x16c1cc8994803f 0xc5429883e48053)) (q (w 0xc44014801e80b7 0x7e262800300b6 0x2344410830f0db9 0x131402d80090a4e) (w 0xc1db83e7020e 0xa600f83ab0622 0x15d4284823308f9 0x244ca85270052)))) (q (q (q (w 0xeac461810700b6 0xc442628003003e 0x16c004899500be 0x13141888003020e) (w 0x7e293886c8007 0x2722014c4fd0a19 0x52411d405b873e 0x35c03386a280bf)) (q (w 0x18e29e88da80c3 0x24e3ee82cf0a1d 0x58a046c5610119 0x6d416140318062) (w 0x10b4219834e812b 0x146c327846c812f 0x153c43085a90c22 0xd9401687588137))) (q (q (w 0x35e00287b2805b 0x642076c7930ff1 0x32c17d83dd001e 0x191c2ca885308ea) (w 0x1d3428e86a70be2 0x15cc34d875d0d3a 0x193414b85470a72 0xbec4c940ef8666)) (q (w 0x3bc46284d70196 0x183c09886cb0c0a 0xa4414b823b0916 0x17c43238217047e) (w 0x24f434d875d0d4e 0x151c2b9869d0e9a 0x101a077c5790a72 0x196c124834d07b6))))) (q (q (q (q (w 0x135c1638937124e 0x3bc4eb869f0312 0x24f423f80df0462 0xfc36c869d0e9a) (w 0x15cc34d875d0af2 0x3be36885470a72 0x3d632e85db06a9 0x1b141d18129130e)) (q (w 0xdac365841d092a 0x1b5c32a84b70296 0xff420282c5126e 0xa9c4eb81890806) (w 0x11fc10b80ef0d8e 0x1d3449e86a70c8e 0x15e401f86d90d3a 0x1a6c3ae87dd0d92))) (q (q (w 0x1b442a385390ae6 0x16c245801a81df 0x43c3638231082e 0x10841808291054e) (w 0x77442288f10dae 0x1d7407782cd1162 0x15cc353869b0c8e 0x15e429c86d10a8e)) (q (w 0x13943de401b807e 0x1ae404981eb0522 0x1b2427f86c5022e 0x98c0b880710da6) (w 0x6c24c896d094e 0x6e368803f0db2 0x191c0f682fb0195 0x1d7434e874d0d4e)))) (q (q (q (w 0x1932038c2970d36 0x62c00781590666 0x11c41ac80710322 0x8ec24581310d96) (w 0xa4415386c70462 0x1a9c2f88579042e 0x1c634e874d0a3a 0x8c4049c38d01e9)) (q (w 0xff436b86c7073e 0x249c4aa85a3125a 0xc0c17e810f058e 0x1b4447887dd0d92) (w 0x32e1fb85470af2 0x48c41b808b0011 0x4a4483408b8f9e 0x100c1fe86d70b46))) (q (q (w 0x15e41d0808b0d8e 0x215c456408b87ee 0x3be2bc811d07fa 0xfac00482ed12b1) (w 0x123407786c70f9e 0x1b140f986cb04c6 0x135c06581eb0116 0x1c4079869f11e2)) (q (w 0x6f43ae87dd0d92 0x1a9c34e869b0c8e 0x1b6447484610ae6 0x1b442a3833d0006) (w 0x1b7c2bc8539042e 0x1b7c00d89870db6 0x1b4a00dc9810dc2 0x23a425080718006))))))) (q (q (q (q (q (q (w 0x3b2065c6db0117 0x3b613184b3091a 0x85c065803f12da 0x3b610b80ec81df) (w 0x21da079c9d30839 0x3cc00480c111ca 0xfe4e9803f0752 0x1b4c079c3df0dad)) (q (w 0xfc23c890f01eb 0x103444287f6807f 0x232436983130012 0x1b5c1ef87d90ab2) (w 0xea410b85c90476 0x40620e801b0daa 0x231c232831b1085 0x10342d083550a6e))) (q (q (w 0x15b43ec83b91192 0x85c20e81010752 0xfe00d86d5007e 0x1b4c080c5c901e5) (w 0xfc1d488170247 0x1b4a01fc01b0daa 0x543ec413387be 0x52e1ed86dc8277)) (q (w 0x52c0a7c5d30dad 0x10a449a41638ba2 0x1b5436980210dae 0x58c2e886dd11d2) (w 0x1b242e586df058a 0x64617286e105c6 0x6440dac3df029d 0xcfa0c8c5d10dba)))) (q (q (q (w 0x94c25c81fd0a0e 0x1b4c3bb89dd0652 0x174436e8191036a 0x58e0b186d50752) (w 0x64636e80030265 0x58c2e986d70ba2 0xea4210888682c7 0x1b5449a82370ada)) (q (w 0x85c00d80cb0462 0xa4415382a30d8e 0x1b4429c82c50b36 0x6e62bc85a502c6) (w 0x1b5a045c47f0115 0x6c49686d50382 0xa9c15182970d8e 0x6a0dec5a50da2))) (q (q (w 0x3ac01c81f5127e 0x188430b8113023a 0xd7444a886508ae 0x6f4354869f05fa) (w 0x161427781b907c6 0x17b43a6876909e2 0x15cc353869d0c8e 0xb1423f808b126a)) (q (w 0x16940b186d10a72 0x1b2a075c5470af2 0x76c07683b10446 0x1a3c36a8231108a) (w 0x17c43ae801b0d8e 0xa441538297054a 0xdd4353869b06fa 0x24d43b485730312))))) (q (q (q (q (w 0x169436885390ade 0x3b636d85470af2 0x3be00d80ef0da9 0x1fc28682090d89) (w 0x1b4c1c48227073e 0x1b5c30b866112da 0x18d423384a708d6 0x13541ae886508aa)) (q (w 0x20a439988150af6 0x19143ae874d0be6 0x13cc17e863f0c82 0x14e40d381d703be) (w 0x13b415184990af2 0x11ac2d586d880ff 0xa020dcc13109aa 0x1ccc2f286b701c2))) (q (q (w 0x83c49880630372 0x39a031c2a30a72 0x1ccc40a819708d6 0x1af4323874d05fe) (w 0xdd434488290d86 0x14e4031868f0c36 0xcdc15186db0af2 0x1b6425386d280c7)) (q (w 0x1b5c390805b01c3 0x61c21084590d96 0x191c3ae82fd1052 0x179435b86ad021e) (w 0x15e429c81b90e66 0x116c203405b8546 0x1af432387d505fe 0xdd433588290d86)))) (q (q (q (w 0x1a3c30d834b069a 0x18c363805b1262 0xa8c36d85790a72 0x18e19b807f09da) (w 0x1b2c33d872108e5 0x16140f881bb0d66 0xdd430b418785fa 0x20a4399857b06ba)) (q (w 0x19043ae874d0faa 0xefc18381870c7e 0x15e429c86c7082e 0x61e36b84ed0546) (w 0xff420282211051 0x44c31f87c90eba 0xa8c2bc85391232 0x148404e8186832f))) (q (q (w 0x1b1c02d8229044e 0xb9c36489a5032e 0x13b403f80630366 0xcdc15186db0a72) (w 0x1b442d280ed01de 0x16e07582c502c6 0xbdc1f8828301f1 0x14341c081e906aa)) (q (w 0xa141d1806b025a 0x3f408b81ad0d8a 0x24a031c10f0da2 0x1a5436a8987073e) (w 0x27436380630d92 0x116c11380e70dae 0x43c26a81b907ee 0xbfc399881503d6)))))) (q (q (q (q (q (w 0x1af4323874d05fa 0xcdc02d85a90d86 0x3b424c80ef0546 0x163c16280eb0db6) (w 0x16940b186d10a72 0x166a02dc5470af2 0xca418740638bd2 0x5c448686d30b82)) (q (w 0x1fe36c896d094e 0x1ed436984ad0d95 0x1b84065807f0006 0x14e448b407f80b6) (w 0x39e2e086d68127 0x3ae29c86a9021a 0x8c43ed83191109 0xfac36a824f114e))) (q (q (w 0x1b5c1ef86d307b6 0x1b2404986c70b82 0x152407582a3042e 0xbc4177807f0db6) (w 0xb1402d86e10ace 0xfaa076c1630da2 0x85c36382ef04c6 0x12e41d081c281df)) (q (w 0x1b5c118823b0266 0x1b2c43e86c50b82 0x1b1c07782910c8e 0x15cc04980eb0d4e) (w 0x58c3688539058a 0x1fc17482f10d92 0x85c02d86e109ee 0x16d431d40ef81da)))) (q (q (q (w 0x1f7a07cc4f7020a 0xf7c073404d809a 0x152c36a80f90da6 0x16c37080ef01f3) (w 0x3e407540ef81da 0x1fc07680ef0546 0xb1402d86e105e2 0xdf202dc1630da2)) (q (w 0x694365407f8596 0x3b60c1823c81d7 0x1b2a077c533046d 0x51436540f9840e) (w 0x41626486ca81fb 0x1b2a096c0030e45 0x19fc0064145899e 0x1d3403188d8801b))) (q (q (w 0x1b2a031c5410f56 0x129c39141878342 0x4b43c241978e5a 0xdd4347412d8942) (w 0x147c31988810343 0xae01580d4834b 0x222008c0111339 0x106c057807703c2)) (q (w 0x9440d7835500d6 0xbc42b3821704be 0x1144030804480d7 0x30c05e84b10012) (w 0x434362896f00d6 0x39c087811f0242 0x1861ce8082808b 0x1ae36381130d91))))) (q (q (q (w 0x1b8a041c10d0dad 0x1b5a044c11f0236 0x158424940af92de 0x6c0e086d481ab) (w 0x39e04182f9008a 0xbb42c880c302e9 0xfac3e783bd0222 0x14a410b84170462)) (q (w 0x6e00d86d4821b 0x1562086c10d01cd 0x8c411c83430186 0x4340738217082e) (w 0x44609086d6821b 0x85c00482030f6d 0xc74173825d00d2 0x43c2b680c7014a))) (q (q (w 0x43408886c50106 0x1dc0f08060821b 0xb9c12b83eb091a 0x1861c5825d00ce) (w 0x11408682f90035 0x206c0a8832e80cf 0xacc2238069009e 0xde417380ab0962)) (q (w 0x158415b80d504b6 0x11408782170dba 0x1b14041806701be 0x1584030404f8222) (w 0x85c36e84b10012 0x13c06180bd01be 0x43c04181110d8a 0x4f80ce)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,51509978373943148108789027979674042372),(1,1876169),(6,1072180899892123079916193751081),(7,1459208065542299657),(8,166648580919173126),(13,9371909865330107686964),(15,1148548762098712766),(16,15101255881),(17,2040039),(18,59243416400315122732539956),(20,8707908152267560583343),(21,3300910481552998296393927656567620767825862692),(22,11437512784544503603207),(23,886458763716739102561779728391),(24,21460573363691889757585447),(26,70126220915305778919956615),(28,172884214037699963453313920239611280605213),(30,114852565098911131708907580),(31,9372085505715575136308),(32,114859316620756203868667949),(33,8412661166796424061076),(34,1148518514655920161),(38,257513593465923039463133675537),(39,67706635124483406732623905),(45,105015642398841),(46,11363757335096324431892),(47,6936777507566152359988),(49,126038264890353077132386357),(50,309521886338902304169849667620),(51,55617339917735586045526049),(53,86871888109601),(54,136901614182452),(55,127557107785864),(56,1876040),(58,9408695262138332397718),(62,14430052448),(63,933445177628180501811991863349),(65,123155906043937),(66,940927521831035315783253532701),(67,63473212974270073626695915559335591967),(68,711654509541597217),(69,8121032807),(70,136904768413748),(73,309521584181288422752305537053),(74,93091568025197764837515309),(75,1837538473331490847),(77,4259929638372505559577604093013725535137021996),(81,309513120224685469469543284740),(82,968361341596360756),(84,10000425012),(86,51512290927688938728386912515430735925),(87,123155771826209),(88,10000310324),(89,702643465285042229),(91,4685909879624235917343),(92,1108007568553533587),(93,106389051217826614903824401),(101,15436030057),(102,963857191810539654),(104,63144333707500738232306340074820542502),(105,115758484614792717451845673),(107,100066162565253),(109,631415919036265033522105000068),(110,8080642276071874658451),(112,125357748330601),(115,55314186125628243274268705),(116,140203236565158),(117,8560118009300698333224),(118,7121271964953813876788),(119,1022420481855356980),(120,127007486189734),(121,15033376841),(122,15034024057),(124,12953460776),(126,125905154768936),(128,16979533897),(130,1121531562514907176),(131,13154541620),(136,123149664657425),(145,16980181113),(149,58337681405931764137042065),(150,8486511146750425489504),(151,89464532510094128935411720),(153,13422764129),(157,118210654445701),(158,95119098552372),(161,92919806599220),(162,16712015912),(164,95118829854772),(165,16643792983),(166,8560329705974398378119),(167,1581152),(169,1026915284114505781),(173,17531453724441157293981700),(177,12953575607),(178,30829748429675369062522886),(187,8523364137141049639047),(188,74356022284786945529905204),(189,11437661434119002185778),(191,1035927981732978822),(193,106115556941876),(194,2039932),(195,8560118003803140194344),(196,314474553374930043264500744252),(199,1031445275578392782),(200,16644874337),(203,8412724213887370338400),(208,4095636603756207259692),(210,63473212917308812039744446391174676524),(212,220455974060076),(213,846777896961876020),(218,12953002057),(223,940927521831035346569444827156),(224,123709487816756),(226,314474552710815711071929016361),(227,1032479775680835256239520129065),(228,314474552489432272435614572573),(229,589388335341406211309560119138526701961222),(230,3505268729207736336405),(231,15385579921719079895100),(233,14094708658021262041135),(266,101709120962600),(267,12282388532),(268,12550823988),(269,12013690932),(275,1387141674136010772),(279,999917328065093779),(280,10537312308),(281,101715899752500),(282,9298167940976811319452),(283,846777896961998900),(284,828760198978109492),(285,846774597487591476),(286,846777896022474804),(288,1396149973036613654),(291,51510039263260711473697133034555457540),(293,11806488217657465503775),(294,3137847),(298,855785096552431766),(304,74356059173768746019110964),(305,101717107875892),(306,136901614297140),(308,2039872),(310,106115288604724),(311,314473344338429959794820833318),(313,2039904),(314,864792845495894069),(315,1116998273120780341),(317,9076816018191838306482),(318,1459226207484157956),(323,1040449725516734599),(325,1108009767241474203),(327,29319882571365127322697757),(334,14020088509750529450013),(343,106115557081140),(344,106115557081245),(345,103915527053364),(346,106115557072948),(348,74356280539203979342659716),(349,103915459944500),(350,9408947493956987871391),(353,11363716799950899028004),(360,15385156547615750807578),(362,314473646274736963223181254703),(365,19345137664825822487609374),(371,105015642783903),(373,140200551743647),(377,9408965504507206557855),(378,1121496923536261172),(388,107599010100150317097787465),(395,125908712800453),(396,14698127508),(408,999917328669073543),(409,1842040971433844782),(410,126035128849273409461723177),(427,1139531116677685405),(428,14020088513050675093573),(429,11363649242107862032389),(431,828760199582089268),(435,166648580784930822),(438,14093884498194371059791),(440,886400735498763035597200941135),(441,13208332683068297371689),(443,14020097521899533074492),(446,933445177628180501811991920693),(451,106389051217826614702506001),(454,8302025738900263403679),(456,8560329695528098078856),(458,8302025738897511932049),(459,139102315061300),(461,11437553318590417379366),(466,1032478869355459468289835966483),(467,1801492083522560018),(473,9076816019291618295955),(482,933445176853336177676560818217),(489,125357748543540),(500,224851335888900),(501,828760199649271860),(502,628947897159989211547749826710),(503,11437553318590417354790),(517,9224385467181551575197),(520,1139540462795194525),(524,16980353230),(526,10000318516),(529,120960708747316),(531,14093884496543895789647),(538,28715308972093318854197292),(540,1121514518205423668),(544,314473343821745462803484106781),(564,8376944686985294753913264056713253),(566,59489565169092874325779411905010057288),(572,118210989957172),(579,59488916131983744046680402108340305926),(580,120960373014580),(583,1108012517094449353),(586,11806479192864413949969),(597,106115287662644),(599,127008962355252),(600,81922609283100),(602,1112492474402766900),(606,702644564997996597),(607,14765154356),(626,103366442246196),(627,85771907293237),(628,89464348029142593159110694),(634,59488125434957518210115935308151054406),(637,3164365419753325190078576009142301),(641,7932928714642998607924),(649,552159645380695914853813379110),(651,1720444882952806462),(654,3416421),(657,127243944051482240049889330),(663,38388006895662307465281567),(685,120960373202996),(686,11363464594522804396052),(701,14020088509750731038780),(702,1711436585125765173),(703,9408947487359112798260),(704,8080520668986331078804),(705,13208422760010325221414),(706,940931148534693700615275003949),(708,990902429477412998),(710,138555311210687),(713,623989487800123290906336002184),(718,11363757328498919055401),(719,13758783636),(725,129757876101284),(726,1720444884026638398),(727,15237582613718174720022),(728,138555311251631),(729,123709890969806),(732,37783433390982034291671069),(735,74356870943110626052440199),(739,2576175535806817837663254319800352),(749,1013430326641557663),(750,549700692219197856098387468438),(751,213858904293420),(752,222652312633348),(757,8322490455),(758,3547445),(760,3547433),(762,762607636235218156049880293382),(764,1693419987324936247),(765,3547447),(766,3547423),(768,4686022490505305563183),(775,217707194990636),(776,216057927548972),(777,32702258914241896346066186478707419059471291588614),(780,222105241501740),(781,224854020571180),(787,14161658060),(789,15053106167432971141196),(793,1720444882952634419),(795,2576165636820860997534587172610080),(803,3547457),(804,3252551),(805,3318085),(808,3318087),(810,222657145061452),(811,13909417040410885677094),(812,15101305038),(814,123708817088660),(817,314473344264642967556124311583),(818,1134992872366907445),(820,6247269378149671555080554283057156),(826,3514721),(827,11363649245956488470569),(828,140202162643145),(829,3449189),(830,1607818055877165076),(831,3383655),(832,3449191),(833,122060220588179),(834,4021840609816753848364),(837,7748194933777994114737284432904236),(839,4095636594410358423596),(840,14020097521897922011165),(841,124826092412252981700476978),(842,123709488029855),(843,38388007003766291043885087),(844,4464580473187998277652),(847,314474553374993101358751350844),(848,7932955736241568268447),(852,299617157098853693286393544736),(855,1126035161940942995),(858,1135037413527888044),(861,38388006895667805359087654),(914,1135017065582633057),(917,11363649242107862130708),(921,14020088513050138124341),(922,1035953266741813289),(923,113945944534689999508381741),(928,299616552193046385068060434461),(930,14093884498194169839678),(931,314474553374930038865783070751),(933,14093884498192760234015),(934,3416445),(935,1071984270166614182),(936,945879886451055134942964211734),(939,16846127252),(941,38388006751547119590703133),(942,3383679),(943,2576175539736011340463570250334263),(947,108203214782563847118823494),(948,4686036011203483729982),(952,5152341173534926836467689682354326),(953,64987179143083960426365063),(954,101709120978984),(955,1040449725517078678),(959,999917328266420359),(960,14093884496543291547703),(961,3449209),(963,2576175539735826751410799137669158),(966,11363739315200122454036),(968,3320765255823988736044),(972,968384434159108228),(974,14765711508),(976,7379517371482253041727),(977,139102315061396),(979,14832746653),(980,1044947826982305928),(982,9076766473647195152519),(983,112713432014995),(989,14093884494344469831742),(991,119860861976724),(992,135254830145686),(995,74357498235995219993215048),(999,100615985537171),(1000,309521886338902304169849552916),(1004,14430011540),(1005,112713432014996),(1006,14093884498192089227295),(1008,314465182133594509408584589334),(1009,2039934),(1013,136901613240372),(1017,13171538285660035973180),(1021,38387490413869084560539692),(1022,1044958822098567304),(1023,1072091741169988442425332670500),(1024,127008492937417),(1029,67103315912816914783772817),(1030,123708548292741),(1033,968374535534575763),(1034,14020097521899197399100),(1035,968389382095954055),(1036,1040455222471213192),(1038,139103322169492),(1039,125908510998661),(1041,14093884498194169970750),(1042,1040455222470705287),(1043,136904768676024),(1045,136904097628375),(1046,108202698242201285109932073),(1049,1004420928229703839),(1050,2361444477154332344336),(1053,14093884494344268242975),(1054,14020088509750529458235),(1055,9408965508355497582782),(1057,118209782145156),(1058,14093884496544902029359),(1061,7647018130938571280943393435738153),(1064,107598678076773038438522948),(1066,108203214755541699463929863),(1067,11806488233050628382752),(1071,115457101795695840645996606),(1073,9298167939327006572692),(1076,981895232974520456),(1079,14093884498193632993367),(1080,11843381719552337100862),(1082,1040449725382860936),(1083,1026936177184374916),(1084,13134545706772720951337),(1088,14093884496544365289527),(1089,945856316234855744563084771390),(1090,981902929958609095),(1093,9076766473647598149791),(1096,1108009218089869462),(1099,14093884498194169970782),(1101,127008962699471),(1102,140202431144134),(1104,4685909879623765975069),(1106,14093884498192559169598),(1107,135254360244374),(1109,136903627710648),(1111,14765711556),(1114,118210789040263),(1115,14765670533),(1116,120959769223301),(1117,114852638899398225093468189),(1118,968375087236694163),(1119,1873563973359403112),(1123,1108003719927685270),(1124,14094540948),(1127,14093884498192558989367),(1128,1108007568553951367),(1129,11806353092075787255839),(1130,136904097587335),(1135,139102650998985),(1138,127008023060630),(1140,126459139006569),(1141,11806488200064943972400),(1143,11437553318590417379350),(1144,945882908765622199109221318703),(1146,21103948896836493291974489747940106281),(1147,9076622340864584368191),(1152,7932955736241568268438),(1160,14020088513049064284205),(1161,15385147558008279416877),(1162,136904097587350),(1168,1693419988264484965),(1171,38386900045993434027507756),(1174,314474553005990655443782287404),(1176,11363757363134139375652),(1177,93695551342177160307925014),(1178,4686036011203080994878),(1179,1819524072808636460),(1181,108203214755541699262930991),(1182,114852565098911131977130029),(1184,11363649248705133256724),(1186,1040445876622377156),(1187,1139528916715102367),(1188,74356059178275094828253334),(1191,7010591510957521100935),(1193,107598678076772488547999780),(1194,14093884498194371297374),(1200,9076843046387410395302),(1202,70126220757663846895968406),(1209,762601591975086493424551100422),(1210,2072696),(1211,16979828883),(1214,2072663),(1218,139102315061269),(1219,13422764119),(1220,11363716799951167463444),(1221,15033376855),(1222,13422567511),(1228,14631444681),(1234,4686035998006323879967),(1237,139103724937380),(1238,4021822604766240948252),(1239,309520675531379683284700364822),(1245,1108005919286091926),(1247,14429757573),(1248,74356059178275094559817878),(1250,8449613206687204286623),(1258,136904097587398),(1259,4686036011203080978492)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2712254,get4 s2712254 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2712254 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13c030c5cf0db9 0x1a5400d404f80ce 0x2bc02282f900cf 0x2bc030804f00d6) (w 0x19c36e404f809e 0x99402282f9015e 0x17c2ee4067809e 0x79425880090566)) (q (w 0x37c21f810b0076 0x31c10b8901014a 0x744040802480bf 0x3ec0a4836906c6) (w 0x1a4258800906aa 0xec03c80d90576 0x37c08581091016 0x31c10b8901014a))) (q (q (w 0xd5420d8422804b 0x1b1401284450896 0x43c02d805f0222 0x13c13286dd0036) (w 0x6e03382f9008a 0x11400d803f0dbd 0x13c13286dd05f2 0x1b74073806a8037)) (q (w 0x6e02782650036 0x1b2a012c56d11ed 0x112c198403b89a2 0x11608886c4807f) (w 0xe52027c5411261 0x14fc49e405f8252 0x1de10b826080cf 0xb203cc5470b51)))) (q (q (q (w 0x13c416a402d8a9a 0x2ae2a3869e8103 0x1102061c0df09f5 0x145427a40d58226) (w 0x39e2bc88f081b3 0xcd207dc5530ea1 0x7fc3654109838e 0x43609f86ca8217)) (q (w 0x1b2a088c13d0d95 0x814365412183f2 0x4fe26986ca827b 0x1b2a0a4c4c70d95) (w 0x9ac36541518976 0x6b613386ca82eb 0x1b2a0d7c26d0d95 0x64c36541b98412))) (q (q (w 0x6f60fd86ca8327 0x1b2a02cc0590d95 0x50c365405380a6 0x70e13186ca8287) (w 0x1b2a0b4c1690d95 0x5b4365416b82d6 0x5ce0b986ca82db 0x1b2a0b8c1710d95)) (q (w 0x51c36541418282 0x15e02b86ca828f 0x1b2a0ccc1990d95 0x66c3654195832a) (w 0x5be0b786ca8337 0x1b2a036c06d0d95 0x68c365419d833a 0x67e0cf86ca8347))))) (q (q (q (q (w 0x9e20bec18102f9 0x60413a41c78302 0x21e2a780868303 0x4be155812f06ed) (w 0x68a07ec0fd08f5 0x24ec03c41d181f2 0x151c3ae867f09e2 0x3f60a480fc80f3)) (q (w 0xc140eac1690561 0x6b406382e304aa 0x84c0ed81a483bb 0x220403382450482) (w 0x67a0d2c5790596 0x77e0dc817102a2 0x5c0cd88bd0011 0x66e0d681d0802f))) (q (q (w 0x3b20e8c58b07e9 0x32412a40ed8462 0x1e9c45c41e182de 0x79e01d87a883cb) (w 0x79444e840f01b5 0xcd445f40db8cf2 0x7a6254853b0546 0xce20f6c2c90d51)) (q (w 0x7be1a888c909ce 0x6920f8c54903d1 0x1a6c2fd874d0eba 0x220d2c6a70d3a) (w 0xbd20f9c2b9116a 0x15d20fcc0b1137e 0x229a09fc175027e 0x6409d4037806e)))) (q (q (q (w 0xce01980368033 0x22f412c81e302f9 0x4fa01bc21f0182 0x5fc0c3413b8ac2) (w 0xb2c0c4417f81d6 0x78e25484e8830f 0x1a120fdc29b1311 0x13c441141fd86ba)) (q (w 0x24ec21a41ff859a 0x1fec2d48767112e 0x8062bc854f08c2 0x150426c813708dd) (w 0xaac26c87f3026f 0x4b439742038a82 0x6340238834825b 0x17d404f815b09d2))) (q (q (w 0x1cac3ff82a90532 0xd6c2f88677026a 0x1da023c20d0bda 0x1de15a82af02d2) (w 0x56e01d80570691 0x36353800d0d35 0x14c01d816f0335 0x5440b68960840b)) (q (w 0x87c059859e840f 0x50427185aa8413 0x83e0a182388283 0x70c0b780c90a05) (w 0x88e2e686de8443 0x68a095c13d0255 0x4f402c812b03aa 0x1534386413d835a)))))) (q (q (q (q (q (w 0x2f412f41d58a92 0x67e0b9819e817b 0x158c103852d05e5 0x9262bf81b0844b) (w 0x93e36d89330da1 0x1672128c21904f5 0xa6c41e4253841a 0x196151806484ab)) (q (w 0x22da12bc0c30dd5 0x15cc2bb869d039e 0x16c1518549107e 0x14f41d486df0db6) (w 0x2d408d89ae839f 0x1e643d788848237 0x36e33c81e501b6 0x1bfc37786650e81))) (q (q (w 0x96e29e87110e3a 0x1b8c151808903d9 0x7b629e86e90dce 0x36438687410df9) (w 0xb143a6867f0b36 0x15cc354869d0d36 0xab40ea853d0112 0xa7412340d98806)) (q (w 0x1a742fd874d1226 0x2484050809f0d4e 0x1c6c38c820d0d32 0xab420180d90e06) (w 0x3660ea853d03da 0x1c2438b82570df1 0x16da06cc25b01b2 0x4342c382eb0a0e)))) (q (q (q (w 0x15c1a4817f1332 0x2fc13b87990626 0x2d418f80db01b2 0xc3e088d1079a) (w 0x15942b780f50076 0x2fe2e185bb0752 0x1b5c06cc8010265 0xecc43140bf817e)) (q (w 0x107406d84890436 0x23441e684650f32 0x1594086c00308f2 0x3d40bfc5bb0752) (w 0x2fe36b80d9017e 0x46e37b87a10235 0x2fa0eac00311d1 0x75409940cb8196))) (q (q (w 0x16ec392412d825a 0x1c120f6c80103ab 0xf7c2b883d10236 0x7b440083a90aca) (w 0x1c5208dc0bf0196 0x20042e1811b07be 0x32a08dc6d70196 0x6c40a0819701b2)) (q (w 0x159408d8225057a 0x32c40084f7017e 0x12bc0b6824881b3 0xea407080e908c6) (w 0x32c40080d90aca 0x141c0e740bf817e 0x159446880090b76 0x170c36886830752))))) (q (q (q (q (w 0x2418980570692 0x3d401d88d10d06 0x32e05f83a90aca 0x7c02d81330e61) (w 0x54440081710922 0x16ec2b280cb09ee 0x32e096801f817e 0x20040b880e901c1)) (q (w 0x7e05f801f0196 0x83a065c41d02f1 0x32c06080090162 0x170c10b81c30442) (w 0x17042b280bf003e 0x1b440f886d8803f 0xc36f85c30db6 0x16ec00f81331002))) (q (q (w 0x20040bf401f8dae 0x43205fc01f03aa 0x4cc1d485651002 0x1b5c05f801f0b1e) (w 0x10f4079401f8b82 0x237c36940bf803e 0x66412c40cb8dbe 0x1b3c162820900ea)) (q (w 0x1b1c2a480c30126 0xf2406d88e90db6 0xc037833f0652 0xec186839902b6) (w 0x32c36486d30da2 0x110c1aa844d0aca 0x170c05f801f0892 0x30e194894480eb)))) (q (q (q (w 0x30c36c81f10db5 0xc3406583990006 0x110c1aa80bf0da6 0x1d4368801f0892) (w 0x45437a40758b86 0x16fa044c0890dd2 0x8c420e8799046a 0xc344648107076e)) (q (w 0x1d4369847911be 0xd5421e83a90aca 0x2fc00f84490886 0xee42c484bc803f) (w 0xcfc01a805706c2 0xea419488e5068a 0xf841aa4035861a 0x2fe06386c880eb))) (q (q (w 0x42c09081191382 0x58c09583050d8a 0x43c3ba86cf0ada 0x9431940c38da2) (w 0x75c34740258416 0x36e284841081b3 0x1af2074c7e30db9 0x5d4367878100c6)) (q (w 0xea441588270842 0x3a42bc82a3028a 0x962074c6dd07ee 0x3d617381b1043a) (w 0x3a64ba80e90dbd 0x41e09a867d10f1 0x1b24086c44b1389 0x1b642de86e1134a))))))) (q (q (q (q (q (q (w 0xc1c04e86db020e 0xa8c41588af0f3a 0x3a41fb86dd0046 0x41e0c286dc81d3) (w 0xda074c27301d2 0xde2af8023000e 0xb3c08ac87105fd 0x9a407486dc8233)) (q (w 0x46e155855c81d3 0x1b72095c12503b9 0x33c08140e981d2 0x10dc21d818e819f) (w 0x42c09080f48207 0x6b42b6812b018e 0xa6c155860e81eb 0xd4c19188688217))) (q (q (w 0x4ae0f280570626 0x205c44581e50011 0x4b61d4856d0f9e 0x5240a3801901d5) (w 0x27c050800081d7 0x17ec2f6805d041a 0x1e1c08986b702c2 0xa84165875b102a)) (q (w 0x62a08557041a 0xfb204fc1730345 0x1b0c07885fb02f6 0x15a4297874b02aa) (w 0x28616b85530652 0x7ba089c03f0011 0x51e1aa88af0836 0x56e21d85b30205)))) (q (q (q (w 0x1b7205cc0b90011 0x1720b6c6d10ba2 0x17b40e588ef011e 0x58403186b70c5e) (w 0x15e410682cb102a 0x1b3c2a082a30d76 0x209c2e281750dbe 0x1b6c26184670752)) (q (w 0x1b842e786d70046 0x231c0868146811f 0x2fc48a88a71376 0x60436f89a50d92) (w 0x8c1d488270b8a 0x1b5c26182f90abe 0x23e04786e10b9e 0x19a421383090399))) (q (q (w 0x17b433d81390a2e 0x19429181610d7a 0x180403186b70d66 0x80c10682cb0d76) (w 0x1b3c1518579102a 0x209c2e281750dbe 0x153c0a283c10752 0x1b6c24e84610a86)) (q (w 0x1b6413986d30046 0x1efa031c08f0dc2 0x2fc04e89bb118e 0x269436787d10d92) (w 0x1b7c15181c50af2 0x8c36d855f12ea 0x150c03181350dc2 0x3a40b6808f0db2))))) (q (q (q (q (w 0x1b7413986dd0752 0x2402031c6dd0b7a 0x1abc2c685b102fa 0x1bc00a80b30412) (w 0x24544dd835510c6 0x1714063888b025a 0x205c011800308ca 0x157c26685750302)) (q (w 0x4200ac3a90ba2 0x1e1c47782c302c2 0x1b3c106800100ba 0x157c1e08015027e) (w 0x17b42fd80230db6 0xa8c2a0859b0d6e 0x269436484530af2 0x174436885c50dbe))) (q (q (w 0x18c074807d0dc2 0x636e85bd0dba 0x15e440a89ad0b31 0x18e0b88964802b) (w 0x19640687cf0011 0x15e43af845b0229 0x4743ad407d8546 0x1b843ad86ce811f)) (q (w 0x15c02980088167 0x8ac1b382c280af 0x269436f40e9841a 0xc36c411d8d92) (w 0x4ec36741398da6 0x1f436f413b8da6 0x4ec2a189750596 0x1b5c1ec84250272)))) (q (q (q (w 0x1b6c2aa86e102da 0x436a86dd0046 0x9f203ec6dd0b9e 0x19ec43c89530026) (w 0x192c40a87d10d66 0x22941638937125a 0xcd410186bd10de 0xa8c09a8461093e)) (q (w 0x41c09c85410af2 0x436a83d9084a 0x8c36d816d00fa 0x1b7413986e10dba) (w 0x1212000c6dd0b7a 0x2018c4830062 0x14cc0bb407d825e 0x66c0ce8017029a))) (q (q (w 0x5c40a880f9035a 0xaac26c8376802f 0x26b412a41078002 0x10cc000853d0afa) (w 0x14f414d883b0af6 0x6d4368412f8002 0x26ac36f413b8002 0x1724022413f8262)) (q (w 0x6740e981b90602 0xa4c0aa813102ca 0x1e3413b86df005a 0x1fc16586990736) (w 0x1b6c0a8856f047e 0x17b42fd864705f2 0x15cc34d875d0d4e 0x7c37085470a7a)))))) (q (q (q (q (q (w 0x2fc48041478002 0x16c11582cf0416 0x1b8429e82a306fa 0x1a9c2f68001003e) (w 0x53408086de829b 0x15cc0a386cf02e2 0x1b842a386db0a7a 0x7420a3c001003e)) (q (w 0x40c0d883170516 0x19640a08103915e 0x118c10380f30752 0x40a380e11136) (w 0x1b6c36a8569067a 0x4fc36c41418276 0x1d344a08227037e 0x4353869d0bda))) (q (q (w 0x81c081413f853e 0xea444d84630cb2 0x4fc2b980f301c2 0x14f409d81410366) (w 0x151c36d8569067a 0x436a801f0dc2 0xea432c83b88207 0x4fe070889b01e6)) (q (w 0x3ca0a0c5cb0dbd 0x40c04e86d5103a 0x2441d341478002 0x8a4276846912aa) (w 0x1a14350820b0e9e 0xd740d486c902e2 0xb1416782c70d9e 0x1fc39980e713ae)))) (q (q (q (w 0x1b7c2bc82a306fa 0x40c36d8151028e 0x1d3435385ed0c8e 0x15cc34d875d0d3a) (w 0x7c37085470a7a 0x1fe000813b0daa 0x429e809511d5 0x2fc0314095853e)) (q (w 0x1b7a031c1510d92 0x1b5c1be81478b92 0x1b3c03182cf016e 0x1fc0d9829f012a) (w 0x15cc35386470bda 0x1b842a386db0a7a 0x409d86d5003e 0x1b54081809d027e))) (q (q (w 0xf7436d833d0002 0x88c07940638002 0x4203fc6d10002 0x4040004011805a) (w 0xb0a080c6df005b 0x23bc042805d0022 0xa8c000853d0596 0x1e4422b88568023)) (q (w 0x15e421383f90d16 0x354097808680bb 0x1d7434a86c9059e 0xa8c4eb835d0d36) (w 0x7c37085790e66 0x14f42b9869d0e9a 0x35636b80010a92 0xd7400886cf00ba))))) (q (q (q (q (w 0x15e415189d70e66 0x1d343ae810103fe 0x1a6c32385fb0bda 0x4ec2b986a70d3a) (w 0x18c2a484a10a7a 0x436a801f0dc2 0x14f439b85728207 0x87c4a4412f8002)) (q (w 0x80a09dc56d0182 0x3ac36c413f88c2 0x78409d8009027e 0x4bc367877502c6) (w 0x1b4407c807f0af2 0x1b8403185490942 0x6cc00086d5003e 0x43423e407f8206))) (q (q (w 0x1b1c0b481950bba 0x43c07286a104b2 0xc0c0a486c9017e 0x6ec36c820b059e) (w 0x10402d858509aa 0x275c05581bf020e 0x15b401686df0af2 0x17b43a680950d9e)) (q (w 0x15cc353869d0c8e 0x40c0d9807f053e 0x14f436a801f0dc2 0x403185490942) (w 0x2016c00107ba 0x7643b4404187be 0x17c442281e303b6 0x15cc34d875d0d4e)))) (q (q (q (w 0x15e4000853d0a8e 0x39c16381fc80c7 0x62439981e913ae 0x1b5c2e986d10546) (w 0x191c08085790082 0x1d7434e874d0d4e 0x1b842a385730d36 0xb4256853d003e)) (q (w 0x35436740418002 0x3cc2e986d10022 0x17ec020810107be 0x1a743a686a70bda) (w 0x7c37085470ae6 0xb4256853d0daa 0x13bc4aa40418002 0x1b2404b80a302ce))) (q (q (w 0xfa435084db0c0e 0x24442cc805b0bc2 0x1b3c105821102aa 0x15e415580490096) (w 0x1f4129859d01a2 0x1040d381010236 0x17c42f6874d0eba 0x15cc353869d0d36)) (q (w 0x1b5400f86e10a8e 0x401684ad0a7a 0xd52016c00107ba 0x237c09589770226) (w 0xd41aa404186ae 0xd6400844b088a 0x2b40aa84211105 0x1a9c2fd82cb0736)))))))) (q (q (q (q (q (q (q (w 0xdc2024c69b0eba 0x220404d85ad0a36 0x13bc190404b8596 0x18643288031090e) (w 0x169a018c6110c06 0x1f627881590b06 0xd5203fc3ff0c55 0xe343ab86270816)) (q (w 0x214204ac4170cba 0x25204dc35909ae 0x31c4724095824e 0x12a439a86fb0e16) (w 0x1d1402782da8147 0x1bb4210813500c6 0x151c063812d0f82 0x1a6c3ae86a70bda))) (q (q (w 0x2b62b680010146 0x135c3dd885f0ca9 0x42402782db0c32 0x1bec05fc13500c6) (w 0x1a742bc8547015a 0x1a6c3ae86a70bda 0x1c2a056c0010146 0x15e42a380ad017e)) (q (w 0x1d7435385ed0d3a 0x28e00080a30d36 0x2b601680210da5 0x191c3ae807900b9) (w 0x4fc1ff86a70d36 0x23a423089d70ae6 0x4e400180350db6 0xec2a3853d023a)))) (q (q (q (w 0x15e42c7802d0da6 0x1b5c000801f0dc2 0x23a42b9405d815a 0x151c29e8003006a) (w 0xec000801f0dc2 0x1e0c03cc02d0da6 0x1b8436386910d66 0x3a205fc001003e)) (q (w 0x19fc01786930122 0x118434c85fb0bda 0x1b6c47486a70d36 0x4e4001803500f2) (w 0x37c07a86cf041a 0xec2a3853d017e 0x1b842bc802d0da6 0x2b436b8001003e))) (q (q (w 0x282048c05d0da2 0x1b4c00b86cf041a 0x400f86e1005a 0x80200bc6c90dae) (w 0x1d3433f875d007a 0x1a7434d84d705a6 0x15cc09f80ab126a 0x14f400b86db11d2)) (q (w 0x1b2421485790a8e 0x400f86e10dae 0xb436980030272 0x24402e86d1015a) (w 0xe641c78074807b 0x135426b850d0402 0x1fc236859709da 0x42c30d84270c92))))) (q (q (q (q (w 0x11843a6867f0eba 0x23a434e869b0102 0xd403c86cf0db6 0xec2a3853d01ea) (w 0x1b5400f86e10af2 0x1b1c14d82ab0002 0xa8c36880f9055a 0xb436980030272)) (q (w 0x29c067881280bb 0x24362885500e6 0x19fc102813d0062 0x30c16282d90bfa) (w 0x24d4353869b0d9e 0x23a423085730e8e 0x151c29e80170db6 0xc09c86d10076))) (q (q (w 0x10a401686d30256 0x7c37086d70d92 0x1b5c02e80010daa 0xa8c14d82ab0522) (w 0x2b401e82ad0d8e 0x23a431b40178daa 0xc4a380350d9e 0x7c37085470a7a)) (q (w 0x401686d30076 0x1b8405b86c9015e 0x10436b8001003e 0x7c37080b70d92) (w 0x1b7c01686d30002 0x1b5400b80ad0dae 0xd62e586d08063 0xc600b86df0062)))) (q (q (q (w 0x1b7c36382a10069 0xd5201ac031002e 0x1e641a3838f01b6 0x32c095897700ae) (w 0x1b7c01686d30076 0x5c01880350522 0x8bc00440178daa 0xc4c442844b007e)) (q (w 0x1e741dd840d0832 0x87c05e40318752 0x20941898008806b 0xf601d80570ffa) (w 0x15ac0b8805b0069 0xe440378354806b 0x43c36285db00b2 0x169401d80b3011e))) (q (q (w 0xf401a86cf073e 0x25f436f802d0da6 0x252020c001002e 0x1b4402086c7014e) (w 0x1b4c36b803d0ba6 0x54c0ef4041805a 0x3dc362806900b2 0x264087811700d6)) (q (w 0xa8c08a8659019a 0x1b44078825f059e 0x15ac0b8805b043e 0x10c434b86cf0ba6) (w 0x1400380410d92 0x1b4c36b8003007a 0x42a583c1005a 0x5c4be86df0af2)))))) (q (q (q (q (q (w 0x1600b800107b6 0x1e37085c11315 0x1600b8001000a 0x8040fd80e510ad) (w 0x106000853d07fa 0x254013809d12e5 0x135c02086c700ca 0x39c40a87330d92)) (q (w 0x174c36887dd0546 0x17b4323802d0da6 0x1d7433f874d0d4e 0x1a7428e81370d36) (w 0x11842a5853d0ae6 0x10600085eb0af2 0x1b44151808501d1 0x1b3c106802f0ba6))) (q (q (w 0x17ac2bc83a50082 0x17b42fd813908c2 0x19fc34e874d0d4e 0x1b5c04585730d36) (w 0x42a5853d005a 0xbc2e086e0805f 0x1436d80170dae 0x16000801707b6)) (q (w 0x1b4200bc0ad0dad 0x4e40f4802f8ba6 0x1b542f5854b000a 0x1b5c0168001002e) (w 0xdb405d81f6802f 0x19d42f8868f0056 0x180c2ef861d0d4a 0x1d3408380630c22)))) (q (q (q (w 0x1a9c2f6804f0d3a 0x5c2148955026a 0x12a42b9869b0eba 0x42a380050a7a) (w 0x55406080248057 0x4c0c680090e56 0x21e4185800f0016 0x135c2ca84290056)) (q (w 0xcd408488170146 0xb436983a903d2 0x1a6c3ae851d0be2 0x186c32680170d22) (w 0x1a9c2f6804f00c6 0x1a743a68107026a 0x14f436c84a90ae6 0x7c3708547000a))) (q (q (w 0xd52005c23f0002 0xea43ed85811116 0x1b443648569024a 0x1d2c36d809d0522) (w 0x343c682c30022 0x1a44363800b0d9e 0x4d400b802d0da6 0x1d3435385ed0bf6)) (q (w 0x15cc34d875d0d3a 0x1429e86d90952 0x1b5400f86e10a8e 0x2614116400b8002) (w 0x10a445086330d8e 0x251c36886c9059e 0x1b8400b853d0b96 0xb43698001003e))))) (q (q (q (q (w 0x11c363400f8752 0xca425c87a30092 0x343c686db013a 0x1b4c1d4800f0d9e) (w 0x1a9c2f68135005a 0x12a42b9869b0eba 0x1b842a380050a7a 0x2c36f8001003e)) (q (w 0x1b4c00186d50db2 0x5c00083db005a 0x1646f80308003 0xc5c0d8800104a1) (w 0x12bc44d820701fa 0x2e000856908c6 0x3636f80030245 0x3e000806d0209))) (q (q (w 0x3a008c03703e5 0x2c440f400f8abe 0x1b7c00689748027 0x1b1c0498038801b) (w 0x1b5c36d808b0382 0x1b54006800b0dba 0x1b4416581910002 0x4cc0a7400b8aa6)) (q (w 0x2e00186dd0016 0x1b7400bc003130d 0x47c2e3400b8016 0x4c411d4025854e) (w 0x55c1f7818b0416 0xa4414b80d90d1e 0x17c43a681890b0a 0x1a741e286470bf6)))) (q (q (q (w 0x15e43b485730d4e 0x429c82cb0aa6 0x212c15381888057 0xf7c36b81c10d8e) (w 0x12b42b989350842 0x14e42a984670272 0x436a82cb001a 0x2c36e86d1002e)) (q (w 0x119c07981388017 0x2e00586dd0ba6 0x1b8400f80170da9 0x8e2005c6dd0016) (w 0x3b2016c21b0152 0x4a018c001035e 0x401640138002 0x1f04448815a805b))) (q (q (w 0x4c367856d1086 0x2c36a807101e6 0x462005c6dd002e 0x235405c40178852) (w 0x1d143a584210d92 0x20b201bc5530abe 0x2d429088a7063e 0x17ec34082410486)) (q (w 0x129401b86c30d7e 0x1b6c165855302ba 0x157c01188270fd6 0x9a400540378002) (w 0x130c01b86d68083 0x3c009800d0b9e 0x1f8c02080710016 0x1e9a006c00b0daa))))))) (q (q (q (q (q (q (w 0xea42ad80a50226 0x100c012400f8002 0xc4c682728027 0x42001c00d0016) (w 0x413282170ac2 0x3620181c88017 0x128c0ae85131095 0x1e641a340118596)) (q (w 0x14402a8008804b 0x1060008238806f 0x8f2023c001046d 0x411840498002) (w 0x14600080a8809f 0x8ca02ac0010161 0x410d40598002 0x18e000821680bb))) (q (q (w 0x852032c0010431 0x43f540698002 0x1c600082ae80d7 0xe5a039c00106bd) (w 0x41e940758002 0x1fe00083ea80f3 0x10e2042c0010355 0x423c408b8002)) (q (w 0x246000841c811f 0x12d204cc0010955 0x40e0409d8002 0x28e00084be8143) (w 0x232052c00109c9 0x42ad408d8002 0x2a60008264814f 0x1b2055c0010305)))) (q (q (q (w 0x40d7406d8002 0x2be00080ee815b 0x6a058c0010285 0x40e1401b8002) (w 0x2de00081108167 0x1da05cc0010441 0x40fc40778002 0xa5c15281a08003)) (q (w 0x2ee0c489350ed2 0x13c3d183a90da9 0xa3c1c381f4817b 0x1eec27786550c3e) (w 0x57c02586190c22 0xa5433f875d0cea 0x1a6c3528657036e 0x17e433184290e82))) (q (q (w 0x1b1c16580f30a76 0x1b6447486c9038e 0x2f404486cf0dba 0x12e001854f08fe) (w 0x55405280570345 0x4432b82910076 0x17e4214874103d6 0xb2c099853b0cc6)) (q (w 0x1b6447486c90d8e 0x22402586cf0dba 0xc2a7847f017a 0x154c38740118da2) (w 0x1640cf404b8a8e 0x28c1dc800900ae 0x1f1c0cc887480b3 0x7ac02c8419071e))))) (q (q (q (q (w 0x2d42d7863f0496 0x4436d85690eee 0x3cc21486cf0752 0x1b44099803b011e) (w 0x17540e386dd0d92 0x14fc45d40598b4a 0x1e9c057848e8113 0xa442b4804f014e)) (q (w 0x16e400b88e90d8e 0x14ec1d48579126a 0x5e00184290db2 0x7ac2548053013d) (w 0x29446985f90012 0x16bc148863f0d36 0x1ddc25c80b50fc2 0x5c36f80110db6))) (q (q (w 0x20c2148133011e 0x1b7436c86c90596 0x12c02c86cf0da2 0x1b5c36a80030752) (w 0x23c3bf80088023 0x5c01f8832802f 0x1446f80510122 0x23c00740058266)) (q (w 0x16e4363800f8266 0x14ec00286df0af2 0x1b3c00182cb0db2 0x4436886d50dba) (w 0x1dc434140118dae 0x24400483b90182 0x15b4099808f102e 0x22025c3a90b4a)))) (q (q (q (w 0x218a02cc0a5010a 0x251c09687ad0122 0x31c2b681331376 0x102025c04b0752) (w 0x1b72020c0550162 0x1b5c36a80110096 0xcc01d81a28023 0x6c4090816b0266)) (q (w 0x11c04e800900ca 0x2ac05b80b1014a 0xc6056804f0062 0x24400480b10091) (w 0x15c0124033814a 0xec2cd8291014a 0x3435e83850e9a 0x23c20185790e96))) (q (q (w 0x11140f38354801b 0x15c3cc8017007e 0x5e04780a50066 0x24431805d01b9) (w 0x1dca012c3a90122 0x14c062816b00f6 0x2b400b8071004a 0x23c0a0858f0062)) (q (w 0x1dc02c40178266 0x2b4031856d0172 0x5c00686c88067 0x1b6429d80ad0266) (w 0x1b3c0a080310d8e 0x1b5c00880030066 0x5e1d48074801b 0x1b7c3a5800f0d91)))))) (q (q (q (q (q (w 0x1a6c3ae86c7002e 0x14ec2a384a90ae6 0x4ca007c0030db2 0x2d40ae86db11ca) (w 0x10a416b80fb04de 0x1a6c3ae86a70bf6 0x1b2200bc5470ae6 0x14ec2548017000a)) (q (w 0x184a002c0030db2 0x1b6c1b9846100fa 0x9c3bf82870842 0xea419e808f004a) (w 0x15cc34d875d0cfe 0x4cc29d85470952 0x100c2cb829d09b2 0x1b2400286df0af2))) (q (q (w 0x1d3400780df002e 0x14ec2a385730d3a 0x1600186d90952 0x304004808f0265) (w 0x15b40b182590192 0x14367809900c6 0x1b5436b800d0022 0x1b441340058dba)) (q (w 0x3636a8005028a 0xc1d4804f10ed 0x233c126824e801f 0x1b4403586df0d92) (w 0x275421088ab0046 0x1d4006808b110a 0x2d402788c90632 0xea405387a7118e)))) (q (q (q (w 0x4636980050abe 0x1b6c36380130d9d 0x8c009c6d10dbe 0x34047800b002f) (w 0x174400885c5000a 0x1b12005c6d3000a 0xb2c0ae8045009a 0x1b6c3678593093e)) (q (w 0x8c06b86d10db2 0x231c001800d000a 0x10c0008019003a 0x1d4053800f0fb2) (w 0x141d4855f009e 0x3e001800b067a 0x7ca008c0a9002d 0x4c2af80630002))) (q (q (w 0x1e400680230022 0x3c2e28003000a 0x1744005833d000a 0x636a86d7000a) (w 0x5bc4a740058296 0x614002400b8166 0x1ad41c78028801b 0x1cc43b81bd0f4e)) (q (w 0x104027807f014e 0x100c363400f8006 0x1b6404486c68023 0x1af43a680138006) (w 0x440008425119e 0x14a42c7852b001e 0x1b440a2806d0aea 0x1b3a007c00d000a))))) (q (q (q (q (w 0x140a28011811a 0x34c319400f801e 0xb2c12083ef0786 0xc36c401782ba) (w 0x118424f80168033 0x17ec00186d90db6 0x5e01188cf0d86 0x109400b84cd0021)) (q (w 0x34002800f0002 0x63688001131a 0x1b5c00085d10009 0x154425188f48003) (w 0x360278094800b 0x3e24d853b0135 0x10b404b83330029 0x24d400084530126))) (q (q (w 0x151c2b9869d0e9a 0x5605086d48023 0x3c00880390d8e 0x1a74277851d0e9a) (w 0x126c04085730ed2 0x14ec2a3800108a6 0x24a008c5790596 0x1b54363802101c2)) (q (w 0x3840c440178006 0x1b1c15386d50042 0x172436f8011002a 0xc00080190596) (w 0x1b2416780168023 0x151c00080a10d2a 0x440a386cf0daa 0x3c3c840118002)))) (q (q (q (w 0x21141ba842d0176 0xb3c3318769126a 0x215c34d875d0a3a 0x1d3403386a70c8e) (w 0x151c29d85730d3a 0x21a00ac0190af2 0x694122800f0426 0x1a9c2fd801501fe)) (q (w 0x1a743a680670a3a 0x1d7446782cb0af2 0x6429d85730d36 0x44030400f8a8e) (w 0x46000802f0002 0x1ba00ac02f0001 0x344c340178972 0x38c168401d8002))) (q (q (w 0x1aa40c482010043 0x1b1c00982a7080a 0x19fc3ae8585003a 0x1b2421586470e9a) (w 0x24d4353869d0d36 0x14ec2a88573001e 0x2cc36782cb0032 0x442f5857900d2)) (q (w 0xc940cc8818801f 0xf4051865901e2 0x400780e111d2 0x74364400f8006) (w 0x1a6c3ae85eb0fba 0x249a00ec5510ae6 0xb2c46786a90042 0xa9c07384050d3a))))))))) (q (q (q (q (w 0x1a6c3ae86a70c8e 0x1b6a010c5510ae6 0x2c0048201006a 0x6c02d804110ae) (w 0xff401086cf00c6 0x743638013080a 0x15e43ee80670d92 0x1a9c323800f0bd6)) (q (w 0x1d7433f869d0e9a 0x6429d85730d36 0x401780110aa2 0x3c40c9850c8013) (w 0x1cc32c86b509f2 0x17402880a3005a 0x23a42c7839f007a 0xc24c85eb01c2))) (q (q (w 0x44000800f0012 0x17ac00840038dba 0x233c217802a8013 0x12a42b9869b0eba) (w 0x442a880190a76 0x176c00b83548017 0x4a402f80370db6 0xff436280a30402)) (q (w 0x4c24a83f7080a 0x261c1cf800d0d8e 0x19fc35386470002 0x1a743a6857900ce) (w 0x1d7400487dd0d92 0x14ec25485730d36 0x215c00885510032 0x2c367400d8036)))) (q (q (w 0xa9c0c3400b809e 0x2c36786c7000a 0x4400c853b0952 0x243538647001a) (w 0x14ec00184a90ae6 0x5400885510032 0x600085cf0dba 0x436a801f0dc1)) (q (w 0x400340038dba 0x1b82001c6dd0006 0x185bd0002 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  intro h12 h28 h44 h76 h106 h120 h122 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have good : Claims4 f s2712254 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1220,Z2344,Z3495⟩,⟨Z385,Z1470,Z2601,Z3787⟩,⟨Z740,(R (R Z1631 u28 28) u64 64),(R Z2858 u117 117),Z3980⟩,⟨Z989,(R u101 Z1998 101),(R u57 Z3118 57),Z989⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1280 121),Z2382,Z3551⟩,⟨Z476,Z1512,Z2655,Z3861⟩,⟨Z797,(R Z1787 u33 33),(R u57 Z2927 57),Z4104⟩,⟨Z1039,(R u120 Z2056 120),Z3194,Z1039⟩⟩,⟨⟨(R u65 Z130 65),(R Z1362 u28 28),Z2417,Z3615⟩,⟨Z554,Z1550,Z2683,Z3885⟩,⟨Z922,(R Z1866 u108 108),(R u57 Z2953 57),Z922⟩,⟨(R u21 Z1085 21),Z2170,(R u128 (R u120 Z3298 120) 128),(R u21 Z1085 21)⟩⟩,⟨⟨Z261,Z1421,(R u57 Z2490 57),Z3690⟩,⟨Z672,Z1584,(R u120 Z2791 120),(R (R Z3939 u12 12) u76 76)⟩,⟨Z956,(R u101 Z1933 101),(R u121 Z3029 121),Z956⟩,⟨(R u85 Z1156 85),Z2276,Z3325,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u120 Z1227 120),(R u106 Z2356 106),Z3509⟩,⟨Z403,(R u85 Z1488 85),Z2630,Z3817⟩,⟨Z773,Z1724,(R u128 (R u120 Z2899 120) 128),Z4056⟩,⟨(R Z1010 u28 28),(R Z2032 u56 56),(R u121 Z3144 121),(R Z1010 u28 28)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1310 u28 28),Z2392,Z3569⟩,⟨(R u106 Z495 106),Z1517,Z2662,Z3866⟩,⟨Z812,Z1799,(R u121 Z2937 121),Z4125⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 (R u106 Z2093 106) 121),(R Z3233 u64 64),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z151,(R Z1366 u28 28),Z2425,Z3620⟩,⟨Z558,Z1559,Z2688,(R (R Z3919 u12 12) u76 76)⟩,⟨Z926,(R Z1870 u108 108),(R u57 Z3001 57),Z926⟩,⟨(R u85 Z1108 85),Z2214,(R u128 (R u120 Z3304 120) 128),(R u85 Z1108 85)⟩⟩,⟨⟨Z287,Z1427,Z2548,Z3747⟩,⟨Z689,Z1592,Z2799,Z3946⟩,⟨Z967,(R u101 Z1939 101),(R u121 Z3039 121),Z967⟩,⟨(R u85 Z1170 85),(R u101 Z2310 101),Z3333,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 Z1245 57),Z2365,Z3517⟩,⟨(R u1 Z415 1),Z1500,Z2642,Z3830⟩,⟨Z779,(R u106 Z1752 106),(R u57 Z2915 57),Z4063⟩,⟨(R Z1015 u28 28),Z2044,Z3166,(R Z1015 u28 28)⟩⟩,⟨⟨(R u1 Z104 1),Z1317,Z2401,Z3575⟩,⟨(R u106 Z505 106),Z1529,Z2675,Z3875⟩,⟨Z883,Z1809,(R u121 Z2942 121),Z4139⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z2106 121),(R u128 Z3240 128),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z174,Z1375,Z2432,Z3645⟩,⟨Z621,Z1566,(R u120 Z2692 120),(R (R Z3925 u12 12) u76 76)⟩,⟨(R Z932 u81 81),(R u101 Z1889 101),(R u57 Z3011 57),(R Z932 u81 81)⟩,⟨Z1128,(R Z2219 u108 108),(R u128 (R u120 Z3308 120) 128),Z1128⟩⟩,⟨⟨(R Z298 u69 69),Z1435,Z2565,Z3758⟩,⟨Z697,Z1598,Z2824,Z3960⟩,⟨Z971,(R u37 Z1969 37),(R u44 Z3060 44),Z971⟩,⟨Z1193,(R u101 Z2317 101),Z3372,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u121 Z1268 121),(R u106 Z2372 106),Z3524⟩,⟨(R u65 Z443 65),Z1506,Z2647,Z3854⟩,⟨Z786,(R u106 Z1756 106),(R u57 Z2922 57),Z4071⟩,⟨Z1023,(R u120 Z2049 120),(R Z3180 u64 64),Z1023⟩⟩,⟨⟨(R u65 Z125 65),(R Z1338 u122 122),Z2412,Z3608⟩,⟨Z531,Z1540,(R u120 Z2679 120),Z3880⟩,⟨Z903,(R Z1814 u97 97),(R u57 Z2947 57),Z4147⟩,⟨(R u21 Z1079 21),(R (R (R u106 Z2166 106) u108 108) u122 122),(R u128 Z3291 128),(R u21 Z1079 21)⟩⟩,⟨⟨Z186,Z1390,(R u44 Z2442 44),Z3665⟩,⟨Z648,Z1573,Z2771,(R (R Z3932 u12 12) u76 76)⟩,⟨Z943,(R u37 Z1910 37),(R u57 Z3015 57),Z943⟩,⟨(R u21 Z1140 21),(R u44 Z2228 44),Z3318,(R u21 Z1140 21)⟩⟩,⟨⟨Z335,(R Z1445 u76 76),(R Z2589 u122 122),Z3776⟩,⟨Z720,Z1606,(R u120 Z2838 120),Z3972⟩,⟨Z982,(R u101 Z1987 101),(R u57 Z3106 57),Z982⟩,⟨Z1213,Z2332,Z3427,Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u120 Z1224 120),Z2345,Z3500⟩,⟨Z400,(R u85 Z1475 85),Z2615,Z3789⟩,⟨Z746,(R (R Z1632 u28 28) u64 64),(R u128 (R u120 Z2887 120) 128),Z4050⟩,⟨Z990,Z2009,(R u121 Z3137 121),Z990⟩⟩,⟨⟨(R u65 Z71 65),(R Z1282 u81 81),Z2385,Z3563⟩,⟨(R (R Z481 u12 12) u42 42),Z1513,Z2656,Z3862⟩,⟨Z805,Z1796,(R u57 Z2929 57),Z4105⟩,⟨Z1040,(R u120 Z2057 120),(R Z3209 u122 122),Z1040⟩⟩,⟨⟨Z139,(R Z1363 u28 28),Z2420,Z3616⟩,⟨Z555,Z1552,(R u120 Z2684 120),Z3886⟩,⟨Z923,Z1867,(R u57 Z2955 57),Z923⟩,⟨(R u85 Z1103 85),(R u44 Z2179 44),(R u128 (R u120 Z3299 120) 128),(R u85 Z1103 85)⟩⟩,⟨⟨Z262,Z1422,(R u121 Z2516 121),Z3694⟩,⟨Z675,Z1585,(R u120 Z2792 120),Z3940⟩,⟨(R Z957 u17 17),(R u101 Z1936 101),(R u121 Z3036 121),(R Z957 u17 17)⟩,⟨(R u85 Z1166 85),(R u37 Z2278 37),Z3327,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨Z35,Z1235,Z2359,Z3510⟩,⟨Z404,(R u85 Z1490 85),Z2636,Z3820⟩,⟨Z775,(R (R Z1734 u33 33) u42 42),(R u128 (R u120 Z2903 120) 128),Z4057⟩,⟨(R Z1011 u28 28),(R Z2034 u56 56),(R u121 Z3150 121),(R Z1011 u28 28)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1311 u28 28),Z2394,Z3570⟩,⟨Z502,Z1518,Z2663,Z3868⟩,⟨Z817,Z1800,(R u121 Z2938 121),Z4126⟩,⟨(R u85 Z1060 85),(R u121 (R u106 Z2096 106) 121),(R Z3234 u64 64),(R u85 Z1060 85)⟩⟩,⟨⟨Z157,Z1369,Z2426,Z3639⟩,⟨(R Z559 u76 76),Z1560,Z2689,(R (R Z3922 u12 12) u76 76)⟩,⟨Z927,(R u37 Z1873 37),(R u57 Z3002 57),Z927⟩,⟨(R u85 Z1109 85),Z2215,(R u128 (R u120 Z3305 120) 128),(R u85 Z1109 85)⟩⟩,⟨⟨Z288,Z1429,Z2554,Z3749⟩,⟨Z690,Z1595,(R Z2804 u117 117),Z3952⟩,⟨Z968,Z1958,(R u121 Z3040 121),Z968⟩,⟨Z1182,(R u101 Z2311 101),Z3337,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u57 Z1248 57),(R u106 Z2366 106),Z3519⟩,⟨(R u65 Z434 65),Z1501,Z2643,Z3833⟩,⟨Z780,(R u106 Z1753 106),(R u57 Z2918 57),Z4064⟩,⟨Z1016,(R u120 Z2045 120),Z3175,Z1016⟩⟩,⟨⟨(R u65 Z116 65),Z1328,Z2402,Z3579⟩,⟨(R Z506 u76 76),Z1532,Z2676,Z3876⟩,⟨Z894,Z1810,(R u121 Z2943 121),Z4140⟩,⟨Z1076,(R u121 Z2109 121),(R u128 Z3241 128),Z1076⟩⟩,⟨⟨Z177,Z1384,Z2435,Z3649⟩,⟨Z622,Z1569,Z2693,(R (R Z3928 u12 12) u76 76)⟩,⟨(R Z934 u81 81),(R u101 Z1895 101),(R u57 Z3012 57),(R Z934 u81 81)⟩,⟨(R u21 Z1130 21),(R Z2220 u108 108),(R u128 (R u120 Z3310 120) 128),(R u21 Z1130 21)⟩⟩,⟨⟨Z305,Z1438,Z2566,Z3759⟩,⟨Z698,Z1599,Z2826,Z3963⟩,⟨Z972,(R u37 Z1970 37),(R (R Z3074 u28 28) u64 64),Z972⟩,⟨Z1199,(R u101 Z2320 101),Z3395,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u121 Z1271 121),(R u106 Z2373 106),Z3525⟩,⟨Z455,Z1507,Z2649,Z3858⟩,⟨Z787,(R u106 Z1758 106),(R u57 Z2923 57),Z4072⟩,⟨Z1029,Z2050,(R Z3181 u64 64),Z1029⟩⟩,⟨⟨(R u65 Z126 65),(R Z1339 u122 122),Z2413,Z3610⟩,⟨(R Z534 u12 12),Z1543,(R u120 Z2680 120),Z3881⟩,⟨(R Z906 u17 17),(R Z1817 u97 97),(R u57 Z2948 57),Z4151⟩,⟨(R u21 Z1080 21),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u128 (R u120 Z3292 120) 128),(R u21 Z1080 21)⟩⟩,⟨⟨(R Z188 u76 76),Z1391,(R u44 Z2448 44),Z3666⟩,⟨Z651,Z1574,Z2773,(R (R Z3933 u12 12) u76 76)⟩,⟨Z944,(R u37 Z1911 37),(R u121 Z3026 121),Z944⟩,⟨(R u21 Z1142 21),(R u44 Z2229 44),Z3321,(R u21 Z1142 21)⟩⟩,⟨⟨Z343,Z1447,(R Z2591 u122 122),Z3778⟩,⟨Z723,Z1608,(R u120 Z2839 120),Z3973⟩,⟨(R Z983 u81 81),(R u101 Z1995 101),(R u57 Z3111 57),(R Z983 u81 81)⟩,⟨(R u120 Z1215 120),Z2333,Z3456,(R u120 Z1215 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1225,Z2349,Z3501⟩,⟨Z401,(R u85 Z1481 85),Z2616,Z3810⟩,⟨Z747,Z1653,(R u128 (R u120 Z2890 120) 128),Z4053⟩,⟨Z993,Z2011,(R u121 Z3138 121),Z993⟩⟩,⟨⟨Z87,Z1288,Z2388,Z3564⟩,⟨Z491,Z1515,Z2657,Z3863⟩,⟨Z806,Z1797,(R u121 Z2935 121),Z4112⟩,⟨Z1041,(R u57 Z2080 57),Z3211,Z1041⟩⟩,⟨⟨Z141,(R Z1364 u28 28),Z2421,Z3617⟩,⟨Z556,Z1553,(R u120 Z2685 120),(R (R Z3895 u12 12) u76 76)⟩,⟨Z924,(R Z1868 u108 108),Z2999,Z924⟩,⟨(R u85 Z1104 85),Z2188,(R u128 (R u120 Z3301 120) 128),(R u85 Z1104 85)⟩⟩,⟨⟨(R Z270 u5 5),Z1424,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3703⟩,⟨Z684,Z1586,Z2796,Z3944⟩,⟨(R Z959 u17 17),(R u101 Z1937 101),(R u121 Z3037 121),(R Z959 u17 17)⟩,⟨(R u85 Z1167 85),(R u37 Z2287 37),Z3328,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z1239 57),(R u106 Z2361 106),Z3512⟩,⟨Z405,(R u85 Z1493 85),Z2639,Z3823⟩,⟨Z776,(R u106 Z1749 106),(R u120 Z2908 120),Z4058⟩,⟨(R Z1013 u28 28),Z2042,(R Z3155 u117 117),(R Z1013 u28 28)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1312 u28 28),Z2398,Z3572⟩,⟨(R u106 Z503 106),Z1519,Z2667,Z3873⟩,⟨Z818,Z1801,(R u121 Z2939 121),Z4133⟩,⟨(R u85 Z1062 85),(R u121 (R u106 Z2100 106) 121),(R Z3235 u64 64),(R u85 Z1062 85)⟩⟩,⟨⟨Z160,Z1372,Z2427,Z3641⟩,⟨(R Z560 u76 76),Z1562,(R u120 Z2690 120),(R (R Z3923 u12 12) u76 76)⟩,⟨Z929,(R u37 Z1879 37),(R u57 Z3003 57),Z929⟩,⟨(R u85 Z1110 85),(R Z2217 u108 108),(R u128 Z3306 128),(R u85 Z1110 85)⟩⟩,⟨⟨Z289,Z1431,Z2562,Z3752⟩,⟨Z694,Z1596,Z2806,Z3953⟩,⟨Z969,(R u37 Z1960 37),(R u121 Z3041 121),Z969⟩,⟨Z1187,(R u101 Z2313 101),Z3339,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u57 Z1251 57),(R u106 Z2367 106),Z3521⟩,⟨(R u65 Z437 65),Z1503,Z2644,Z3835⟩,⟨Z781,Z1754,(R u57 Z2919 57),Z4067⟩,⟨Z1017,Z2046,Z3178,Z1017⟩⟩,⟨⟨(R u65 Z117 65),(R Z1336 u122 122),Z2404,Z3591⟩,⟨Z512,Z1537,Z2677,Z3878⟩,⟨Z898,Z1811,(R u121 Z2944 121),Z4141⟩,⟨(R u21 Z1077 21),(R u106 Z2161 106),(R u128 Z3247 128),(R u21 Z1077 21)⟩⟩,⟨⟨Z180,Z1388,(R u44 Z2436 44),Z3661⟩,⟨Z645,Z1571,Z2753,(R (R Z3930 u12 12) u76 76)⟩,⟨Z936,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z3013 57),Z936⟩,⟨(R u21 Z1131 21),(R Z2221 u108 108),(R u128 Z3313 128),(R u21 Z1131 21)⟩⟩,⟨⟨Z331,(R Z1441 u76 76),Z2567,Z3762⟩,⟨Z718,Z1601,(R (R Z2829 u53 53) u56 56),Z3966⟩,⟨Z979,(R u37 Z1972 37),(R (R Z3102 u108 108) u122 122),Z979⟩,⟨(R Z1205 u56 56),Z2325,Z3412,(R Z1205 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u121 Z1274 121),(R u106 Z2374 106),Z3545⟩,⟨Z459,Z1510,Z2650,Z3859⟩,⟨Z791,(R Z1761 u97 97),(R u57 Z2924 57),Z4077⟩,⟨Z1037,(R u120 Z2053 120),(R Z3182 u64 64),Z1037⟩⟩,⟨⟨(R u65 Z128 65),(R Z1340 u122 122),Z2414,Z3613⟩,⟨Z550,Z1548,Z2681,Z3882⟩,⟨Z920,Z1818,(R u57 Z2950 57),Z4152⟩,⟨(R u21 Z1081 21),(R (R u106 Z2168 106) u122 122),(R u128 (R u120 Z3295 120) 128),(R u21 Z1081 21)⟩⟩,⟨⟨(R Z191 u76 76),Z1392,(R Z2459 u64 64),Z3668⟩,⟨Z657,Z1579,(R (R Z2776 u53 53) u56 56),(R (R Z3937 u12 12) u76 76)⟩,⟨Z945,(R u37 Z1913 37),(R u121 Z3027 121),Z945⟩,⟨(R u21 Z1144 21),(R u44 Z2231 44),Z3322,(R u21 Z1144 21)⟩⟩,⟨⟨Z369,(R u21 Z1449 21),(R Z2593 u122 122),Z3783⟩,⟨Z724,(R (R Z1628 u28 28) u64 64),(R u120 Z2842 120),Z3974⟩,⟨(R Z985 u81 81),(R u101 Z1996 101),(R u57 Z3112 57),(R Z985 u81 81)⟩,⟨(R u120 Z1218 120),Z2339,Z3467,(R u120 Z1218 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z1226 120),(R Z2351 u42 42),Z3505⟩,⟨Z402,(R u85 Z1482 85),Z2618,Z3816⟩,⟨Z759,Z1712,(R u128 (R u120 Z2893 120) 128),Z4055⟩,⟨Z1002,Z2026,(R u121 Z3143 121),Z1002⟩⟩,⟨⟨Z88,(R Z1309 u28 28),Z2390,Z3566⟩,⟨(R u106 Z492 106),Z1516,Z2661,Z3864⟩,⟨Z807,Z1798,(R u121 Z2936 121),Z4124⟩,⟨(R u21 Z1044 21),(R (R Z2086 u33 33) u42 42),(R Z3232 u64 64),(R u21 Z1044 21)⟩⟩,⟨⟨Z147,(R Z1365 u28 28),Z2424,Z3619⟩,⟨Z557,Z1557,(R u120 Z2686 120),(R (R Z3918 u12 12) u76 76)⟩,⟨Z925,(R Z1869 u108 108),(R u57 Z3000 57),Z925⟩,⟨(R u85 Z1107 85),Z2213,(R u128 Z3303 128),(R u85 Z1107 85)⟩⟩,⟨⟨Z284,Z1425,Z2541,Z3742⟩,⟨Z687,Z1591,Z2797,Z3945⟩,⟨(R Z962 u17 17),(R u101 Z1938 101),(R u121 Z3038 121),(R Z962 u17 17)⟩,⟨(R u85 Z1168 85),(R u101 Z2304 101),Z3331,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z1242 57),(R u106 Z2362 106),Z3515⟩,⟨(R u1 Z408 1),Z1496,Z2641,Z3825⟩,⟨Z777,Z1750,(R u57 Z2914 57),Z4062⟩,⟨(R Z1014 u28 28),(R u120 Z2043 120),Z3158,(R Z1014 u28 28)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1314 u28 28),Z2399,Z3574⟩,⟨(R u106 Z504 106),Z1527,(R u120 Z2674 120),Z3874⟩,⟨(R Z824 u76 76),Z1808,(R u121 Z2940 121),Z4134⟩,⟨(R u85 Z1066 85),(R u121 Z2102 121),(R Z3236 u64 64),(R u85 Z1066 85)⟩⟩,⟨⟨Z173,Z1373,Z2428,Z3644⟩,⟨Z618,Z1563,(R u120 Z2691 120),(R (R Z3924 u12 12) u76 76)⟩,⟨(R Z930 u81 81),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z3010 57),(R Z930 u81 81)⟩,⟨(R u85 Z1111 85),(R Z2218 u108 108),(R u128 (R u120 Z3307 120) 128),(R u85 Z1111 85)⟩⟩,⟨⟨Z292,Z1433,Z2563,Z3756⟩,⟨Z695,Z1597,Z2823,Z3959⟩,⟨Z970,(R u37 Z1961 37),Z3052,Z970⟩,⟨Z1190,(R u101 Z2316 101),Z3341,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z1265 121),(R u106 Z2368 106),Z3522⟩,⟨(R u65 Z440 65),Z1504,Z2645,Z3837⟩,⟨Z785,(R u106 Z1755 106),(R u57 Z2921 57),Z4070⟩,⟨Z1020,(R u120 Z2047 120),(R Z3179 u64 64),Z1020⟩⟩,⟨⟨(R u65 Z118 65),(R Z1337 u122 122),Z2409,Z3596⟩,⟨Z529,Z1538,(R u120 Z2678 120),Z3879⟩,⟨Z901,(R Z1813 u97 97),(R (R u121 Z2945 121) u122 122),Z4146⟩,⟨(R u21 Z1078 21),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3263,(R u21 Z1078 21)⟩⟩,⟨⟨Z183,Z1389,Z2439,Z3663⟩,⟨Z647,Z1572,Z2770,(R (R Z3931 u12 12) u76 76)⟩,⟨Z941,Z1905,(R u57 Z3014 57),Z941⟩,⟨(R u21 Z1133 21),Z2222,Z3317,(R u21 Z1133 21)⟩⟩,⟨⟨Z334,(R Z1443 u76 76),(R Z2588 u122 122),Z3763⟩,⟨Z719,Z1603,(R u120 Z2837 120),Z3969⟩,⟨Z980,(R u101 Z1986 101),Z3105,Z980⟩,⟨(R Z1206 u56 56),Z2329,Z3425,(R Z1206 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u121 Z1277 121),Z2379,Z3546⟩,⟨Z465,Z1511,Z2651,Z3860⟩,⟨Z793,Z1765,(R u57 Z2925 57),Z4078⟩,⟨Z1038,(R u120 Z2054 120),(R Z3184 u64 64),Z1038⟩⟩,⟨⟨(R u65 Z129 65),Z1341,Z2415,Z3614⟩,⟨Z551,Z1549,Z2682,Z3883⟩,⟨Z921,(R Z1865 u108 108),(R u57 Z2951 57),Z4153⟩,⟨(R u21 Z1083 21),(R (R (R u106 Z2169 106) u108 108) u122 122),(R u128 Z3297 128),(R u21 Z1083 21)⟩⟩,⟨⟨Z258,Z1393,(R Z2483 u108 108),Z3670⟩,⟨Z671,Z1580,(R u120 Z2790 120),(R (R Z3938 u12 12) u76 76)⟩,⟨Z954,(R u101 Z1932 101),(R u121 Z3028 121),Z954⟩,⟨(R u21 Z1145 21),(R u44 Z2240 44),Z3323,(R u21 Z1145 21)⟩⟩,⟨⟨Z377,(R u21 Z1461 21),Z2594,Z3784⟩,⟨Z731,(R (R Z1629 u28 28) u64 64),Z2850,Z3979⟩,⟨(R Z988 u81 81),(R u101 Z1997 101),(R u57 Z3117 57),(R Z988 u81 81)⟩,⟨Z1219,Z2343,Z3491,Z1219⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
