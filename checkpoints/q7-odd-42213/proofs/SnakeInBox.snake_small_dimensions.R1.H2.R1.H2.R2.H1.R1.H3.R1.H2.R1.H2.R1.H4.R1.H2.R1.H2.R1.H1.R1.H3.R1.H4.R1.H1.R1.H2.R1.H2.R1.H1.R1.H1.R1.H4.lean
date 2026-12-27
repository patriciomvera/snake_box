import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2755307 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3252619) (lf 286725) (lf 286725)) (lf 125905424130181) (lf 110514274869385) (lf 57731273269289)) (node (node (lf 92919001391241) (lf 109961632350236) (lf 92919001391241) (lf 92919001391241)) (lf 11611185293) (lf 53331750395977) (lf 2007251)) (node (node (lf 83417800140907063963435012) (lf 12080472116) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1556658) (lf 53332287348761) (lf 3383707)) (node (node (lf 85837127663781805736280084) (lf 15301836900) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 565315) (lf 69825364451359) (lf 3408201))) (node (node (node (lf 9463472261) (lf 3359103) (lf 9463472261) (lf 9463472261)) (lf 96218610196615) (lf 1925325) (lf 893035)) (node (node (lf 112710479126669) (lf 109961766567966) (lf 112710479126669) (lf 112710479126669)) (lf 12819226791) (lf 5839151123) (lf 7852564565)) (node (node (lf 117108525670533) (lf 15436636262) (lf 117108525670533) (lf 117108525670533)) (lf 4228341787) (lf 119311441666201) (lf 3408153)) (node (lf 86441664369572614550798358) (lf 97926090784102505085681668) (lf 12986944728738600517664) (lf 3424597))) (node (node (node (lf 4764852231) (lf 117657408552976) (lf 4764852231) (lf 4764852231)) (lf 97318121824393) (lf 14027432133) (lf 1067481769849749676)) (node (node (lf 82209907429028706310520840) (lf 14227767331) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 97318390276241) (lf 119311307530437) (lf 2056315)) (node (node (lf 1677893641) (lf 15772221512) (lf 1677893641) (lf 1677893641)) (lf 68723570745373) (lf 1810525) (lf 3309867)) (node (lf 53328528793629) (lf 47834058006599) (lf 130307497681093) (lf 3375457))) (node (node (node (lf 40133852209157) (lf 116558433779736) (lf 40133852209157) (lf 40133852209157)) (lf 1925293) (lf 5302181903) (lf 1007733)) (node (node (lf 10403094675) (lf 11275075624) (lf 10403094675) (lf 10403094675)) (lf 1466515) (lf 103367511432038939215151126) (lf 14093884496544902529086)) (node (node (lf 87421711769747) (lf 14362173526) (lf 87421711769747) (lf 87421711769747)) (lf 1564859) (lf 121510666338508) (lf 3195197)) (node (lf 725166411895472272) (lf 7896134315035445444742) (lf 108203214782563847118798886) (lf 3424615)))) (node (node (node (node (lf 9518817198302440767492) (lf 3449251) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229436549) (lf 119310502109321) (lf 66527500509225)) (node (node (lf 6198790635083801870468) (lf 125354795368476) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906218125) (lf 12396644407632502292496) (lf 1859795)) (node (node (lf 99516071190675) (lf 12080627764) (lf 99516071190675) (lf 99516071190675)) (lf 3557105689) (lf 53332287332425) (lf 3326223)) (node (node (lf 6936696433977169445004) (lf 15436021862) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1614019) (lf 105785658223678075989245982) (lf 3162443))) (node (node (node (lf 10000375941) (lf 3506559) (lf 10000375941) (lf 10000375941)) (lf 127004935774343) (lf 1794243) (lf 1941739)) (node (node (lf 25840603766799) (lf 125354929586206) (lf 25840603766799) (lf 25840603766799)) (lf 16040452239) (lf 14295916691) (lf 16443547829)) (node (node (lf 47830433718291) (lf 983107) (lf 47830433718291) (lf 47830433718291)) (lf 16845873339) (lf 119311240331416) (lf 3211553)) (node (lf 122606352326799) (lf 112713432342661) (lf 6913040483) (lf 3359063))) (node (node (node (lf 9597689991) (lf 15771762704) (lf 9597689991) (lf 9597689991)) (lf 792726454291169416) (lf 15906480325) (lf 69826438094895)) (node (node (lf 114908697059465) (lf 15435874339) (lf 114908697059465) (lf 114908697059465)) (lf 11879653521) (lf 134705007206597) (lf 8523833435)) (node (node (lf 119307280490633) (lf 117661971955796) (lf 119307280490633) (lf 119307280490633)) (lf 103916399665309) (lf 68725718605909) (lf 3211569)) (node (lf 53328528777233) (lf 56630687948871) (lf 9003074085041039229092) (lf 3490145))) (node (node (node (lf 79790579942186610048679940) (lf 126454038577176) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128655344124076) (lf 14966989007) (lf 974947)) (node (node (lf 1220629) (lf 15771959336) (lf 1220629) (lf 1220629)) (lf 4094074901) (lf 999917878962176198) (lf 3162371)) (node (node (lf 120407060603027) (lf 14362329174) (lf 120407060603027) (lf 120407060603027)) (lf 12819226783) (lf 1826911) (lf 3309887)) (node (lf 811043) (lf 44535120453701) (lf 131407143297191) (lf 3309933)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (lf 1026919682631049348) (lf 8560262138234951729288) (lf 15638257865)) (node (node (lf 15944059559941) (lf 10469965852) (lf 15944059559941) (lf 15944059559941)) (lf 4228259887) (lf 14027432081) (lf 2007157)) (node (node (lf 117110136283283) (lf 14228676692) (lf 117110136283283) (lf 117110136283283)) (lf 171527303921688) (lf 48933972287513) (lf 3227925)) (node (node (lf 8117414155484147122316) (lf 1925240) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1613893) (lf 122610177982622) (lf 3293515))) (node (node (node (lf 13221666949) (lf 86871082516496) (lf 13221666949) (lf 13221666949)) (lf 15503515783) (lf 6241787981) (lf 1941613)) (node (node (lf 96216999387271) (lf 10604183582) (lf 96216999387271) (lf 96216999387271)) (lf 26941055115281) (lf 1744981) (lf 8121147495)) (node (node (lf 47830836371475) (lf 1032259) (lf 47830836371475) (lf 47830836371475)) (lf 16845856923) (lf 14832853203) (lf 3227943)) (node (lf 999887088878043278) (lf 125908377247941) (lf 1876069) (lf 3490135))) (node (node (node (lf 13355835527) (lf 85772107743256) (lf 13355835527) (lf 13355835527)) (lf 1044931881915941000) (lf 15906480269) (lf 16040911055)) (node (node (lf 7674638247921714299016) (lf 1015843) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1466419) (lf 9003002018649834406036) (lf 68727732019293)) (node (node (lf 118757994471572) (lf 14227955796) (lf 118757994471572) (lf 118757994471572)) (lf 103915996946589) (lf 53332555767837) (lf 3424565)) (node (lf 10805829789) (lf 118211393167559) (lf 9003074085041038983332) (lf 3309923))) (node (node (node (lf 110511187370119) (lf 10201563160) (lf 110511187370119) (lf 110511187370119)) (lf 4094009381) (lf 13893165199) (lf 1007699)) (node (node (lf 29139004497941) (lf 12080144436) (lf 29139004497941) (lf 29139004497941)) (lf 134702322458773) (lf 122060220809414) (lf 3252619)) (node (node (lf 981886983952629915) (lf 1925216) (lf 981886983952629915) (lf 981886983952629915)) (lf 1564861) (lf 53332690001999) (lf 3178821)) (node (lf 55528894341157) (lf 57729796874309) (lf 1071984270166769830) (lf 3285391)))) (node (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (lf 56627600613383) (lf 12175328519692063703106) (lf 15638241449)) (node (node (lf 9887797121270329483268) (lf 92369580261406) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449600047) (lf 5839167571) (lf 8121131061)) (node (node (lf 99516071190661) (lf 1597536) (lf 99516071190661) (lf 99516071190661)) (lf 4228358203) (lf 66526963769369) (lf 3162391)) (node (node (lf 34636831121431) (lf 1925246) (lf 34636831121431) (lf 34636831121431)) (lf 46734143692805) (lf 53332690051105) (lf 3342673))) (node (node (node (lf 2617319431) (lf 9664225296) (lf 2617319431) (lf 2617319431)) (lf 89464347790445215167578120) (lf 7315497029) (lf 13429720636300764741676)) (node (node (lf 927837191354310790) (lf 12080021539) (lf 927837191354310790) (lf 927837191354310790)) (lf 11879702673) (lf 102762974726248130400632852) (lf 7986798679)) (node (node (lf 18143619768341) (lf 13422559304) (lf 18143619768341) (lf 18143619768341)) (lf 68723570860085) (lf 16846151899) (lf 3522857)) (node (lf 999903581552459918) (lf 8412634141899923931268) (lf 107598678076773038304280644) (lf 3490139))) (node (node (node (lf 40133315338247) (lf 98966247473176) (lf 40133315338247) (lf 40133315338247)) (lf 483375) (lf 7449747535) (lf 15906513073)) (node (node (lf 1204243) (lf 13087604776) (lf 1204243) (lf 1204243)) (lf 1482931) (lf 1761367) (lf 14020088513050138345532)) (node (node (lf 1269787) (lf 14228111444) (lf 1269787) (lf 1269787)) (lf 69823216607263) (lf 68725718556701) (lf 3309881)) (node (lf 88521223381137) (lf 127007083520135) (lf 57731273252903) (lf 3457381))) (node (node (node (lf 110510650499205) (lf 92369446043676) (lf 110510650499205) (lf 110510650499205)) (lf 11879686309) (lf 8781650092566125265038) (lf 679987)) (node (node (lf 46732801155093) (lf 117659824472116) (lf 46732801155093) (lf 46732801155093)) (lf 1098977826827436180) (lf 66526426882133) (lf 3416479)) (node (node (lf 33537319477275) (lf 126459138850916) (lf 33537319477275) (lf 33537319477275)) (lf 12685025441) (lf 53332689936415) (lf 3211591)) (node (lf 95119098552453) (lf 99135754527527676485877768) (lf 57731273498697) (lf 3359091))))) (node (node (node (node (node (lf 155655) (lf 3375481) (lf 155655) (lf 155655)) (lf 99517413499013) (lf 119311039013063) (lf 66527500738633)) (node (node (lf 110511187435657) (lf 116558702215196) (lf 110511187435657) (lf 110511187435657)) (lf 15906218149) (lf 53331750395921) (lf 2007219)) (node (node (lf 83418980732527781374738436) (lf 15772057652) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1458342) (lf 66526426882121) (lf 3260681)) (node (node (lf 85837127663781805736230924) (lf 15301853284) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 581699) (lf 69825364418639) (lf 3424585))) (node (node (node (lf 10000343173) (lf 3383707) (lf 10000343173) (lf 10000343173)) (lf 127005338443943) (lf 1695939) (lf 909419)) (node (node (lf 95118293049477) (lf 116558836432926) (lf 95118293049477) (lf 95118293049477)) (lf 11745419407) (lf 102157552558725185994768402) (lf 7852564533)) (node (node (lf 117110136348821) (lf 1925187) (lf 117110136348821) (lf 117110136348821)) (lf 94905178124558541550665754) (lf 119311307448473) (lf 3522841)) (node (lf 86441664369572614550798350) (lf 97926681079912863791333380) (lf 12986944728738600452128) (lf 3473749))) (node (node (node (lf 2617434119) (lf 9664462864) (lf 2617434119) (lf 2617434119)) (lf 128104447402121) (lf 14832771277) (lf 1957999)) (node (node (lf 82209907429036952849072140) (lf 14362001443) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11879686289) (lf 121510599237829) (lf 8523849851)) (node (node (lf 84628054144109948558278664) (lf 13422755912) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 11658617006051033448476) (lf 53332555817045) (lf 3326251)) (node (lf 53328528793625) (lf 56630151028807) (lf 125909316706469) (lf 3408225))) (node (node (node (lf 40133852274697) (lf 117657945423896) (lf 40133852274697) (lf 40133852274697)) (lf 1532079) (lf 7449731087) (lf 958563)) (node (node (lf 12013707411) (lf 125355600674856) (lf 12013707411) (lf 12013707411)) (lf 1482805) (lf 103367511405016791359471638) (lf 14093884496544902398014)) (node (node (lf 102815008792731) (lf 15772336214) (lf 102815008792731) (lf 102815008792731)) (lf 12819325087) (lf 121510666338460) (lf 3309885)) (node (lf 303139) (lf 8486430125394151096454) (lf 108203214755541699262988326) (lf 3457383)))) (node (node (node (node (lf 1106053) (lf 3473785) (lf 1106053) (lf 1106053)) (lf 810742502202318980) (lf 8560262142083443769540) (lf 15638257893)) (node (node (lf 7379382255801213173892) (lf 126454307012636) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8707709976289488437388) (lf 14027448521) (lf 1859763)) (node (node (lf 117108257235091) (lf 13422362691) (lf 117108257235091) (lf 117108257235091)) (lf 8120606761) (lf 66526963769429) (lf 3522833)) (node (node (lf 8117288054694580748428) (lf 15436054630) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1630403) (lf 122610245099679) (lf 3195211))) (node (node (node (lf 11074117765) (lf 3539327) (lf 11074117765) (lf 11074117765)) (lf 11745419399) (lf 1925339) (lf 1958123)) (node (node (lf 43432789811215) (lf 126454441230366) (lf 43432789811215) (lf 43432789811215)) (lf 8781505959783715618958) (lf 14698602707) (lf 16443416757)) (node (node (lf 17044108140551) (lf 1597560) (lf 17044108140551) (lf 17044108140551)) (lf 12819325083) (lf 1794139) (lf 3244321)) (node (lf 122608365609119) (lf 125908377215173) (lf 106993846205060452603936802) (lf 3408215))) (node (node (node (lf 11208302727) (lf 9664659472) (lf 11208302727) (lf 11208302727)) (lf 1044931881915957412) (lf 13758931085) (lf 13503584176538450182222)) (node (node (lf 114909770817673) (lf 876579) (lf 114909770817673) (lf 114909770817673)) (lf 1450153) (lf 134704470204565) (lf 8523833403)) (node (node (lf 119307817394313) (lf 14227865684) (lf 119307817394313) (lf 119307817394313)) (lf 12685058221) (lf 51133398294557) (lf 3309875)) (node (lf 53328528744465) (lf 56630687883271) (lf 8707908163813707907236) (lf 3514795))) (node (node (node (lf 84122371432583) (lf 10201423896) (lf 84122371432583) (lf 84122371432583)) (lf 1417261) (lf 14027448463) (lf 974931)) (node (node (lf 46730922074131) (lf 11275272232) (lf 46730922074131) (lf 46730922074131)) (lf 3557072917) (lf 122060287959250) (lf 3187075)) (node (node (lf 102815008776339) (lf 15301640288) (lf 102815008776339) (lf 102815008776339)) (lf 12819226783) (lf 53332690034775) (lf 3326271)) (node (lf 1351717) (lf 57729259987013) (lf 1071984270166999238) (lf 3342701)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (lf 1368103) (lf 8560262142083443769480) (lf 15638257833)) (node (node (lf 24740152582149) (lf 10469998620) (lf 24740152582149) (lf 24740152582149)) (lf 7449485359) (lf 14027399313) (lf 8389599349)) (node (node (lf 86321931657349) (lf 14362001475) (lf 86321931657349) (lf 86321931657349)) (lf 171531867422760) (lf 66526426865689) (lf 3277077)) (node (node (lf 8117414157133615890572) (lf 1015915) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 46734412161093) (lf 122610177917086) (lf 3342667))) (node (node (node (lf 13221798021) (lf 9663963152) (lf 13221798021) (lf 13221798021)) (lf 1035923583082487942) (lf 7315529805) (lf 68726792429645)) (node (node (lf 96217938927759) (lf 10604216350) (lf 96217938927759) (lf 96217938927759)) (lf 1369121227842879528) (lf 51132995510293) (lf 8121147479)) (node (node (lf 47830836371463) (lf 1597566) (lf 47830836371463) (lf 47830836371463)) (lf 9224227824150620029082) (lf 16846135515) (lf 3309863)) (node (lf 999903581619609754) (lf 125907840311429) (lf 59930162520133) (lf 3359067))) (node (node (node (lf 13356032135) (lf 86871619387416) (lf 13356032135) (lf 13356032135)) (lf 385069) (lf 1695823) (lf 16040911023)) (node (node (lf 7674638256168252850316) (lf 1032227) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3959857203) (lf 9002984002601856041108) (lf 14020088513050675347548)) (node (node (lf 118757524668552) (lf 15772319828) (lf 118757524668552) (lf 118757524668552)) (lf 851282596235411612) (lf 68725987057741) (lf 3506485)) (node (lf 88521357598865) (lf 127007486189767) (lf 1892455) (lf 3342691))) (node (node (node (lf 110512261111943) (lf 10201579544) (lf 110512261111943) (lf 110512261111943)) (lf 7315234853) (lf 16040845519) (lf 1007667)) (node (node (lf 46731190542357) (lf 13087703092) (lf 46731190542357) (lf 46731190542357)) (lf 846776247694688404) (lf 1777753) (lf 3293443)) (node (node (lf 981886983818403986) (lf 983136) (lf 981886983818403986) (lf 981886983818403986)) (lf 12819243169) (lf 69825498701911) (lf 3227973)) (node (lf 55528894275589) (lf 99135754527527676485877828) (lf 1071983720075411622) (lf 3309935)))) (node (node (node (node (lf 2483101701) (lf 3441021) (lf 2483101701) (lf 2483101701)) (lf 10846892702916925472774) (lf 1695949) (lf 128108474212521)) (node (node (lf 86321394720901) (lf 98966650126366) (lf 86321394720901) (lf 86321394720901)) (lf 91277957943850287122137102) (lf 6107603027) (lf 8389566565)) (node (node (lf 117108257235077) (lf 15301640259) (lf 117108257235077) (lf 117108257235077)) (lf 4094124083) (lf 66526426767385) (lf 3211543)) (node (node (lf 34636696870935) (lf 1015928) (lf 34636696870935) (lf 34636696870935)) (lf 55530236715013) (lf 53332689952801) (lf 3277139))) (node (node (node (lf 4764803079) (lf 13087408144) (lf 4764803079) (lf 4764803079)) (lf 97318121824421) (lf 5167947789) (lf 13429788191944845393964)) (node (node (lf 1187857) (lf 548899) (lf 1187857) (lf 1187857)) (lf 1450159) (lf 102762974708232082422267924) (lf 8121147497)) (node (node (lf 1677910037) (lf 125357748158536) (lf 1677910037) (lf 1677910037)) (lf 68723570860061) (lf 14967070875) (lf 3162411)) (node (lf 1318945) (lf 8412670170696942895236) (lf 107598678076773038304280612) (lf 3277149))) (node (node (node (lf 40133852209159) (lf 10201096216) (lf 40133852209159) (lf 40133852209159)) (lf 10994736881380318609442) (lf 5436465167) (lf 1908945)) (node (node (lf 1543675923) (lf 109962437656616) (lf 1543675923) (lf 1543675923)) (lf 12550840499) (lf 48934106587159) (lf 114852565098911132447113276)) (node (node (lf 17044376608787) (lf 14362083414) (lf 17044376608787) (lf 17044376608787)) (lf 1432179320012783646) (lf 105181121531399715726917660) (lf 3326265)) (node (lf 10805813401) (lf 127008023109831) (lf 61029808365639) (lf 3506533))) (node (node (node (lf 92919001325701) (lf 98966515908636) (lf 92919001325701) (lf 92919001325701)) (lf 12685025453) (lf 1712209) (lf 111830139851395718072385586)) (node (node (lf 46731190509573) (lf 12080382004) (lf 46731190509573) (lf 46731190509573)) (lf 9002857884217955877012) (lf 48934106603545) (lf 3449251)) (node (node (lf 33537319477269) (lf 15301697636) (lf 33537319477269) (lf 33537319477269)) (lf 1548449) (lf 69825498701855) (lf 3227975)) (node (lf 125905692598437) (lf 99135754527527676485861384) (lf 57731273498665) (lf 3391859))))) (node (node (node (node (node (lf 286727) (lf 3408249) (lf 286727) (lf 286727)) (lf 125906229502117) (lf 114912455614601) (lf 66527500738601)) (node (node (lf 110512261177481) (lf 117658213859356) (lf 110512261177481) (lf 110512261177481)) (lf 12684992653) (lf 53331750363153) (lf 2056419)) (node (node (lf 83418980840616371454885892) (lf 12080578612) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1556646) (lf 48934106505241) (lf 3178765)) (node (node (lf 88521223397525) (lf 15435915366) (lf 88521223397525) (lf 88521223397525)) (lf 680003) (lf 69825364418591) (lf 3457353))) (node (node (node (lf 11074084997) (lf 3408255) (lf 11074084997) (lf 11074084997)) (lf 11342766215) (lf 1794255) (lf 876643)) (node (node (lf 918828891648401540) (lf 117658348077086) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819226767) (lf 14430150867) (lf 7852433461)) (node (node (lf 117110136283269) (lf 1597547) (lf 117110136283269) (lf 117110136283269)) (lf 12819341499) (lf 119311374647496) (lf 3522845)) (node (lf 86441664369572614550765582) (lf 117111747322053) (lf 12986944728738332016672) (lf 3490133))) (node (node (node (lf 4764917767) (lf 125353990062096) (lf 4764917767) (lf 4764917767)) (lf 97318121808009) (lf 15906513101) (lf 69826438291535)) (node (node (lf 82209907429036952849072136) (lf 786467) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1450157) (lf 134704738771141) (lf 8389615707)) (node (node (lf 88520954912905) (lf 13422788680) (lf 88520954912905) (lf 88520954912905)) (lf 12685107381) (lf 68725987057755) (lf 3522863)) (node (lf 53328528793617) (lf 56630687899719) (lf 128108474179749) (lf 3440993))) (node (node (node (lf 40134926016521) (lf 10201333784) (lf 40134926016521) (lf 40134926016521)) (lf 1925295) (lf 100949364644900102929432590) (lf 958547)) (node (node (lf 14161191059) (lf 126455112319016) (lf 14161191059) (lf 14161191059)) (lf 4094074931) (lf 103367511432038939215052822) (lf 14093884496544365527102)) (node (node (lf 120407194837147) (lf 14362280022) (lf 120407194837147) (lf 120407194837147)) (lf 1564847) (lf 121510666272924) (lf 3326269)) (node (lf 319523) (lf 8486466157489704943750) (lf 108203214782563297027211302) (lf 3178861)))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 1204357) (lf 1204357)) (lf 1026915284316102788) (lf 7969930299079227113608) (lf 128108608659657)) (node (node (lf 7379454313395251101828) (lf 10469859356) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1433647) (lf 14027448465) (lf 1728691)) (node (node (lf 99516339626131) (lf 13423370312) (lf 99516339626131) (lf 99516339626131)) (lf 8120606745) (lf 53332287332377) (lf 3358995)) (node (node (lf 8117414157133615939732) (lf 15436071014) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1728707) (lf 122609976598687) (lf 3244363))) (node (node (node (lf 13221601413) (lf 83572547584016) (lf 13221601413) (lf 13221601413)) (lf 15503581351) (lf 1053962173398220994) (lf 1925347)) (node (node (lf 9961593105864873598982) (lf 10604077086) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1450033) (lf 14430134419) (lf 134705476960436)) (node (node (lf 47830836387863) (lf 1015875) (lf 47830836387863) (lf 47830836387863)) (lf 16845889723) (lf 104576584825608357357961242) (lf 3326241)) (node (lf 122606218076303) (lf 117111478853765) (lf 15504023779) (lf 3424599))) (node (node (node (lf 13355786375) (lf 9664692240) (lf 13355786375) (lf 13355786375)) (lf 1044928033423917192) (lf 15906611405) (lf 13503516619794991923246)) (node (node (lf 6493974569610265067656) (lf 1925155) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879653521) (lf 9003002018649834406084) (lf 16846119099)) (node (node (lf 87971199090824) (lf 125358553464916) (lf 87971199090824) (lf 87971199090824)) (lf 12685058205) (lf 53332555767885) (lf 3326259)) (node (lf 10625473221738958618640) (lf 98530627489893313900199942) (lf 9003056068993060733092) (lf 3539297))) (node (node (node (lf 110510650499207) (lf 15771828248) (lf 110510650499207) (lf 110510650499207)) (lf 4094042157) (lf 14966972615) (lf 974899)) (node (node (lf 46731190509587) (lf 11275305000) (lf 46731190509587) (lf 46731190509587)) (lf 33538661720085) (lf 118761685926086) (lf 3195139)) (node (node (lf 120407194820755) (lf 15435874400) (lf 120407194820755) (lf 120407194820755)) (lf 12819341489) (lf 69825498701915) (lf 3350935)) (node (lf 29139809902597) (lf 40136939708425) (lf 1071984270166999206) (lf 3211631)))) (node (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (lf 25841275035655) (lf 8560262142083443753096) (lf 128108608430249)) (node (node (lf 24740957921293) (lf 10470015004) (lf 24740957921293) (lf 24740957921293)) (lf 4228243495) (lf 941365585509941392) (lf 8121131109)) (node (node (lf 99516339658901) (lf 14362894422) (lf 99516339658901) (lf 99516339658901)) (lf 171531867324440) (lf 66526963769417) (lf 3293461)) (node (node (lf 1302559) (lf 1925244) (lf 1302559) (lf 1302559)) (lf 55530505183301) (lf 122609909481630) (lf 3359055))) (node (node (node (lf 1105927) (lf 92368640737296) (lf 1105927) (lf 1105927)) (lf 1384489) (lf 5436448781) (lf 68726792429613)) (node (node (lf 113810124972175) (lf 10604232734) (lf 113810124972175) (lf 113810124972175)) (lf 1369121227842879504) (lf 102762974726248130400632900) (lf 8523800679)) (node (node (lf 10256524826167014998022) (lf 116561655005256) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1548349) (lf 14832853147) (lf 3326247)) (node (lf 8191210140627843104910) (lf 125908377182341) (lf 59930430971973) (lf 3391835))) (node (node (node (lf 1122313) (lf 10200834072) (lf 1122313) (lf 1122313)) (lf 368675) (lf 5436465223) (lf 1076488969238724782)) (node (node (lf 7674638256168252850312) (lf 98967321215016) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3557187603) (lf 9003002017000365523092) (lf 14020088513050675347516)) (node (node (lf 118757994471560) (lf 14228062292) (lf 118757994471560) (lf 118757994471560)) (lf 1564735) (lf 68725987057693) (lf 3522869)) (node (lf 10805829785) (lf 127008023060679) (lf 61029942616135) (lf 3391845))) (node (node (node (lf 84122371432581) (lf 86871887822876) (lf 84122371432581) (lf 84122371432581)) (lf 4094009357) (lf 14966972559) (lf 811091)) (node (node (lf 29138736029701) (lf 109963242962996) (lf 29138736029701) (lf 29138736029701)) (lf 1098981675319574692) (lf 53332287348821) (lf 3326211)) (node (node (lf 981886983952621714) (lf 1015904) (lf 981886983952621714) (lf 981886983952621714)) (lf 1564849) (lf 53332690001951) (lf 3342661)) (node (lf 88255274414894044026257412) (lf 99135164195684672269221896) (lf 1908841) (lf 3342703)))) (node (node (node (node (lf 2483200005) (lf 3506557) (lf 2483200005) (lf 2483200005)) (lf 10847144907794593103878) (lf 1679555) (lf 15638012073)) (node (node (lf 95117487743109) (lf 10603749406) (lf 95117487743109) (lf 95117487743109)) (lf 11879702695) (lf 5704933395) (lf 8389566549)) (node (node (lf 117110136316053) (lf 15302418532) (lf 117110136316053) (lf 117110136316053)) (lf 4094124059) (lf 119311441764553) (lf 3326231)) (node (node (lf 34636696870927) (lf 1032312) (lf 34636696870927) (lf 34636696870927)) (lf 55531042086981) (lf 12986944728738600517712) (lf 3375445))) (node (node (node (lf 1543626759) (lf 109960827043856) (lf 1543626759) (lf 1543626759)) (lf 92919941079177) (lf 7315628109) (lf 15906676941)) (node (node (lf 82208726765350394861289480) (lf 1597475) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 11879702673) (lf 102762974726246480931749908) (lf 8121032793)) (node (node (lf 18143619768329) (lf 126457259802696) (lf 18143619768329) (lf 18143619768329)) (lf 68723570810925) (lf 16846119067) (lf 3195179)) (node (lf 18144022470681) (lf 8412670172895966150788) (lf 107598678058756990325784612) (lf 3211615))) (node (node (node (lf 40134925950983) (lf 13087473688) (lf 40134925950983) (lf 40134925950983)) (lf 1433773) (lf 6375989319) (lf 1071986469257216176)) (node (node (lf 3422724115) (lf 116559507521576) (lf 3422724115) (lf 3422724115)) (lf 12148170899) (lf 103367511432038939215151174) (lf 14020088509751603462204)) (node (node (lf 32437673631771) (lf 125358687682646) (lf 32437673631771) (lf 32437673631771)) (lf 1432213954964701214) (lf 121510733455517) (lf 3359035)) (node (lf 10805813393) (lf 118211393151111) (lf 61029808136231) (lf 3359079))) (node (node (node (lf 110511187370117) (lf 10469531676) (lf 110511187370117) (lf 110511187370117)) (lf 11879686285) (lf 53331750412361) (lf 2056437)) (node (node (lf 46732801187861) (lf 125356405981236) (lf 46732801187861) (lf 46732801187861)) (lf 1098981675319459988) (lf 53332287348809) (lf 3514795)) (node (node (lf 33537050976269) (lf 15772450916) (lf 33537050976269) (lf 33537050976269)) (lf 104466222547104) (lf 69825364451415) (lf 3342663)) (node (lf 99517145063557) (lf 119310502125765) (lf 66527500755017) (lf 3424627))))) (node (node (node (node (node (lf 286739) (lf 3424633) (lf 286739) (lf 286739)) (lf 125905692565637) (lf 119310502125705) (lf 57731139051561)) (node (node (lf 110512261243017) (lf 10469769244) (lf 110512261243017) (lf 110512261243017)) (lf 15906349229) (lf 12396576851988690042896) (lf 2056371)) (node (node (lf 86321931657363) (lf 12080611380) (lf 86321931657363) (lf 86321931657363)) (lf 12752142502) (lf 66526426882073) (lf 3195149)) (node (node (lf 103914386137229) (lf 15772467302) (lf 103914386137229) (lf 103914386137229)) (lf 811075) (lf 69825364353055) (lf 3490121))) (node (node (node (lf 13221568645) (lf 3441023) (lf 13221568645) (lf 13221568645)) (lf 15503532199) (lf 1925327) (lf 1007723)) (node (node (lf 918828892453707908) (lf 10603986974) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040583343) (lf 14698586323) (lf 16443547861)) (node (node (lf 7822230220957683957892) (lf 1925315) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12685107355) (lf 119311374549144) (lf 3522847)) (node (lf 122606352326811) (lf 125907840344261) (lf 12986944727638820388896) (lf 3539285))) (node (node (node (lf 4765048839) (lf 126453501706256) (lf 4765048839) (lf 4765048839)) (lf 128104447385737) (lf 14832738501) (lf 69826438291503)) (node (node (lf 114908697059469) (lf 15301640227) (lf 114908697059469) (lf 114908697059469)) (lf 11879686289) (lf 119311307415701) (lf 8389615675)) (node (node (lf 119307817394325) (lf 13422805064) (lf 119307817394325) (lf 119307817394325)) (lf 12685107357) (lf 53332555816989) (lf 3178801)) (node (lf 53328528777241) (lf 47833655336967) (lf 9003074085041039229124) (lf 3473761))) (node (node (node (lf 40134926082057) (lf 125354526933016) (lf 40134926082057) (lf 40134926082057)) (lf 1925307) (lf 14027448519) (lf 1007735)) (node (node (lf 945853788618653843) (lf 11275165736) (lf 945853788618653843) (lf 945853788618653843)) (lf 33538661834773) (lf 122610110881991) (lf 14093884494345342271550)) (node (node (lf 102814874558611) (lf 14362312790) (lf 102814874558611) (lf 102814874558611)) (lf 1564831) (lf 121510263619740) (lf 3211583)) (node (lf 417827) (lf 1646665) (lf 128108608413863) (lf 3260781)))) (node (node (node (node (lf 1597573) (lf 3539321) (lf 1597573) (lf 1597573)) (lf 1026919682362613892) (lf 8560226109437932765320) (lf 128108608659625)) (node (node (lf 1155085) (lf 15771861020) (lf 1155085) (lf 1155085)) (lf 3288719399) (lf 14027432137) (lf 1126034062429536434)) (node (node (lf 117108525670547) (lf 14227767363) (lf 117108525670547) (lf 117108525670547)) (lf 8120508441) (lf 66526426865737) (lf 3178773)) (node (node (lf 8117414157133615939724) (lf 983147) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1859779) (lf 122610177982670) (lf 3260747))) (node (node (node (lf 11074183301) (lf 85771570872336) (lf 11074183301) (lf 11074183301)) (lf 127005338427527) (lf 5436448837) (lf 2056427)) (node (node (lf 87420906365063) (lf 15771877406) (lf 87420906365063) (lf 87420906365063)) (lf 26941189333009) (lf 14698569875) (lf 8523817079)) (node (node (lf 47830433718279) (lf 1597564) (lf 47830433718279) (lf 47830433718279)) (lf 12550824091) (lf 14967087323) (lf 3326245)) (node (lf 855771900802187406) (lf 125907571875973) (lf 1053968771944571074) (lf 3473751))) (node (node (node (lf 11208351879) (lf 9664708624) (lf 11208351879) (lf 11208351879)) (lf 1044931881915957384) (lf 14832738445) (lf 13503584176538449985582)) (node (node (lf 7674566190327676371080) (lf 983075) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1450129) (lf 8117540287063797563540) (lf 138004414546106)) (node (node (lf 972865490711117960) (lf 126458065109076) (lf 972865490711117960) (lf 972865490711117960)) (lf 12684992669) (lf 68725987057749) (lf 3391797)) (node (lf 88521357631641) (lf 98531217785703672605851654) (lf 9003074083391570215076) (lf 3228003))) (node (node (node (lf 92919001325703) (lf 10201530392) (lf 92919001325703) (lf 92919001325703)) (lf 7315267629) (lf 16040714439) (lf 1007715)) (node (node (lf 46732801122323) (lf 11275321384) (lf 46732801122323) (lf 46732801122323)) (lf 93091568025196665124454420) (lf 122060287959238) (lf 3227907)) (node (node (lf 837756402579759250) (lf 876640) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819341473) (lf 53332690034719) (lf 3547567)) (node (lf 55528894308389) (lf 57729796874311) (lf 1044962122311188646) (lf 3244399)))) (node (node (node (node (lf 106662426886276) (lf 3391869) (lf 106662426886276) (lf 106662426886276)) (lf 56628003282983) (lf 647245) (lf 15638241481)) (node (node (lf 42333143965709) (lf 10603487262) (lf 42333143965709) (lf 42333143965709)) (lf 7449468967) (lf 1728595) (lf 8121131093)) (node (node (lf 117108525703317) (lf 786499) (lf 117108525703317) (lf 117108525703317)) (lf 1531963) (lf 53332287234073) (lf 3326229)) (node (node (lf 34636831121435) (lf 1032299) (lf 34636831121435) (lf 34636831121435)) (lf 55531042054213) (lf 53332690051153) (lf 3178833))) (node (node (node (lf 1543577607) (lf 98965710602256) (lf 1543577607) (lf 1543577607)) (lf 22542605918217) (lf 6241755205) (lf 68726792233005)) (node (node (lf 927837190414786694) (lf 11274616867) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879702697) (lf 102762089264516544363790356) (lf 8523800663)) (node (node (lf 1253401) (lf 117661166649416) (lf 1253401) (lf 1253401)) (lf 33539064504349) (lf 14967070931) (lf 3375401)) (node (lf 999903581619609742) (lf 7822338331541218279556) (lf 59930162274341) (lf 3440987))) (node (node (node (lf 22541129293831) (lf 92369177608216) (lf 22541129293831) (lf 22541129293831)) (lf 483373) (lf 6376005711) (lf 1958125)) (node (node (lf 7674638256168252833928) (lf 11274838056) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11289668610479358230546) (lf 9003002018649834291348) (lf 14020088513050675216444)) (node (node (lf 972865490711117960) (lf 14228095060) (lf 972865490711117960) (lf 972865490711117960)) (lf 69823216705567) (lf 68725718556749) (lf 3211577)) (node (lf 10805829777) (lf 118210990497927) (lf 61029942616103) (lf 3424613))) (node (node (node (lf 92918464454789) (lf 10469269532) (lf 92918464454789) (lf 92918464454789)) (lf 7315365933) (lf 16040714383) (lf 811059)) (node (node (lf 46730922074117) (lf 116560312827956) (lf 46730922074117) (lf 46730922074117)) (lf 1098981675319574676) (lf 48934106603593) (lf 3350935)) (node (node (lf 1286173) (lf 1032288) (lf 1286173) (lf 1286173)) (lf 1564833) (lf 69825498701903) (lf 3162439)) (node (lf 99517413531813) (lf 99135754527523827993837576) (lf 66527500755045) (lf 3482023)))) (node (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (lf 11745435815) (lf 1794253) (lf 1925227)) (node (node (lf 95118293082253) (lf 13087522846) (lf 95118293082253) (lf 95118293082253)) (lf 12819243183) (lf 6107619411) (lf 8389566517)) (node (node (lf 99516339626117) (lf 15435874371) (lf 99516339626117) (lf 99516339626117)) (lf 4228341811) (lf 119311441764505) (lf 3375385)) (node (node (lf 34636696838159) (lf 1032316) (lf 34636696838159) (lf 34636696838159)) (lf 55531042021381) (lf 106389051217826615441096736) (lf 3391829))) (node (node (node (lf 2617368583) (lf 116557896908816) (lf 2617368583) (lf 2617368583)) (lf 128104447402149) (lf 7315496973) (lf 15906676909)) (node (node (lf 82209907356971112272592904) (lf 13422362659) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 11879686313) (lf 102762974726248130400518164) (lf 13872496543863466164312)) (node (node (lf 2214797335) (lf 13422649416) (lf 2214797335) (lf 2214797335)) (lf 68723570810909) (lf 9224371956933029675162) (lf 3244331)) (node (lf 18144022470673) (lf 1630279) (lf 107598678076773038304034852) (lf 3318163))) (node (node (node (lf 13745036271621) (lf 109961363914776) (lf 13745036271621) (lf 13745036271621)) (lf 1532077) (lf 7449731143) (lf 974965)) (node (node (lf 82814444134824463330082835) (lf 117659019165736) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1532083) (lf 103366625961301253300994070) (lf 14093884496544902529118)) (node (node (lf 50029859676187) (lf 126458199326806) (lf 50029859676187) (lf 50029859676187)) (lf 1432213954964602910) (lf 121510330736797) (lf 3178813)) (node (lf 10805780625) (lf 127008023044231) (lf 108203214782563847118798918) (lf 3408231))) (node (node (node (lf 110512261111941) (lf 13087506460) (lf 110512261111941) (lf 110512261111941)) (lf 12684992677) (lf 53331750412305) (lf 2007267)) (node (node (lf 46732801122309) (lf 126455917625396) (lf 46732801122309) (lf 46732801122309)) (lf 12752142502) (lf 66526963769431) (lf 3547567)) (node (node (lf 85837127537679366701088780) (lf 15301804132) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1597507) (lf 52232909938719) (lf 3375433)) (node (lf 125906229469349) (lf 128106595147973) (lf 66527500754985) (lf 3506547))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x268628a850b1269 0x268e1e284fd09b9 0x26964a484ff1295 0x269428584f912b5) (w 0xbcc34182fc934b 0x47c101835105e7 0x269e16c830085fb 0x26a608f81fd05e5)) (q (w 0x13824d5c6c30dc5 0xa040c449ad8932 0x19c425a49af84fe 0x19c437149b18da6) (w 0x20643ea49b38cd6 0x139433584de936b 0x139622580a489bf 0x26de2ba850109bd))) (q (q (w 0x1ea24dcc34d05ed 0x206440b49bb9046 0x1b4c4dfc7c3137b 0x154c4e1c5a11383) (w 0x19fc2e849c58c66 0x1a2c2f645cb8b96 0x614070816e8ba3 0x19b433c84e081c3)) (q (w 0x135c34084ce82df 0x126427b84b8830b 0x135e4118820899f 0x1b5c37189c7902a) (w 0x1b0c35b85851393 0x4941d684d29397 0x26de09689b6939b 0xd8e1b1836904d1)))) (q (q (q (w 0x177a4e7c1d502a9 0x148c4aa49d18b52 0x275643789d39286 0x275e47a852311ed) (w 0x276641088231005 0x1e724edc11d09a1 0x1e2a4eec7a91046 0x1fc43f349df9026)) (q (w 0x27860ea88a68fcf 0x20844f1c8230f81 0x12ea4f2c5a51043 0x1a5c27c84dd13ba) (w 0x1fe433d49e78932 0x148c4a547018e02 0x14844ad47f99272 0x19d42de49e99272))) (q (q (w 0x27b640c879e93d7 0x186c2e349ef8f86 0x278e4f187a893e3 0x278c26e49f38b3e) (w 0x27de11385ee93eb 0x13b23e4c7cb0f91 0x20243d049f987aa 0x27ee33886de8f43)) (q (w 0x27bc2cf49fd89ba 0x27fe34b850b097e 0x276a500c3d709dd 0x25f413449db8d56) (w 0x279a501c1f703fe 0x17dc4b549e78d66 0x281e0ed8874940b 0x4d2504c8231029))))) (q (q (q (q (w 0x73c0d7471b8e36 0x28360fb82689417 0x283e43d811d1105 0x612508c2bf04d1) (w 0x73c0d84a13874a 0x237408e88d4942b 0x24d408e88f4942f 0x241408e89549433)) (q (w 0x287608e81529437 0x287e484811d12b1 0x10643a087bf0f21 0x8941814a2184b6) (w 0x289616e82f69447 0x118c4fe4a278222 0xf5c00b446188c2 0x27f60fb82f288c7))) (q (q (w 0x12fa514c3550601 0x1d0a25bc4b70cca 0x13423a1c25b0dee 0x8941824a2b894a) (w 0x532517c367145b 0xb841804a31820e 0x28d635b899c9467 0x23da51bc1cf029d)) (q (w 0x283e5078115022e 0x1aac51cc2d905ed 0x104422084129477 0x1c7637b871c947b) (w 0x1d3a51fc27904d1 0x24ac00b474f9032 0x290635a85e49257 0x290e4a1852112c9)))) (q (q (q (w 0x164a522c9ef0b4d 0xb8400b4a478a76 0x292e10f83049493 0x1e9225fca45097d) (w 0x153c4384a458f96 0x118e1c58462949b 0x229a527c2cb04a1 0x20244034a51839e)) (q (w 0x29564f6880494a7 0x1b8a52bc8230fb9 0x1a341814a598d92 0x1d063a0825a94b7) (w 0xc0a52ec46f0ca9 0x292611383d91492 0x14fe25781690a7d 0x94252fca550d7d))) (q (q (w 0x55a530c2bf03ee 0x5a531c1db022a 0x15540c1489f913e 0x299e27f84de94cb) (w 0x1874534c2cb049d 0x29b6404881a94d7 0x53a537c5550dad 0x20c0aa4a718106)) (q (w 0x29d633386d694e7 0xdf24e3c9c70da9 0x54a53bc2a1053a 0x44c0ab4a7981d2) (w 0x29f629d858e94f7 0x1052366c6cd0d1d 0x2a061d28a7f891e 0x193420c89df0fd9)))))) (q (q (q (q (q (w 0x2a1640487ac9507 0x20243c14a87904e 0xfe4544c7c50f07 0x20043774a8b8b4a) (w 0x2a3620c80090f1a 0x1b5a4e0c9c10b39 0x1b5a547c6f9102e 0x2a4e2d38a91937e)) (q (w 0x1e32506ca0d05f1 0x15cc26e4a959002 0x1e0254cc6b7152f 0x94254dc79f1032) (w 0xcd417b4a9d80ee 0x2a8641086e2953f 0x39a37ac6f70de9 0x19d42dc46f785ba))) (q (q (w 0x1be43cf87d5096a 0x20a43e4859c8fab 0x2a963e587b09547 0x9a2512c10d1449) (w 0x3f425c4aa785be 0x1b5a554c6a50aa2 0x26fc2d34aab8d86 0x27d64fa85a0955b)) (q (w 0x171a557c9ef0b41 0x126425c4ab18c7a 0x2ad654885a09567 0x1e1a55bc9e30b41) (w 0x1bfc39147878f96 0x2ae61cb84b48e47 0x206a55dc0f310f5 0x19c425c4abd8f42)))) (q (q (q (w 0x1bf440d87a50dae 0x1bee3a887530df6 0x1bbe37886ef0011 0x2a5a378c69d0df5) (w 0x126435b84b913ba 0x1bf630383f68df7 0x1bf2366c4ab0d99 0xe5c47e46fd80ce)) (q (w 0x1d0c3fa475191ea 0x1e9621c86d28ea7 0x2a5e1168aa70601 0xbd2553c0330775) (w 0xcb43474abf85b2 0x9a454b82df1583 0x1bfc39c4ac3845a 0x88e11182688e73))) (q (q (w 0x24ea37fc6ff0ea9 0x2afa3aac39f0732 0x2a242d34ac5840a 0x2b261c885cc958f) (w 0x12e239fc73f04b5 0x1e3420c4acb957a 0x2b361a282688f1b 0x2b3e2de81eb05e5)) (q (w 0x2b461a8834904d1 0x18bc34383291419 0x12d433886d68653 0x205e37c879f102e) (w 0xbda506c675159d 0x9fc17b4acf805e 0x1e163fb878495a7 0x12da55dc0f91575))))) (q (q (q (q (w 0x1b8a37cc6f90f3e 0x1ba4004479f8ce6 0xd9c1be46e98dd6 0x2b562a884b88dd7) (w 0x168256bc5510b41 0xd544d34ad9838e 0x2b762b485a095b7 0x2b7e2b98ab71531)) (q (w 0x1732570c4991531 0x5840c64ae3876a 0x2b9e04f80d295cb 0x2ba626f89e30b49) (w 0x2bae46f857311dd 0x2bb625482e10d1d 0xb84087816101cd 0x154437d4aef8952))) (q (q (w 0x6ba578c0fd0d4a 0x74c0aa4af382c2 0x2bde02a83f895eb 0x54257cc6f105dd) (w 0x70455a4afb83b6 0x1d4a57ec69f067e 0xa6433d864d03d2 0x9dc19c82e708b2)) (q (w 0x167436f89ab0c42 0x209c3ff86d30dae 0x20243e588150f82 0x1ea43d687b11046) (w 0x1adc24c8ae10df6 0x1d4e2a786c30d3e 0x1a3a3d4c4a509d5 0x1d4a197c331065e)))) (q (q (q (w 0x12042ce43318ae6 0x10644ef87bc8ea7 0xa8c05b45898b12 0x1ec61a58acc8f5b) (w 0x134a3dec1c91569 0xa8c05c47ff894a 0x2b3613c820c93bf 0xc0a57fc1bb01ad)) (q (w 0x15642674b0185b2 0x2c0e16c82fe899f 0x2882582c5590971 0x17ba583c15d02be) (w 0x1a0c17f4b098b5a 0x2a6e54d83fa9617 0x1b54586ca6d0fad 0x2b3e5678abe961f))) (q (q (w 0x12ea588c4ad09d9 0x2c4e350839713d6 0x27764d689dd0971 0x9a258ac9950f61) (w 0x1f7258bc347069e 0x2b2c36b47dd9412 0xb6c10682f49413 0x14c1814acb84be)) (q (w 0x2c6e1b289a69633 0x288258ec2810325 0x178a58fc6450c8e 0xa841194b218cea) (w 0x296c592c3011647 0x2c645914b278d1a 0x2c8e27683030602 0x1f8a3ebc8090fad))))))) (q (q (q (q (q (q (w 0x1f453d47e38fee 0x190c1df85f294f7 0x13b42f383029653 0x1f663fb87d89657) (w 0x1fde0aa802302a1 0x201a596c22d05fd 0x201e35f86d714da 0x1ec2536c6930d86)) (q (w 0x26ec4014b2f9636 0xf1435f84df1663 0x15645364b338a06 0x1afa59ac6af09f2) (w 0x2cc427049d993b2 0x13e424c8b318d7e 0x2ce61b08268966f 0x58c1994b3b840a))) (q (q (w 0x1abc4ec89aa8667 0x8c01282f2967b 0x2d060b1818c967f 0x1afc52aca550971) (w 0x18242ff893c9687 0x253c24c895e968b 0xa7e14f8a3e968f 0x2cda51fc04d0bdd)) (q (w 0x4742694b378d66 0x19fc34582f49693 0x19fc34582f89697 0x1aac2528b48969b) (w 0x2d4622880a6969f 0x2c1a37ac6f50011 0x6fc0c08183012a 0x16b430585ee812b)))) (q (q (q (w 0x2d5603283fa96a7 0x2d5e0aa804b0605 0x8325acc2310605 0x156436b4b5b804a) (w 0x1aa410482f896bb 0x2d862d485e096bf 0x126427c8a5f1609 0x2b4c17c4b638d2e)) (q (w 0x84c1aa830495a7 0x2d8e3598b6296cb 0xdac18282a3036d 0x2da62d485e296cf) (w 0x8325b5c6b9078a 0x2db617c84d30756 0x2dbe025804f0199 0x1f825b8c5051285))) (q (q (w 0x126458247e19012 0x2cda5b9c69309f2 0x1a4c59e4b378d2e 0x2dd62f98988967b) (w 0x2dde35280fd1609 0x98e12e826306a5 0x27725bcc5ad0bd5 0x190c2f949dd8932)) (q (w 0x2dee01384d28be7 0xc125bec3c509b9 0x1dbc3934b7f86ce 0x271e4e389aa8e4f) (w 0x24125c0c6c30dc1 0x21ba5c1c859061e 0x2e0c184c30b0612 0x2e161df84ec9707))))) (q (q (q (q (w 0x1dca51ac6b31469 0x1dce1d18419152a 0x2a564a283971301 0x8325c3c5851355) (w 0x13925c4c02b0502 0x13c4ef44e5805a 0x1eb602787ac93bf 0x1952367c62f0d9d)) (q (w 0xe2c1f246558c56 0xf8e1c583e287cb 0xf822d7c38f0b5d 0xe241de43e18716) (w 0xede1c483b6877b 0xeea1dcc3890771 0x18a432043bb8712 0x29763158a5c8c83))) (q (q (w 0x2d3a553c389154d 0x4544dc4b4f8a3e 0x18ee310863a9373 0x86a31cc6210c71) (w 0x79410e421b83ca 0xb5e0f382d6843b 0xe8a251c3850945 0xe0c1e643a38702)) (q (w 0xf3e1c183ce879b 0xe82327c6230c9d 0x188c32543a18702 0x1936311864c8c97) (w 0x7d22d5c6250b55 0x13d457041f583c6 0x2b8e3538ae295c3 0x2daa5a4c6ab1691)))) (q (q (q (w 0x1ae44d14b6b8bf2 0x2c1634e8b049347 0x2e1a536c6af14d9 0x13d437d4b878d6e) (w 0xca633e83288df7 0x29224e2c69b1389 0x160c2304a498716 0xcc627a833088c3)) (q (w 0x2cca57ec55515f9 0x188c58f4b338d72 0x1bce3798008963f 0x37a004c6ed0011) (w 0x1cec12d40df8e1a 0x96e39e825a8ddb 0xb5a14dc7450535 0x1d3416b470d8e96))) (q (q (w 0xc8e3ae832285af 0x106239dc7890831 0x1e3c20c473d8f16 0x1d2e3c884188e8b) (w 0x119220cc7930831 0x1e6c25144658f2a 0x1d363d9852c8947 0x14b23aec7b50a59)) (q (w 0x1edc29647898f72 0x1e2e3e785aa8a5b 0x16aa3c7c7d30b55 0x1fec33d45ab8fa2) (w 0x19ee3fe867a8f23 0xc8a06fc82301bd 0x208c23243239046 0x1d36411874c88cb)))))) (q (q (q (q (q (w 0x1e423aec8190eb9 0x202433d47919032 0x1e263e587888cf7 0x1c2a392c76f0e49) (w 0x1dbc14d470b8ede 0x1c6640887188537 0x1bb23b7c8110eed 0x204439d46ed9022)) (q (w 0x1c1e40987068e77 0x223b0c8130ec1 0x204c12d40099026 0x1cf6409873c84b7) (w 0x1cc2388c8010e21 0x20043bd47319002 0x1dee400878a8eef 0x1d12381c7f10e05))) (q (q (w 0x1efc38a47458fe2 0x1bce3df86f28e2b 0x1daa3a5c7bf0e95 0x1db4384476b8eda) (w 0x1cbe3b6872e8e13 0x1c5a39ac76d0e69 0x1db43b247178eda 0x1cb63b6872c8ecb)) (q (w 0xb5a3adc76d0eb5 0x249c00b42d78eda 0x108e21180168edb 0x5a1c6c38d002d) (w 0x22f400b43898712 0x1e4e49280168f17 0x5a1bfc37f002d 0xe3c00b438b8716)))) (q (q (q (w 0x107620e8016871f 0x5a214c429002d 0x247400b479591b2 0x1ece48680168f37) (w 0x5a3dac911002d 0x24cc00b47b7925e 0x1efe48a80168f73 0x5a3e5c921002d)) (q (w 0x246400b47cf90ba 0x1f4e47980168fa3 0x5a3f8c83b002d 0x54216401790fe) (w 0x3e007842c802b 0x1e3a009c0130859 0x7a42d5442d83d2 0x1dee0f4877a8b57))) (q (q (w 0x2bc23c7ca970609 0x1adc23047fb89ea 0x1ff62fe8b3288c3 0x200630486051275) (w 0x202630b83ab0829 0x204617c8ad316b5 0x3c00980151255 0xb7417c48139322)) (q (w 0x46c3ca481983fe 0xf1c37748238216 0x20ee27084df0942 0x21764c18397128d) (w 0x260a43fc1fd05f1 0x228245ec9470c06 0x24d246cc8a90c06 0xe32479c94d0c06))))) (q (q (q (q (w 0x2602486ca5b044a 0x23f2488c6930d2a 0x23f248ac6950d32 0x251248cc8f50c06) (w 0x174248ec9810c06 0x89c2f649218c26 0x249e2868954924b 0xbd2497c39109a9)) (q (w 0x24ce56582db005e 0x2a5e1798b890325 0x2a3624e849b1519 0x12fa565c0f3096d) (w 0xfea578c55101e6 0x3a45064b33958e 0x26d435084b7096a 0x15a42784a0d93da))) (q (q (w 0xb6c49982f696b7 0xb0c15c82689267 0x2e2e1aa837c9713 0x1ed252cc56d14b1) (w 0x12b40734b8d821a 0x2e244254b8f85ba 0xd9c1804b919322 0x22c45cac2d91727)) (q (w 0x2e662a184b4972f 0x2e6e2a1856d0b41 0x9661ae825906bd 0x12e21aec3671169) (w 0x1f044f684d71366 0x1c021afc5a10f86 0xb0c0534b9d8b66 0x112c0534b9f8896)))) (q (q (q (w 0x16342c588129743 0x2e9604d80d69747 0x2e9e04d807901ad 0x1b8a5d4c09f0199) (w 0x16ec4634bab86ae 0x6825d6c1e303d2 0x169a5d7c82b0e4e 0x1d7c1a14bb18a9e)) (q (w 0x2ed631386d29767 0x2ede091851d09a1 0xcec5dcc6c70dad 0x273635589cc9777) (w 0xa4614882930dc1 0x2ef61c283810969 0x2efe39d87e50c75 0x2efa5e0c74b0fd1))) (q (q (w 0x1bb43a34bbf8c42 0x1cec3cb4bc3856a 0x13a25e2c4870f2f 0x1bd43ba4bc787aa) (w 0x1dd61c0801f0742 0x2f26252851d09d5 0x1b725dac6211769 0xe743ea426d84da)) (q (w 0x1142f147d58c66 0xa4c1478b609797 0x2f363ec880a851f 0x2f2a5e7c34d1125) (w 0x188c36f4bcb8086 0x12cc3ba4bd18c4e 0x2f4e5e782f28eeb 0x2f2a5eac3d50bd5)))))))) (q (q (q (q (q (q (q (w 0x129426a4bd78b52 0x2f6e249840e97b3 0x1b7a5b4c6b116d1 0x2f762bb85a508b2) (w 0x2ede35584a5176d 0xfea5efc0330711 0x9bc1364be1890a 0x2f8e28e89f884db)) (q (w 0x1ac45b04be5894a 0x2fa62bd8b3c97cf 0x20325f5c1250f6d 0x48c26a4bed8f0e) (w 0xd543714bef894a 0x2fce167884e97e3 0x2fd626984470ac9 0x34a405c7e31015))) (q (q (w 0x11e25fbc0b5091a 0x2d4246865107b6 0x541c544798b1a 0x10bc21989b097f3) (w 0x1d2c3f4863897f7 0x2ffe3fa864c97fb 0x3006329822d0bd9 0xfea601c2cf01a9)) (q (w 0x2db2544c5a51512 0xb740888b6d95a6 0x13b2602c9cd0d56 0x126c25a4c0787ae) (w 0x1b9c33386e49813 0xfda373c4d70dcb 0x48c51c4c0b8736 0x16e2606c6ab069a)))) (q (q (q (w 0x18cc21786d3161a 0x12945e34b0d8d36 0xf542094bc78a3a 0x123c4094c0f8c22) (w 0x111c1dc4c118916 0x444609c4d109a6 0x16d43694c15801a 0x27b44de8c17896a)) (q (w 0x22cc2bd899e9833 0x30763618ab49837 0x4c5ef4c1f8af6 0x15dc2b6874a9843) (w 0x15dc2b6878c9847 0x1544079835e984b 0x2e6624d8b98984f 0x167a373c6e70f81))) (q (q (w 0x153c2d04c298f8e 0xb1415d82689857 0x2a262428a88985b 0x13c2617c485107d) (w 0xf7c2764c31877e 0x30d63e1859e9867 0x30de5068335102d 0x30e60918125002d)) (q (w 0x2fe61e883d717f1 0x273261dc1110715 0x5940c44c3d894a 0xf442c684e8987f) (w 0x28f41de84109883 0x30e60888c38947b 0x134a2d7c62d0b5d 0x27bc25c4c438222))))) (q (q (q (q (w 0x135c3704c458b42 0xffc621838a988f 0xffe61e84a507ae 0xe32624c7c90b41) (w 0x208436f4c4b895a 0x1b0c36f4c4d8b42 0xaf405980d2989f 0x2f860318be0857b)) (q (w 0x1a6c1ca86330b71 0x146428b8942872b 0x314e5de890e98a3 0xf321fac3bf07e9) (w 0xe744d84047808e 0x26f44f6869b0c66 0x116422a85de9363 0x315e3f6864e98ab))) (q (q (w 0xe0c1c083f31215 0x30de34d8c3698b3 0xbfa62dc5790b49 0x3dc25b4c5d843e) (w 0x19c44034c5f873e 0x294c35f48078cd6 0x168455a87c50cce 0x318e19686ce98c3)) (q (w 0x158e2b3841f0ac5 0x16842b3c7c91019 0x2db64e68b6c98cb 0x319e0e584850b49) (w 0x34c06a8021014d 0x2b5e2858ad698d3 0x6cc0d882a5016d 0x13e424c8b4298d7)))) (q (q (q (w 0x31b61ea8b109687 0x31be03e811902ad 0x1afa638c9f91645 0x12c3ca4c738bfa) (w 0x13b4026882298eb 0x31de252815102aa 0x291435f881d14e9 0x54253ac9ed100a)) (q (w 0x15044e54c79822a 0x31ee28786be9397 0x31d263ec39707ed 0x1fdc180830505c2) (w 0x28fe0258a3e98eb 0xbba63fc3911691 0x2d5c4114c818dfe 0x23942f986e496af))) (q (q (w 0x2a2c3e083c509ae 0x23bc2b984fd0b4a 0x20d41aa81c9090a 0x1ac02688db060a) (w 0x1a2c02a80710096 0x31dc5ab88df02aa 0x45c43c882311c2 0x28fa5abc5f50be7)) (q (w 0x180c47288e30b5a 0x17cc4758a3f8bfa 0x2d5c0aa807111b6 0x168a2f9c1511046) (w 0x12c0a949bf937e 0x278c2704b578606 0x13ac46f4c778b42 0x3182641c5690aea)))))) (q (q (q (q (q (w 0x321634c8555067e 0xc02643c68d0601 0x322e3468c8986ee 0xb8426983ad0f29) (w 0x236c60383011046 0x208e27f851511be 0x32362bd86c315f9 0x26ac3618a8f1049)) (q (w 0x1afa647c555067e 0x1a0c6384c918ace 0x145441188df11b6 0x23b44778c8d09fe) (w 0x21e444c8c8b06ee 0x17cc47581db03aa 0x19c457e45f391c2 0x75443c889916ee))) (q (q (w 0x19c455a482383b6 0x27b43528b77067e 0x322e2a785a10f86 0x54263acc7502a9) (w 0x32344774c9381d2 0x76c0ea88791132 0x2374470850b18ea 0x31d647588ed0be6)) (q (w 0x1a9455a82e906bd 0x1e5264ac6c30a9e 0x1fdc41a806b020e 0x6ec0e2815502a2) (w 0xd546468c9510f2 0x142c1b388990af6 0x238447585f311ba 0x64a2f9cc7511de)))) (q (q (q (w 0x17cc4764c758226 0x325652d84ec8be7 0x2bea64bc0710719 0x17cc46a8c99822a) (w 0x320c25688de9937 0x11b41f14c838aea 0x327e27684eb193b 0x2bd2650c1d302a1)) (q (w 0x4243ca4af580d6 0x2bd657a8ca10232 0x20d2650cc9115ad 0x7040e4889915ea) (w 0x236c2fe88e495eb 0x5440ea88989947 0x1fda641c1091906 0x320c44c879503aa))) (q (q (w 0x2b6c4d54c838af6 0x2b5c3e084d711da 0x320e3578af51906 0x294c35f85f5147d) (w 0x236c24285a70f8a 0x54c0358071106a 0x28fe35786970a16 0x1a5c2858adb06bd)) (q (w 0x2bd46418a3f01d2 0x1344e74a3f8aa2 0x15ec57584ef1132 0x23bc6418a3f0ad2) (w 0x235464d887911ba 0x28fe47588e10be6 0x2bd6355811d1471 0x1a3417b837b02a1))))) (q (q (q (q (w 0x832641c6ab023a 0xbe4569868f0b86 0x14cc355811d05b2 0x32645a484470aca) (w 0x235451f8c8313b6 0xdec17945338be6 0x14cc013803302ae 0x28fc08e8c831692)) (q (w 0x31da299c5f311aa 0x5322e1cab50ce2 0x4dc18845f380fa 0x12e406d80090eae) (w 0x27d43e1804513da 0x235c45b8c770b42 0x237424c869709e6 0x148446f86b30a46))) (q (q (w 0x238429988eb05c6 0x2bac2f981bb0032 0x276e299852111c2 0x276c51fc54f11d9) (w 0x14cc29188dd11c2 0x148c51f88dc93b7 0x532641c8e10a66 0x1dc41d14c9980e2)) (q (w 0x2ab436e43a38dd2 0x326e569820c955b 0x1ef443c4ca585f2 0x23b451c89b9066a) (w 0x2cf460c88248f7b 0x269c47183551356 0x1b0c41a87bd0d52 0x23b44778aeb0106)))) (q (q (q (w 0x32643ca82dd029a 0x237424c869709e6 0x148446f86b30a46 0x276c470853311d6) (w 0x7c00447bd9906 0x27b43ab84b50972 0x4c409987c30622 0x22642ba8c770b42)) (q (w 0x22dc3de81bb03aa 0x1a5c279813711ae 0x1acc29188dd0932 0x23ac171852111be) (w 0x1ef664188e10a66 0x2bc06a8b9f019d 0x11ec41a8899081e 0x16741df81c90382))) (q (q (w 0x33e43c84dd0b42 0x27b44dd87c315d6 0x2d0c25c85f50f3a 0x42443c87950aa2) (w 0x51c0a48119022a 0x13cc47087bd01d2 0x148c46e84990d2e 0x23ac29088df0d66)) (q (w 0x2bac47041478a66 0x2e4c44c47bd8a42 0x41c07188790382 0x30b41be49db8f2a) (w 0x8ac5058b1702c6 0x23a41b38305009e 0x306604f80d6973f 0xc141b082691712))))))) (q (q (q (q (q (q (w 0x20d4601804f0162 0x33c5cf8899038a 0x11ec207803113b6 0x13742d0859d077e) (w 0x1e744f689bb0f86 0x5245a184b90bea 0x1a5c27988e901d2 0x1acc29188dd0932)) (q (w 0x2c6475852111be 0x1b943bc845f079d 0x1f0407f84d70012 0x31dc2d0835f008a) (w 0x226447781c515be 0x174c180835506ce 0x33e24c88d7116e 0x276e3ca82e11649))) (q (q (w 0x294c37285d50d7d 0x27d43e087c509ae 0x23bc44c81c50b42 0x276c182835506ce) (w 0x20c41a80cf11ca 0x1e540a680d905c2 0x1acc24c869707ce 0x237c0588c9911aa)) (q (w 0x148c46e88eb0a42 0x2c605885f309e6 0x21e43e189ed1551 0x2c40dd81db0b42) (w 0x126427988e10f7a 0x148c46e852111be 0x23740a38a3f11aa 0x2c629988e10a46)))) (q (q (q (w 0x1b5c19f89a711a9 0x26f452986bf0cce 0x33e34987c30f8a 0x15d435f85670b39) (w 0x1aac17b41478d66 0x235450b8a3a8be7 0x12c41aa8371191e 0x190c143865c8f7b)) (q (w 0x135c47286df0f1e 0x29b440a85f50bfa 0x1ef41be83350dae 0x1b0c34988e90aaa) (w 0x77c23d88ed11de 0x276e2428835059e 0xc0411582e10f29 0x23a41be8b17060a))) (q (q (w 0x1a9c2d68aec9477 0x5a447188e518c6 0xb8407386030bfa 0xd543ca8b3d0952) (w 0x53403a8a3b00d6 0xb3c4ed8879022e 0x13cc242883503be 0x276e47788ed11d6)) (q (w 0x16742e485411639 0x1f2435385ad0c7e 0x17f441488e311ca 0x26ac13485f50c06) (w 0xd941b08371167a 0x23bc47688e906aa 0xb141a7837c9477 0x2c762e882fe947f))))) (q (q (q (q (w 0x76c51f88e90f1d 0x5343c38af6947f 0x17f41e286bf101a 0x45c51d8a3f11ca) (w 0x23b434984f303b6 0x28ee47586b313b6 0x1a9c46a8a171471 0x1b5c4718335067e)) (q (w 0x1f0c06789bd0c06 0x21e42aa87bd0b3a 0x1a4c36189db1476 0x1acc27988ed11de) (w 0x149425888eb11be 0x238429980b111b6 0x1ef659089a2819f 0xc144dd8a570426))) (q (q (w 0x2cf435f83551006 0xf142fe86b30d26 0x18e46048bc093b7 0x1674219847d07e2) (w 0x27b44de87c90da6 0x180c412882904d6 0xd8459e89ab04d2 0x153c34b835506ca)) (q (w 0x81c2e44a178d86 0x1e3c118863f0f2a 0x180c2fe88e311ca 0x239618288e90bea) (w 0xcd44f6882306f9 0x239435f8a6d100a 0xb7c17088d5185a 0xc044d386830d16)))) (q (q (q (w 0x23a4476854f142e 0x1a5c27988e711ae 0x1abc475851f11ba 0x236c47580cf11de) (w 0x33e47085330162 0xdf4411c33514d9 0xb842a78c2d11ca 0x23b4341868b05be)) (q (w 0x7541b388dd0602 0x15ec57588990a3e 0x23bc47584f311d2 0x236c29988e1019e) (w 0x8142e440b18162 0x105c32640cf8c7e 0x1a8455c44178c72 0x239640186be8a67))) (q (q (w 0x172250bcc650d7d 0x1d40a64a3b8b5a 0x1adc4d54a3f8226 0x2bae2868c2a9573) (w 0x2b2a57bc4a509d9 0xf1426f4acb872e 0xc3460688d49643 0x237443c80b110ae)) (q (w 0x1682592c54f0aaa 0x70c6244aa19542 0xd9c4d588991052 0xb3c41a4b9f86aa) (w 0x2f060dd81cb06fa 0x2e7c41487c90b42 0x146435788ed164a 0x300e058885711de)))))) (q (q (q (q (q (w 0x23b45928b9f1781 0x23bc47585190d5e 0x19325e0c0b110ae 0x120c23f86390bee) (w 0x2bc435588dc9857 0x215c2d885b51266 0x6740bf49338162 0x10fc51c80c301d2)) (q (w 0x24cc47186390d52 0xb3c61688351856 0xc3446a851911d2 0x30e14c80b110ae) (w 0x236c30185fd082d 0xdf432e81e10926 0x6540bb82b30186 0x1afc1ad83430bea))) (q (q (w 0x1d9c3f6875f0fca 0x1c943858a530e92 0x1f343e2825b0dda 0x168431882770632) (w 0x190c5e089c3156a 0x300c4d586df0532 0x1b0c3498b25173e 0xc3447388b711da)) (q (w 0x23ac47786af0a32 0x2ad2061c0b110ae 0x1b0c3498b25038e 0xcd41a688ed10f2) (w 0xc3428c88d50186 0x23bc058885711d6 0x6761b282688187 0x1332159c46108c9)))) (q (q (q (w 0x1adc4ee4417894a 0x75c5c4837c887f 0x15ec5ca889888c3 0x7440b9446591de) (w 0x23520b9c1b9036e 0x30c475830d08ca 0xfe2058c0b110ae 0x129460340c38efe)) (q (w 0x2c605888e08373 0x1b0c2ac833f1391 0xd4456247498d4a 0x1dfe2888aca8ebf) (w 0x24ce2848397096d 0x15ac4e4c49f18ed 0x2f3435f4acb8a8a 0x2c962a7891695e3))) (q (q (w 0x247c5cfc2270605 0x1afc18780b10bee 0x2c9425a89ed100a 0xe14289869705b2) (w 0x2f0648d892d0702 0x2afc125821f0f61 0x2c42fa82cb03fe 0x27b440286bf061e)) (q (w 0x2c945e084b50d52 0x248c2898697125a 0xc344788381070a 0x2f061648838964b) (w 0x2f362a7869d1779 0xbcc17b82dd17bd 0x3cc2a884b69807 0x312615481b69857))))) (q (q (q (q (w 0x319609083ad0309 0x17aa382c7050131 0x7fc17943d387a6 0x2fb65f683f69907) (w 0x326600a800f06fd 0x82a653c6a91031 0x7540a84ca98506 0x32b604381529957)) (q (w 0x142c629c55118a5 0x243c0ed891710fa 0x32c607489e6995f 0x247a659c3ab09a5) (w 0x27e44854cb596d2 0x11b42764cb7923e 0x2040a64cb989d6 0x30aa65ec1d31977))) (q (q (w 0x111c2694c2b8a1a 0x2fd42684cbf89a2 0xea61d48a7e97eb 0x171a660c5091799) (w 0x1bc1274cc38756 0x32ce3538cb2998b 0x1682663c36306f9 0x8a45a94cc98386)) (q (w 0xeac0c24ccb87be 0x4245c74ccd823a 0x248c0098c98971f 0x333e2548cb29933) (w 0xe041c18bed0d7d 0x334e25584ea99a3 0x1b9266ac10b06fd 0x46c66a4cd793ca)))) (q (q (q (w 0x3366043881099ab 0x336e24880a101ad 0x122c30b83ab0815 0x11a42064cdd87a2) (w 0x108a66fc4ef00e2 0x1ec1bf4ce180e2 0x15d42d04ce380de 0x33362918ccc99cb)) (q (w 0x243a673ca5f0969 0x147c5154c5398a6 0xeac20b4a2b823a 0x2c446708410882f) (w 0x33864918bf91932 0x27e4674c0871645 0x105423d85a299d7 0x12f44f687c319d6))) (q (q (w 0x243c2a881c10d4a 0x3a4083810b10fa 0xb845c780e711e2 0x162c1bf8917113a) (w 0x13ac60385690a76 0xe041c28ce10956 0x12b46384a7f94fe 0x21c038837f05c2)) (q (w 0x15a46694a7f94fe 0x154422289ff1932 0xbc43e890f0b96 0x6ec07481130236) (w 0x119c48b815502a6 0x1f420a841108f6 0x27fe494838114fe 0x29fe4f68bcd1259))))))))) (q (q (q (q (q (q (q (q (w 0x338635f8c71900a 0x121443e81d91071 0x1e1c3e483f315ae 0xe041c186bf101a) (w 0x33ae0dd86970a2a 0xc0c18282df053d 0x89c14fc24d049e 0x17f4304891f11ae)) (q (w 0x29b44984ced9246 0x245c4968515067e 0x23c4266887d0a82 0x2d3c35384d3022e) (w 0x29e425d4cef894a 0x2c044784cf193da 0x20e424283f299e7 0x12ec3d181df0f0a))) (q (q (w 0xe0c0aa815301d2 0x143c34b8381070a 0x33b46778917121e 0x33d64ff890b1252) (w 0x33de1858ce311ad 0x172c30481fb11ad 0x24c431f857b167a 0xd941b0889d04d2)) (q (w 0x1454491835506ce 0x1734012837e99f3 0x1a0c34582e10096 0x33e467dc301060a) (w 0x42440c4cf9925a 0xb8418148198d52 0x235c1138ce319fb 0x33fe2fe8609123e)))) (q (q (q (w 0x242c67a8cf9122d 0x171a4ffc92913fe 0x1a0434485cd1952 0x245c2ba889c9953) (w 0x34062b9893099eb 0x6142e3844d0ac9 0x2d2408e8689094e 0x314c35482d91372)) (q (w 0x21f426e87ab13da 0xb6435489b91a02 0x27fc48983850706 0x33ec4e74c53922e) (w 0xe0c3fd893099f7 0x33ea681c9ff1226 0x15cc2ba889d06ba 0x279a67dc9ff1226))) (q (q (w 0x340c43e81db1926 0x33ec62988f10702 0x245c27f83830d66 0x27d2649c9ff1226) (w 0x6140a885410376 0x13fc35983850706 0x33da681c9ff1226 0x314c4788d030216)) (q (w 0x27fc48986b309fe 0x324c487891719f6 0x121420a890a98a7 0x77c41c85a508f6) (w 0x1f0462981550376 0x13fc67d84dd1376 0x1acc1c28383122e 0x333a4ffc9ff1226))))) (q (q (q (q (w 0x1c40aa4c538216 0x27fc349892c9927 0x2b1c62c49ff9252 0x5541bb8304958f) (w 0x31ee34b8c7a999f 0x3344402805519e1 0x1a5c1c0838518f6 0x17d46774cf18a1e)) (q (w 0x1ac46784cef93fe 0x33bc487860b123e 0x33be49489ff0bea 0x27fc67786171215) (w 0x33de30b89fe99df 0x54c52d804b164d 0x1372593c11d1692 0x20e44dd81d319ea))) (q (q (w 0x154032880302aa 0x23c434c8cd10d7e 0xe0c678890f164e 0x235c28186b3070a) (w 0x27fc2fa86190c16 0x244c4948cf71216 0x182c48f49ff99de 0x33be18588f0964f)) (q (w 0x24c2678c63f0b95 0x33de4948cf58d5e 0x2a944148ab91259 0xe141c18a990ae6) (w 0x33e46768ce099f7 0x1484487890b0d2e 0x13cc67d89130a3e 0x24a44988cf713fe)))) (q (q (q (w 0x33fe67f8cec99f7 0x1e3c1aa8cfb122d 0x171c2e682831246 0x33b452f42838b5a) (w 0x245c4858bcd19f2 0x33dc4ff84f30a42 0x24b4353890f0d22 0x245a52fc9290506)) (q (w 0x23c452f89130662 0x1a9c354892d121e 0x24c42e983830506 0x32bc0a642838c16) (w 0x297e4f684bb01d2 0x31ec668880500aa 0x12c42fe8381070a 0x33ca5e6c4f30d2e))) (q (q (w 0x178c35f82130d32 0x1ebc4dd87e31006 0x193a3d7c3870706 0x340426e47e3852e) (w 0x17f41c283830f5e 0x243c28f89171226 0x33823d7c4f3179a 0x2a644984bcd8d2e)) (q (w 0x33b61c2838319c3 0x21c6768a5f0f55 0x1a5c5e685ff11ae 0x148c48b8913121e) (w 0xe143d7890b0a42 0x33dc4ff84f30702 0xa0e4948283123e 0x27fe10982271969)))))) (q (q (q (q (q (w 0xa7a52fc2df0605 0x242c46b8227010e 0x1afc2fa86030c0a 0x340426e89bb1006) (w 0xe144918383123e 0xa7e27f86950d66 0xe141c189bb19c1 0xa7c2fb88e509fe)) (q (w 0xa7e359869509fe 0x2f363c882d10601 0xa0c48d829f1251 0x54c3418ce8996b) (w 0x301c4fc8cd509a6 0x243c48584a519c3 0x244c279850b0a2a 0x147c6704ce9996a))) (q (q (w 0x338665a8913094a 0x3264642855f10f9 0x54429781bb125a 0x2d3c4788ce9030a) (w 0x13ac276846d0ad2 0x32d4489851f094a 0x246c670890b0c06 0x14bc2c94c998506)) (q (w 0x55426681ab19c3 0x14c0268683060a 0x11b464c8cd51632 0x147c25284eb09da) (w 0x1afa0d5ccb51226 0x17dc65b4c9999ea 0x201464c4cb78c06 0x542676c9ed1933)))) (q (q (q (w 0x33b425d80e9195e 0x1a541c08385196e 0x29fc4874ced921e 0x235a53fc6951932) (w 0x17dc302891f044e 0x29fe6768a5b14fe 0x243c6388cf518f5 0x202c35f4c718c06)) (q (w 0x1484638890a9017 0x244c67481ab14fe 0x24a4141891b196a 0x1aac17c41ab922e) (w 0xc40a94283823a 0x13464a4c71804e 0x33540a94c958096 0x12942768c070802))) (q (q (w 0x1454489890f1216 0x6ac48b84ff0a16 0x107c2c94c9989e6 0x326664c8928996b) (w 0x325466886b31225 0x5440aa8cd500aa 0xe0c4ff4ce99932 0x22740e08c8493ff)) (q (w 0x45c4788a2f10fa 0x335664c811d19aa 0x6ec4858a891071 0x54402a80870102) (w 0x32dc2b48cd502a6 0x244c28f84a509d6 0xe044948917053e 0xa7c4894a899932))))) (q (q (q (q (w 0x335628f8917196f 0x325420081df0119 0x33b6638815302a2 0x235c676811d19dd) (w 0x129427681ab1512 0x24a414f891319aa 0x26ec26e429f922e 0x1acc35f88031a02)) (q (w 0xe0c28f89171226 0x24a43498c99070a 0x15542428ac69513 0x77c48b887d1072) (w 0x326467481bb03b6 0x1a4c0d583ab1216 0x20e614f891b1252 0x20e2563c5f519fd))) (q (q (w 0x242c4948ac71512 0x6ac14f891b0756 0xa9c134429f925a 0x7ec181830505be) (w 0x53241cc923044e 0x3164074859719d6 0x27b43c384bb096a 0x3344402880d00aa)) (q (w 0x32641c083850d7e 0x2b1c14f890f0d2e 0x269a544c9291216 0xc2c47886531676) (w 0x32c2563c9291246 0x100448981530ae6 0x1abc54483fd07aa 0x243c0d583810706)))) (q (q (q (w 0x17ac4988929053e 0x2b1e48b85ad158e 0x23c43548b2f157d 0x24a44918ac70616) (w 0xb84671824c958f 0x89c2f683031072 0x20e62d68ac711ae 0x2b1e16c86a905f1)) (q (w 0x5343d784091215 0x24a435881ab02a2 0x1a5c64c86be8813 0x10223d7c29f121e) (w 0x27b425d80e9195e 0xe142ff87af100a 0x243c34b8c990702 0x1ebe49486b1053e))) (q (q (w 0x1aa40ff810905f1 0x3a40ed8408965f 0x15cc3fd89e710fa 0xb8459788f11262) (w 0xe0c535822506fe 0xebc14f890f0702 0x1ac454480870356 0x247c3d788d71252)) (q (w 0x15a456b44099072 0x12b408384eb10fa 0x1f0c535822506fe 0x3a40dd84bb13da) (w 0x244c290815302aa 0x2a241d780870812 0x32640d58381070a 0x1ac414f890f0d2e))))))) (q (q (q (q (q (q (w 0x247c3d788d71252 0x21c0aa44099072 0x102620489168ff7 0x1ebc59348398c32) (w 0x1026204883911ae 0xa7c64c852114fd 0x32dc204891b1252 0x1ebe204891b1252)) (q (w 0x245a41cccd902a5 0x12145e047af8f5e 0x1e1c4ff8c590492 0x180c401880d14ae) (w 0xc2c46b8c7b1216 0x2a9c67b890f1932 0x246c494890b0c06 0x10243d783bb004e))) (q (q (w 0x235e48b81ab053e 0x24b4660854f14e9 0x235c47882f3066a 0x2a9c3018031122e) (w 0x246c3d7890b0776 0x6ac49486970812 0x6ae14f890f1932 0x12bc14fc16901cd)) (q (w 0x102631f85c88777 0x216a257c1ff158d 0x1ed23d7c1ab164a 0x312a46bc1090232) (w 0x243e27784eb07be 0x244e0ff82db05e9 0x2aba48dc2b71421 0x247e2a88aa90382)))) (q (q (q (w 0x2dac1e2823707ed 0x153c36189c2846f 0xa5c10d49ff8d3a 0x27da10dc5df0bc6) (w 0x4f42d24a118b5a 0x1b0c626413d87f2 0x3fc37a4a7f8a9e 0x153c40b4a8981de)) (q (w 0x4c00a87ce902f 0x1bda553c86d001e 0x9a2557c4a90222 0x1eb41824b25864a) (w 0xac0108248964f 0xbc0118248965f 0x105e35384169677 0x29be361833f14dd))) (q (q (w 0x55a5e0c33d0dad 0x1692625c0870a46 0x13c262cc485038a 0x326605b83db08ea) (w 0x5340a880830a49 0x28463078a10995f 0x1e2a658c455079d 0x32de0a887f7020e)) (q (w 0x3172660c22705fd 0x15ec3714c5d86ca 0x33562bd85a099a3 0x79435c83c50bc5) (w 0x31fc2de4cd983d2 0x31fe24c88c71182 0x1874355811d16d9 0x276c24c88bf1182))))) (q (q (q (q (w 0x1e4424b82d90ae6 0x1b0c2fa86bf100a 0x233c34986af03d2 0x13b44614b6d83ce) (w 0x7942f183bf16da 0x1e4424b880314ae 0x1b0c2fa86bf100a 0x233c34986af03d2)) (q (w 0x31fc4614b6d83ce 0x2db44648b2b0c16 0x20144da8791092e 0x7a40f181e70d7e) (w 0x233c357869305b2 0x20e2595c5f50d86 0x230430b86ab023a 0x2cac28a850b117e))) (q (q (w 0x20e646288cf05b2 0x182c30c8b190465 0xd5459e856909e2 0x230c4d38b1b0606) (w 0x1e4424b82d90932 0x20e427986bf100a 0x1abc0f486c30bea 0x2cae0f388cf0d26)) (q (w 0xcd426a854114d9 0xa0c17b85c516db 0x1aa459588c1023a 0x20143c8849705b2) (w 0x17d441c84f30d7e 0x1a4c35781e90d86 0xbda595c1e7119e 0x2db6355811d16da)))) (q (q (q (w 0xe5c4618521117d 0xe445b688c10932 0x125c59588c70b7a 0x1afc40289b50f22) (w 0x78c0f3883909e6 0x1a4c2fa82d903d2 0x20e636188cf0d5e 0x2cae1878619116d)) (q (w 0x22fc30e830f116d 0x2cac46385bd072e 0x144c35f8805136a 0x1a4c2fa81e903c6) (w 0xf325b6c8cf0d5e 0x178c322873b093e 0x18443b788c90bc2 0x16f431983a10ee2))) (q (q (w 0x1e4452b88c7175a 0x20144018b2b136a 0x1400081e703ca 0x232c45d81e903c6) (w 0x1b0c35786930bea 0xffc57b41e587ce 0x1afc27985071186 0x1abc34985f503ca)) (q (w 0x2db446086ab119e 0x21fa0f2c83910aa 0xbda1d0c6ab024a 0xb640888b1b0652) (w 0x288c3c543298d56 0x16bc34783a10652 0xc3c24b88b70c26 0x1afc4028b2b0f22)))))) (q (q (q (q (q (w 0x1aac0f288bf0a36 0x20e442a8b6d1182 0x7a40f386af0d86 0x233c34985f505b2) (w 0xca6187885483cb 0x16f21ffc51d1879 0x7a40f1876f872e 0x23440f288d28ee3)) (q (w 0x23343d882f283cb 0x7dc59c48399636 0x269c58d88cd1072 0x42408c878a9073) (w 0xc0c112883910ff 0x16bc560483985b2 0xbc40fb81ff04d2 0x15ec46242f1919a))) (q (q (w 0xd9c44b88d3167a 0x1aa446388d10bee 0x2b06467851306aa 0xbc456087b105e9) (w 0x233408880e51182 0x269c58d883910aa 0xb6418182271192 0x9ec5608ace85e3)) (q (w 0x2304128836104d2 0x1e2c1d081fd0046 0x89411388c905e2 0x23341818b1b134e) (w 0x20e442a81e505b2 0xbc61b28a4a84f7 0x7dc1348361134d 0x9ec46687b105e6)))) (q (q (q (w 0x1fba13dc2d918ba 0x8c443f47ef8eee 0x21543d88a390606 0x232446386a9061e) (w 0xb6446685ff0c0a 0x2c6c13d88b7119e 0x15ec59e88d09073 0x269c1aa8367112e)) (q (w 0x20e446788c511a6 0x27ee4fd84e09073 0x142c42a8a1d1181 0x13cc46788c50a32) (w 0x28740418328943b 0x2b0613d88b7119e 0xffc2528c070111 0x233c42a85131182))) (q (q (w 0x8ca595c4f304f6 0x1c4181878b18da 0x9ec16c8b2b00fa 0x28f2595c4f31636) (w 0x21fc08e81191632 0xca40f282d902a6 0x22dc4678ac11656 0x23020f2c4f304f6)) (q (w 0x2c4428984011886 0x20c3c58855095a 0x2874595806d00f2 0x13cc46781e50d52) (w 0x22fc28a88c480db 0x2312036c8cf00da 0x1b4461807989fe 0x552036c839119e))))) (q (q (q (q (w 0x147465941e5992a 0x10e41f9427b894a 0x100622483b68653 0x1b7a41cc3bf16b5) (w 0x2aca43fc6c30ae6 0x201463d4a1d8a9e 0x2ace1cb8603186e 0x17242e6863d076d)) (q (w 0x2cae2548c049583 0x244a59cc1d5198d 0x1672489c6a9068a 0xcfc43b4b5b87d2) (w 0x79c074811705de 0x1b445c869f03c6 0x2eb6291815096db 0x1d3c2918b6d1959))) (q (q (w 0x22dc18588ce980b 0x1b445c88bf180a 0x7140344c059182 0x299c1fc85a5026a) (w 0x20344dd87870f92 0x1400086bf1006 0x18e2002c503000e 0x15c41e080050c06)) (q (w 0x1cec3f3870308fa 0x40c38787130e32 0x1b5c21e88c50aaa 0xbbc467830b0daa) (w 0x9540f180070002 0x26f43a788cb1176 0x1e446028137093e 0x7a403688b90d3e)))) (q (q (q (w 0x11bc1f0400183ce 0xb2c66280058bda 0x232450882270b5a 0x1e1f385f50bfa) (w 0x1e2a034c06f0299 0x534181807b05c2 0x93a081c22700d2 0x336212ac2cb0c26)) (q (w 0x10f628185fd1016 0x22dc21e81031191 0x1b445c869f0616 0x233c0ed874f16da) (w 0x2304000833f10ee 0x603688b9180a 0x40e35383ab09a9 0x233a002c00513ed))) (q (q (w 0x1b445c843d861a 0x3392000c00110aa 0xc3442a47038386 0x1c660fc82508e27) (w 0x600086c311a5 0xd9c4698b87112d 0x323443b47e786aa 0x7540ed88c5112e)) (q (w 0x842405c06d1172 0x93c125800700f6 0xd3c5d6821f117e 0x17d44668117162e) (w 0xc3442a830b116e 0x20ca003c06d1172 0x1bfc0e48b6d197a 0x323440f8ab5112e)))))))) (q (q (q (q (q (q (q (w 0x1c43b8a6f0aaa 0xdf419a88c50ae6 0x1a7c26c86c31016 0xb2c18688550d7a) (w 0x1b445c830b116e 0x209446087e711a6 0x1e435f40078002 0x201403688b90d3e)) (q (w 0x646780070002 0x2c5c003c2cb06f9 0x21dc18288cd043e 0x20943ce87e716ee) (w 0x234c36187910e02 0x126434f81e903ce 0xc2c45b800109f2 0x322a03cc06d1172))) (q (q (w 0x231444b88770aea 0x1e40dd81d503b6 0x403688b909f2 0x3f42ac8af88003) (w 0x1a7c0f181e7067e 0x233a03cc06d1172 0x10f442a40018002 0x603688b90002)) (q (w 0x1a943018af10ee1 0x14920f1c06d1172 0x79e0a8814d010e 0x7a608d810b0f15) (w 0x233a000c00111a1 0x2c8a000c0010d66 0x27e221ec6810d06 0x12b448646bd8a42)))) (q (q (q (w 0x301c0f481528ee3 0x129418588b7010e 0x215400088c30a3e 0x1b445c88cf061a) (w 0xb84012878a83d3 0xf7c181824f0496 0x44618a11044e 0x26ac2bd88968fcf)) (q (w 0xdf426b835506ce 0x31ec19a82cb1006 0xc2c45b86af14da 0x23142a78521117e) (w 0x234403c887703b6 0x230c28f88c109e6 0x233c18688550002 0x2322419c06d1172))) (q (q (w 0x17d42fe88c70fce 0x1abc41982cb03c6 0x148446088bf11a6 0xc3445b88550a3e) (w 0x1b445c84f30616 0x78e46780011186 0x21dc08580791181 0x55464a8cb70f16)) (q (w 0x78c40581510fee 0x646880011186 0x145446081e9117d 0x233c00088c50a16) (w 0x1b445c88cf0e26 0x6ac42d400191a6 0x1e61c385aa80db 0x10b20d5c3870ef5))))) (q (q (q (q (w 0x47446b41e3870e 0xe1e28e841683d3 0x28aa20bc52318a5 0x1484636442d8d56) (w 0x1c4e3558bee8b57 0x2f9a3bdc5f716d1 0xc34036478b8bee 0x1d7e354875e8fcf)) (q (w 0x3052405c51d19b9 0x155c4d848338d56 0x216e28b8be090ab 0x29ba43bc51718cd) (w 0x1a743ea48978d3e 0x22de2188b0c8fab 0x29d245cc6b31685 0x199440348bb8d26))) (q (q (w 0x22fe34e8bfa900f 0x309a460c6b713f5 0x1a4c63048c3838e 0x231e2878ab2918b) (w 0x1652464c50313b5 0x20ca2c8c591084a 0x1adc43f45958952 0x1f562ab87d49067)) (q (w 0x22fa43fc6971171 0x1a7c64748b98aae 0x230e28688c2917f 0x232e47580731255) (w 0x2336588890d09d9 0x233e2a1854d0831 0x328a468c0151841 0x2a6c25a48d3968a)))) (q (q (q (w 0xe8e00083a291af 0x1e143ec82370b79 0x14cc3ce87a314ae 0x1a842d484f70932) (w 0x128409484e2846f 0x141635c83c50a0a 0x19e436b8abd1609 0xe324d8c69d0ce6)) (q (w 0x1a34012881100de 0x1acc35c89889023 0x27ee1e285de93b7 0x125c4974a2b8b52) (w 0x200c4dd84dd07e6 0x31ea497c80d0f0e 0x198c334850f14aa 0x4a427046638cea))) (q (q (w 0x13ac2368a4694ab 0x18144774a4789da 0x1afc2b385a694df 0x15a45ad85e294eb) (w 0xf9c29284f10cc6 0x20343e4880314ae 0x1afc40289ed096e 0x49a54dc4f30d2e)) (q (w 0x138a559c0110016 0x30ea57cc6b9078a 0x152425a4b0d824a 0x437a83a30832) (w 0x155c3d284b48747 0x4023d2c9bd13da 0x1ba600086e90e1e 0xa0a387c10902a1)))))) (q (q (q (q (q (w 0xa0e08e86ab1936 0x29d21d0c2d90741 0x15545364b43890a 0x2d6e2b284d4968b) (w 0x2da620e84290712 0x25a25b6c3b909a9 0x22d25d6c57b0aea 0x2eb65d688a50ae6)) (q (w 0x2da4037837b0299 0x7fc17c868d06f7 0xe8408e86ab1032 0xb741bd4be1869a) (w 0x47435582f90d1a 0x26621bdc34d0742 0x2644301855514da 0x25f44a08995111e))) (q (q (w 0xd3419a852309e6 0x2da4110830497cf 0x1ec41a686ab121a 0xdbc5f083a117ce) (w 0x2db2486c11d029a 0x2abc0b8841f0a6a 0x7544868b6d8952 0xe8408e86ab029a)) (q (w 0x2f841a683450a46 0x2db63558b6c921b 0x474355881116d1 0x2d6e1dc8b5a9023) (w 0x2fbe32e858f1891 0x2fee20d844d0886 0x1354224844117dd 0xd8c5ad841b17f6)))) (q (q (q (w 0x12a45578b6d02da 0x52c123806f1022 0x2f9c3d8891b121a 0xd141a68be106f6) (w 0xe8408e86ab0696 0x1aac51c851f0a46 0x884124437b823a 0x2bd417887b0921b)) (q (w 0x54a1bdc37b12e2 0x2abe1bd811d00de 0xe841278cc51021 0x55a408c1ff069a) (w 0x16521bcc379048a 0x7fc1278811010e 0xde608e837b06f2 0x1bc48d890d04d1))) (q (q (w 0xb745fa8b690856 0xd2c1a2834d0d1a 0x47435582f305f2 0x2da2408c37b0742) (w 0x8f40a9490d871a 0x2bd61bd811d1022 0xe241dc806f14d5 0x1a3416e8cbf09a6)) (q (w 0xe8408e86ab05ee 0x2bd440881ff06f6 0x2cc627f8b3096b7 0x2abc4868a6b0b29) (w 0x2d6c1a68379048e 0xdec40881ff15ea 0xde608e86ab0742 0xdee41881c910e9))))) (q (q (q (q (w 0xdec0e081c5105d 0x13fc28a893686f7 0x20463418b9e8743 0x13d42ce89e31359) (w 0xa14592490d8a9e 0x28540c5818d054a 0x13427749e38366 0x1b242be86de955f)) (q (w 0x4b42bf84e095eb 0x169421885a08aff 0x2c1e0008b06964b 0x2c7a04ac0010129) (w 0x40044b1f8002 0x2a360008a8c8013 0x1bba37ac0010de9 0x437946ef8002))) (q (q (w 0x1d0600087408de7 0x1cfa3a1c0010e85 0x4376473f8002 0x96e000825a8ddb) (w 0x288241dc0011075 0x45e14a218002 0x1dd6000877496b7 0x2882000c0011511)) (q (w 0x19b43cf4a8988fa 0x21bc28f89648cdb 0x2da6112824e8f3f 0x44c4954b6d80de) (w 0x17441814bc3820e 0x2f9e379874097c3 0x20b2490c9210605 0x21325f7c85f010a)))) (q (q (q (w 0x178a5fdc945090a 0x17e42d485bd07d2 0x1f8441289b50d46 0x195432e4c05904e) (w 0x3c00987d0982b 0x1062610c971002a 0x12b42754c278dea 0x6440d38192986f)) (q (w 0x93c012824a8323 0x30ee28184dc834f 0x25525c1cb830161 0x2632288c51b0a22) (w 0x220a61ec6af0d62 0x26b2621c0f901e2 0xf8c27744fb89f6 0xf0461d4c49921e))) (q (q (w 0x78a61dc6af0b06 0x78e1e283c70002 0x17ba38dc0090e35 0x29c2629c22907be) (w 0x36c3744a718a42 0x15c42b5878c98c3 0x31b61c98c2698cf 0xedc013803102ad)) (q (w 0x46c291818498ff 0xc2c4744c8f875a 0x1a9c3068cc29937 0x2ae2651c62d0c52) (w 0xd541b38999175a 0x1afc40184d709b2 0x32de34c86b309fe 0x25f2661c04d07c1))))))) (q (q (q (q (q (q (w 0x1ddc1e74cc78b96 0x2d8c4474cd98f1a 0x13c266ec0e9022a 0x280c4744ce387be) (w 0x99c13285ff0bee 0x33a618788e899cb 0x171a675c30d1205 0x18b431483ab0d4e)) (q (w 0x26ac2c08b1e99db 0xc2c4814cef8dc2 0x33d6085815099e7 0x269a67bc9a71205) (w 0x326c4814cf986ea 0x33e64c88cf91937 0x18b431784a50d1d 0x33e2317c6ab05b2))) (q (q (w 0x89c6744cf98596 0x18ac31689910bda 0x33fe36186d299f7 0x33da5ffc74317fd) (w 0x250267bc8e90616 0x44c0a64d0197aa 0x3416519876c9a07 0xe2a683c11b12a5)) (q (w 0x42c0a94d098216 0xa0e16c82829a17 0x9944be8a030b91 0x280e316862904ce) (w 0x2496316862b1249 0x280a686ca5b09d5 0x16ea501c97d0d52 0x2502687c27104ee)))) (q (q (q (w 0x17dc2fe897d19da 0x344614c8a2099db 0x1db23dec3c50f79 0x15243694d13820e) (w 0x9041194d158d8a 0x14c27642418096 0x26ec52b87bc9a2f 0x346602983e28f7b)) (q (w 0x168268dc11503cd 0x8da68ec54f09ea 0x1b0c36a42378c02 0x86c37987329a3f) (w 0x34862a28b1e8e67 0x1f844d1867513f5 0x15cc4198827150a 0x155444749fb8d6a))) (q (q (w 0x34962b9859c9a47 0x14ca693c11702a1 0x12e255ec6d3157a 0x1441f14d29892e) (w 0x34b618689909a57 0x258a697c61d19d1 0x15cc4a9888f176e 0x16942a0854f0aaa)) (q (w 0x124c42481cb14ea 0x264434985190d5e 0x1abc35f856708f6 0x159e4c886930a32) (w 0x17fc2fb8a0311d1 0x33e432e89910ace 0x261c67586290c56 0x231a2b3c99119f6))))) (q (q (q (q (w 0x15cc4644bb78a9e 0x18bc5db89529193 0x258c67589911406 0x1abc67d89871192) (w 0xc3c4c84ceb9322 0x159c4a08ceb11d2 0x159e4b889951332 0x2644464862f12c5)) (q (w 0xd346918a6c99d7 0x254a67dc991066a 0x34b44818bb719d6 0x184c30c898712fa) (w 0x25c44cc86af132a 0x26442b38ce91322 0x33ae32286de99d3 0x34bc4a04d238aee))) (q (q (w 0x21b44c8856719d2 0xe5c2a48c088acf 0x302637687e490db 0x1dea244c7970911) (w 0x25f210cc2190796 0x128437747979946 0x2cdc09c887e9947 0x4a409786f499d3)) (q (w 0x1b1c19c86d48253 0x34be11383049a5b 0x2baa698cb9f07c5 0x2b62699c54f19d2) (w 0x15342d34ad98aaa 0x1e5e3cb89409a6b 0x254a69bc4990f49 0x159c4c8811d19ba)))) (q (q (q (w 0x34e6013818499bb 0x2e2a69dc925130d 0x264467c8b3d19f6 0x2b5c4a94d3d92e2) (w 0x2034355888f0f92 0x1afc51c81bb03b6 0x1a4c66e8cfb1a7a 0x13fc3598567132a)) (q (w 0x26644b885731322 0x254c08b8c4a99bb 0x29b4464854f1282 0xdf419a8353132a) (w 0x159c67c826704c2 0x261c4cc897109fe 0x240c18588e91a5e 0x2652130c99119ba))) (q (q (w 0x9840ed888f112e 0x1afc40289bd0ace 0x1acc66e89030d32 0x26444b8899909fe) (w 0x98465b899484c3 0x25c44c88cdd1206 0x312e03d8d0284c3 0x178265bc08301a9)) (q (w 0x54a14ac2950532 0x46c3b64cdd8236 0x12940a98d0b180e 0x142c4a08953010e) (w 0xeda67dc4f30a2a 0x2bcc4474d3d804e 0x2dc3b68af3915e 0x1c403e81c50392)))))) (q (q (q (q (q (w 0x1484538814f1092 0x25c42b3842704ca 0x33dc4c84a718376 0x31645794cf786aa) (w 0x212405b876d01fa 0x1ec040806f12a6 0x5440a689410a3e 0x109c13281bb14e2)) (q (w 0x99607489710ace 0x32ea538c5211959 0x1214579c84903be 0x9942d28a711282) (w 0x996074856712e2 0x13b44be83bf0ef5 0x159c4c885210c36 0x2a6c2a789949977))) (q (q (w 0x3464276851f12a6 0x7ac1288cbb1282 0x295c3e4826505de 0x203c401880d0dfe) (w 0x25c467c84270d7e 0xb441098c870d32 0x894682807b0602 0xc1411389870d62)) (q (w 0x159c1aa826112c6 0x264467b8adb1206 0x142c68381529537 0x341403d8a9b09e6) (w 0xd5467b8305044a 0x2a6e4b885671322 0x254c4ca850b1679 0x26443178cf79332)))) (q (q (q (w 0x2a6c130896312e2 0x1db40b88b8e8c5f 0x1c403e81d503b6 0x10ac133815302a2) (w 0x223a133c5670a42 0x26440dd81db15ae 0x326a683c9710ace 0x266269fc9910c5e)) (q (w 0x31645794d418cda 0xd9c4a08af3915e 0x25c4074826514e2 0x24cc4a042658ace) (w 0x254c65d897d0aa2 0x46c12885cf111e 0x261c03d80310226 0x89411386831a0a))) (q (q (w 0xc141808c870426 0x25c467c862d0c52 0x295c40289ed0ace 0x341c4a9497d9006) (w 0x21c5e481551977 0x1dc26a1c5670a42 0x346406684f10052 0x204124822713be)) (q (w 0x250462c884903be 0xd9c2c988af1a86 0x33e4215842712fa 0x20343e4856712e2) (w 0x53428f8cba8ee3 0x341468c807b09da 0xc146438225044e 0x21262b38a71084e))))) (q (q (w 0x2504424836715e5 0xbbc0f5877114e2 0x264434c897104ca 0x1f2440786ff0ace) (w 0x26446a08cfb101a 0x200c26b856712e2 0x240c54d826112c6 0x2662132cd3f0c5e)) (q (w 0x1afa3b8c9910d5e 0x25c44c8877119f6 0x1dc62b3826112c6 0x18bc481869904ca) (w 0x132cd3f1322 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089819494550180372486),(2,574474002033391393987513073798),(3,104466222489760),(4,1769950938648330244),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(35,12027664488512367419431),(52,761196308224704647),(54,548888),(60,222108194734179),(74,3166850113202627131669033295454382120826470417),(88,1376296),(97,124523196739434889154707464),(103,9003056068993060610221),(111,124824616366432827151122451),(112,837758051981418645),(129,8449599694789079015572),(148,15089828501747556081668),(158,479172073082119325667619339446111248261143),(163,2454458795566616722231602266636319),(183,12617996333166656643094),(185,67103426624814251013980302),(194,990910679573102740),(200,67405731857672160349945996),(206,128655679766700),(211,1044931881915957381),(213,218259904036963),(220,972895731307847815),(241,2028486098790218399601680219283477),(242,972895727750684807),(243,7896161319588161855636),(244,815235655193903188),(250,10773348927599370608644),(268,108203325431501441642864647),(269,7261830582517546880698291272876038),(270,1324114368627269638),(273,8634116660276118233255),(283,255046176864326375480163336233),(288,1035925232752582793),(298,127004935766152),(300,174830805049374),(301,1769972931565568044),(304,15771435095),(305,103915929854108),(306,129199596355644),(307,1058464123422417044),(310,14020088509750529368109),(317,1031442526463664276),(321,8412674663849263308932),(327,108203214755541699464142895),(328,14093884496544902029359),(330,108203214755541699262930991),(333,130870278536229392593764366),(335,8080619758073603588243),(345,562209947727087625842204203496954823041094),(350,7674633752569565028492),(363,1842004136921817106),(376,1433769),(377,103366241058964),(382,99517413433477),(388,10200981545),(401,124826092160020613624643610),(404,812121612837113087063264665670),(407,1099002567986733211),(408,314474552673922235021151223861),(409,75564874335441879278280861),(430,12818825246),(431,21103847432788343848839105142306635796),(433,128655679651999),(444,117110136447129),(445,711654512695975969),(447,80273342496835),(451,1031445275377049801),(452,108311694327940),(453,109411205955716),(454,116008275722372),(455,124804368744580),(458,107599010100150317097787465),(464,963880279541031001),(465,2084287482279466971426255273293812275740530572418982395908),(468,8560262140434175819909),(475,954875284611965060),(476,1026932878649892996),(477,986386185466314899),(478,1026937276964839556),(486,12027664488512367419398),(487,12027736546106405347334),(489,8781695141208057831625),(496,963883583378350214),(497,1035941177416278150),(498,1035945575865442438),(506,99139259408901681300668424),(511,968391031363379333),(512,1067469673342738564),(516,9003056068993060544676),(523,1031441426146336915),(524,15053020595190753755202),(526,112709740839044),(529,113809252466820),(532,120406322233476),(534,990910129817165977),(542,1103508367040241832),(543,2576153250166027710283027342082068),(560,8633932013791847112849),(561,968384434159108228),(562,815243898041131048),(572,1040449725315408017),(580,262472305868950137102397882384),(593,14757800630218742456338),(599,125906229469332),(603,12544200349672429617172),(607,2352999702199755993894608833871892),(615,841837009925958029095454613524),(619,3383679),(623,12617996333166656798742),(626,108313439240333),(637,103367511432038389324652566),(642,12618036865012607426579),(648,116554205831193),(662,126941712488478997090025498),(665,102762421323925919114084425),(671,9224371956933029240979),(689,14832795804),(691,1925272),(703,846786653540582525608260788249),(708,2555846082063747991168796903096350),(712,14967029918),(714,8412688192242479177875),(725,1040449724912705683),(727,15436906723),(737,170160791926406762045179126039182974386198),(741,1062977070777794724),(744,1071984270166614182),(761,959370086871089300),(796,1639370194458083372),(797,1639378441399271468),(800,130307430383788),(805,1648386740300070990),(806,1648378493358686254),(807,1648386740299874350),(810,131407076245678),(817,36573843412016810471006228),(822,1720444882952634419),(829,127243944051482240049889330),(862,1040449725517078681),(870,9003029041897000100018),(871,16846110906),(882,1720444884026638398),(883,1589840494832894014),(884,163423802254450952530827460612),(885,103365905481887),(886,1751958533056086060),(887,1787965337157812228),(888,93394131665628081068408852),(889,1823994134176776196),(890,1842008532686258180),(891,945855437886095507),(892,15384998937023700566036),(893,314471832406338143370275766292),(894,812119194395110487953636663321),(895,3547445),(896,124826092412252981700476978),(897,106389051208817217095589913),(898,14315015698960621871108),(899,3219725),(900,3350799),(901,3547409),(902,1819486138784964626),(903,972877036053012627),(904,3252501),(905,8117535783463230546077),(906,3318037),(907,3350805),(908,8560081978854747472005),(909,19948382936384840604368900),(910,3350807),(913,3547417),(914,3547421),(915,3547423),(918,3350817),(919,3350821),(920,3252519),(921,487303957653347351237809703411875531767812),(922,3350823),(924,3547433),(925,14352044320389790793794),(926,14499618272979467206722),(927,1783483730447679532),(928,1819512527466643500),(929,1842030525603495980),(930,14794766178158820032578),(932,314474553264204533479919493149),(933,14942340130748496445506),(934,124826092304153396034289690),(935,3416373),(936,8412616116498780954676),(937,106389051217826615441072201),(938,1026930671908069381),(941,3350841),(942,126035018123768025208995866),(943,125906229502109),(944,3219773),(946,3350845),(949,3350847),(950,129202415255684),(951,881448370657337264749968695332),(952,1693482663849918568),(953,2150183033198643116711202311913476),(954,28110329535436439895031814),(955,3252551),(957,13208413748962578186278),(959,102762421323924269040902169),(961,3449161),(962,3481929),(963,3514697),(964,129661795582611912733114394),(965,13208413752811003355174),(966,14610298737421724516418),(967,128658364154028),(968,126035018231867610875183154),(969,80273342496875),(970,756685010740740136),(971,1058472920320081992),(973,1026900988382969956),(975,977398225181523992),(976,3449173),(978,1032479776197398126353701290061),(980,122060287959253),(982,113260906021007),(983,66528373022787),(984,128655545508014),(985,900800198816596040),(986,954843394345042004),(987,80273342496892),(988,80273342496894),(990,8376927351593283010995480424947750),(991,963850593599782998),(996,3514721),(997,1035908187637710950),(999,684627416702812184),(1000,80273342496864),(1001,810728206269186100),(1002,126035128849273411341033549),(1003,3449189),(1004,3481957),(1006,3121511),(1008,3449191),(1009,1648386740299874343),(1011,8120721461),(1015,3006791),(1016,657604719426961424),(1019,118757994471557),(1020,977365238222061640),(1021,972888031773327513),(1022,36574286151890077655572502),(1023,9002984003701568995476),(1024,1026930674324283433),(1027,37783396443447944108728380),(1028,8449581680390435315848),(1029,1031442526463713481),(1032,16443564201),(1033,119860593524856),(1035,1032479775975951629076266516540),(1036,1031423831812808851),(1040,3137889),(1041,57126431012802431585845336),(1049,14093884498193632993367),(1052,118211593625671),(1053,65969876167093161339265914265216925700),(1066,15385147562958430838861),(1069,99135754568056224505602065),(1070,1026930674659663941),(1078,841837009926021082789779775561),(1083,12986944728737324933137),(1087,4464580490782332067860),(1099,14020097521897922011165),(1103,711649014467035166),(1115,37783433336941040001228877),(1116,114860497212358231730036813),(1117,103065538353158300222816316),(1118,1026930674659958889),(1119,314474553264218049226603929629),(1120,945889557857576023181557948438),(1121,314471832406347149468475039769),(1122,2535600813381616266739538607964192),(1123,448172077617814162800445661257),(1124,38388007003775089955758153),(1125,7416248718502241697832),(1126,972895730300952708),(1127,123314344747336099095494722),(1128,8634058124478226407589),(1129,1035937876733272169),(1131,19275915537287626663686616996913905672),(1132,8412616104406569263134),(1138,15200662117170553880664),(1145,8412670170691841892436),(1158,309520676712115436784521445398),(1159,1040453574210543748),(1160,15301812341),(1161,125906632220841),(1162,125356406153333),(1164,8412616116501197168692),(1165,128655344148649),(1166,1026930674525741161),(1167,240188780625134525140777033757),(1168,130857387237542),(1170,129208187412649),(1171,954829098210500633),(1173,80273342496888),(1175,34439353320007497334100019086650666873569285840966),(1177,102762421346446116274118676),(1232,954873080286290009),(1233,103366958043230825345597513),(1234,117661972242521),(1235,1556661),(1236,846776247090651269),(1237,14093884498194169839678),(1238,103367511432038939215175702),(1239,6383316631413488566420),(1240,309512818362206001125778497556),(1241,1720444882952806462),(1242,3416421),(1243,12618009843414641926169),(1244,1098977826827378841),(1245,3383639),(1246,3416445),(1247,14056855885013754445856),(1248,2535603292888878138225496202870864),(1249,2535603292888878138225496202870816),(1250,309521885785522518650746675232),(1251,2576175541550174941234547688718396),(1252,2393564522011669845528404686012438),(1253,547207885371119329798789759007),(1254,7969952822025367494789),(1255,118757927362696),(1256,108203214782563847118823494),(1257,977365239832674376),(1258,977347095474798616),(1259,8006697660041149349940),(1260,14130750960895399886936),(1261,15436013655),(1262,2393611563733162676467502080507924),(1263,113260906135695),(1264,88520954478622),(1265,4746633559128757341112566428147860),(1266,14130642861308324216864),(1267,36573474423088291454156820),(1268,977365238222078024),(1269,107598678058756989319151652),(1270,3416405),(1271,2892117),(1272,73753182891143743537709225),(1273,103668968123693699798007840),(1274,2393564522011669832017055712854048),(1275,1044962122311188649),(1276,1040450275608510665),(1277,314474552969101674194794111049),(1278,846776247359185044),(1279,314474552895283167754157989920),(1280,999917878962102407),(1281,1058473467928977508),(1282,1026887242541228128),(1283,725166411693146140),(1284,2535603292888287801877792377241620),(1285,7010478906672380321934),(1286,8458230324885248585012813404741700),(1287,689132662241525788),(1288,127008962560169),(1289,8117540287063462060180),(1290,8191070527389791625358),(1291,2454463750953809599534918328320032),(1292,7379386762146062336052),(1293,689132664657707060),(1294,841837009926003066741935742996),(1295,689132665060360244),(1296,262470492037476332793191841836),(1297,11946762375),(1298,1098981675319402643),(1299,1098995419684708499),(1300,1458239),(1301,886400735498763035597402202185),(1302,12752068743),(1303,11342700679),(1304,720662262310920328),(1305,1556627),(1306,974935),(1307,7969709598505209856136),(1308,134153036538004),(1309,9003074085041173471396),(1310,574473094970082794893887996036),(1311,720662262310903941),(1312,108203546823956623799140390),(1313,977365239832690760),(1314,3514709),(1315,972895731106168987),(1316,1040442028197224580),(1317,12752117929),(1318,684600475916083224),(1319,127554691563656),(1320,725165861937872926),(1321,3449209),(1322,846786653651262990050518048787),(1323,3383655),(1324,14093884494344469831742),(1325,1728678),(1326,131407076188334),(1327,1532070),(1328,1044934630963486856),(1329,972877035851686024),(1330,703187724824897537175839735820),(1331,103367622126017478889357334),(1332,127554691580040),(1333,110512261349512),(1334,38388007003775639376035900),(1335,756674014751826021),(1336,968384432145899668),(1337,972888031169290385),(1338,2454463750953809599533818548191264),(1339,103365838430368),(1340,118757524570133),(1341,7969898751339095335045),(1342,122609909481627),(1343,2576175540340953888138649257287712),(1344,8560262144832491298952),(1345,274854729019115366590001463342),(1346,3449175),(1347,3137879),(1348,17614238560735380151456110419145769004),(1349,2109610787560398836092710112460808),(1350,262468981064678267941168398340),(1351,15385147574505182036028),(1352,13023964333070359429180),(1353,2535603292888472287334577115463712),(1354,1026930674525446213),(1355,564567155771003225575670390932),(1356,103367843486943064869191750),(1358,8560081976655388745861),(1359,1098977826827305021),(1360,2576168112700238546999185020272672),(1361,14130642861308592717904),(1362,3514711),(1363,981897982155882520),(1364,102762273731957281459183645),(1365,14020097521899197399100),(1366,2535588435190149223542019976560672),(1367,999917878961578119),(1368,9003056068993060806852),(1369,954862087519248519),(1370,2535603292888472296343975930331168),(1371,12654903335411828588576),(1372,14093884498192559169598),(1373,810733700538114069),(1374,20771662175345689855908208085115224137),(1375,134153036538020),(1376,604184865318429938479321612420),(1377,73753109113174648558026919),(1378,1099004215777730733),(1379,125906229428372),(1380,9003056068993060470853),(1381,309520676712101926535528972310),(1382,1026918033095172228),(1383,1098981675319574661),(1384,1053946228801650845),(1385,1098977826827509908),(1386,841834289141892124979079913492),(1387,106389936675054051691593757),(1388,106390084249006641569308697),(1389,1482815),(1390,12987512183940916641824),(1391,314466089824209518745889587232),(1392,12618144956902162473030),(1393,8560320698775009263749),(1394,66497856775239681491239059),(1395,62870636653085369849487502),(1396,240188780625143531241661005846),(1397,106390084249006641368006681),(1398,1126034062429560979),(1399,117108659953811),(1400,13171520269062503202904),(1402,14093884494345342246999),(1403,118761685950662),(1404,103366958002694580072947734),(1405,118757793144980),(1406,309521885637935051961304080413),(1407,7674638247921580048417),(1408,1482918),(1409,12752167078),(1410,102763306749625409193877524),(1411,2150128559605231334346751075393563),(1412,1044962122512515238),(1413,16443228326),(1414,959376134184804486),(1415,13171538285660035973180),(1416,118761685827731),(1417,7221379649562506678158902086107156),(1418,103915996954748),(1419,128655545450653),(1420,13356122247),(1421,1482927),(1422,1071984270166704294),(1423,314470321470415540720478142508),(1424,103366958029716727928528918),(1425,8486475169637500076200),(1426,12986944728738331992096),(1427,113262449524879),(1428,1040455769877504071),(1429,7969952817076222886035),(1430,127006345150639),(1431,792726454290980997),(1432,2454463750953809599534917992726550),(1433,2109610786955935926285395390889992),(1434,314474553374930035019505696797),(1435,4464580491881843695638),(1436,8633922999994583081113),(1437,792726454291046533),(1438,38388007003775639510253630),(1439,103366240837765),(1440,66497856896837421320347796),(1441,20106967047813608239381041546313072657),(1442,314474553374930040517265162269),(1443,1035945576267300947),(1444,7969952822025031950489),(1445,124807187701924),(1446,124806717800596),(1447,968391031027835033),(1448,1067447680156934276),(1449,127008962560166),(1450,812120101089506725772176728081),(1451,972875386315767943),(1452,15503605895),(1453,3910970979345934680080),(1454,114852565098911130903347229),(1455,1031423832416747653),(1456,108203214782563847118823462),(1457,37783396443445195127889940),(1458,516135),(1459,122057536045215),(1460,1044931881915711623),(1461,13208332683068834390054),(1462,1044931881915850887),(1463,6494006103054195196039),(1464,900785902145167385),(1465,102763306898245296610058260),(1466,8781668101464324505702),(1467,102763306749625409194074141),(1468,1071984270167023814),(1469,73752444949314401467441285),(1470,846786653983331405525146026057),(1471,1360031),(1472,14093884498194169970750),(1473,12080971928),(1474,118761685925959),(1475,14093884498192089202719),(1476,128655344148625),(1477,103365905481791),(1478,64079746868077093224218708),(1479,968373436022988947),(1480,102266460635152),(1481,1458335),(1482,1482911),(1483,12147687454),(1484,102762974748767778006278212),(1485,106390158035981287140532256),(1486,8376937259345317332081841661321266),(1487,15503605929),(1488,887303695062114436),(1489,1004420928095117432),(1490,62870636594536924620849285),(1491,62871559003799854209179781),(1492,53199119357155448965939336),(1493,115457101795695840444506143),(1494,117658348167263),(1495,115758115495227372037423126),(1496,106390084249003342833516576),(1497,14314948152665208881180),(1498,1711436585663029340),(1499,448172077617814162800781205577),(1500,14020088509750529458235),(1501,14020088509750529450013),(1502,12544308438262711230531),(1503,37480722203628425615786028),(1504,114852565098911131373051949),(1505,707149264137011320),(1506,262470492148165809933201719312),(1507,1040453574143418569),(1508,122060220833993),(1509,108203214755541699262603271),(1510,126037527007077134603403346),(1511,103915996545052),(1512,1720444884563615838),(1513,815241702440665116),(1514,8781695141208057897161),(1515,108203214755541699463929863),(1516,9003002018100078477460),(1517,8560194582591139094664),(1518,7748752016770491319457928652120096),(1519,108312969494662),(1520,130857454854310),(1521,1040449725718479049),(1522,127008023158985),(1523,262463237744553761983627837444),(1524,314474553374930040517265178655),(1525,7859128208856238309500),(1526,113945095817803035383988232),(1527,6235684119378567299088),(1528,14094172729670101811294),(1529,11879301136),(1530,73752518749803148616106132),(1531,7637744768021773295756),(1532,70730204196258027646017668),(1533,900799098633592913),(1534,269902968788186869195566759980),(1535,33551602663459632861003820),(1536,127558852821167),(1537,9002898420463094104198),(1538,7768455063181427584327969562476580),(1539,972895731106521223),(1540,1643872141999194156),(1541,812120101569158100485777981445),(1542,14295670941),(1543,8523368657784785150088),(1544,119860794826872),(1545,604183655912936430039030988932),(1546,71335183682455599869984942),(1547,517285692445250616277695290870702271012946),(1548,62870636653085369849487496),(1549,86869740888159),(1550,2576175539736011349473519827648544),(1551,2576175539736011340464119670374431),(1552,119860593524832),(1553,122408425186410819356295234),(1554,119688342092277903713206338),(1555,262470492037476332790507159556),(1556,128149715970889940585807904),(1557,12544222866020157857817),(1558,15704998065),(1559,7822068058931142991945),(1560,122060220809287),(1561,1040450275608510599),(1562,125731864331660682236395552),(1563,122060287959187),(1564,959366236432547868),(1565,103367843595028905834700873),(1566,15436030071),(1567,66195625320336024197562508),(1568,7969961829225025052831),(1569,954848886466486293),(1570,2352999702804366491168061698342932),(1571,15237582629114894729278),(1572,67103352950438944727679108),(1573,761196308493181061),(1574,2576168112700718175857000131002400),(1575,14093884498194169970782),(1576,109957673066521),(1577,8560329705974398263431),(1578,108203214755541699263078479),(1579,1765480330611507246),(1580,106389051217824415410806801),(1581,106389051190798420002734111),(1582,11946811561),(1583,102762421323925919113617413),(1584,163423802254450953630540414980),(1585,16846110911),(1586,8117540287063193264261),(1587,119687567288493311217205314),(1588,515044718053547161499015979150),(1589,67102983767833649421090950),(1590,17614096571487847391846150224063021060),(1591,7969898762884168753285),(1592,118760477499525),(1593,113643491687329514750935113),(1594,66497856775238581711110277),(1595,2393564522011669832017055712542742),(1596,972877036053045401),(1597,13872496543862660702281),(1598,812120101569158107083049582600),(1599,65289816597521516652134553),(1600,130870499888153826834022420),(1601,1031427680908943508),(1602,2535600813381616266737337235669021),(1603,1728702),(1604,1458337),(1605,309514329740854972839673200669),(1606,38388006895680449608409117),(1607,990909029500002437),(1608,13023946316472826789976),(1609,972888031169290375),(1610,118761685328007),(1611,7785431306752970793092),(1612,69823399128548118870745222),(1613,129204697235577),(1614,1035950523265114246),(1615,8486475169637500256390),(1616,20106967047813608239390048746373120029),(1617,14647106653327127003140),(1618,73752887527039391577047172),(1619,1031423831812767891),(1620,70126147096801536703266948),(1621,118757927362708),(1622,972888031773270164),(1623,7896161314639889727633),(1624,12027736547755672788998),(1625,8449581680390569533588),(1626,122609372602526),(1627,62871559003799853940744334),(1628,118761685926095),(1630,761195758468890769),(1631,9002984002601856114836),(1632,127006345150633),(1633,963883583378350217),(1634,8560081976655523029127),(1635,8707921676259843932260),(1636,106389051217826615440695321),(1637,1040457422433755271),(1638,8449599694788474871961),(1639,118758397124744),(1640,115457101795695840645857311),(1641,122060489294039),(1642,106390158035981836895911967),(1643,314470019017617729175188652064),(1644,2150187984958800258232302042628102),(1645,7563957791726800871560),(1646,972894627769155717),(1647,534855084371945943980223701127),(1648,122610379243678),(1649,1040453574143393927),(1650,8670784956893873643623),(1651,2454463750953809577013621186773060),(1652,299612925046774271741704544281),(1653,115457101795695841048772687),(1654,8671014666863148605543),(1655,4259615217133407037068699517697311712884391967),(1656,1044961020786090148),(1657,129204696850473),(1658,972894628239057043),(1659,71032213866839452890677310),(1660,1925297),(1662,1360019),(1663,14020097521899197530204),(1664,71939757281747201695604808),(1665,720662262310830213),(1667,1585396272255975509),(1668,7859209275848755560580),(1669,972894627769245832),(1670,122060287959206),(1671,107598678058756990325727277),(1672,2251609936497372893390938420232236),(1673,8670676863907626270852),(1674,14020088509751603454037),(1675,972895731106242695),(1676,1035941177416278183),(1677,64685353584114365721976985),(1678,106390084249006641502658592),(1679,14020097521899197530172),(1680,21104030009139818081447655068085469228),(1681,115457101795695841048797263),(1682,106390158035981836896362576),(1683,972894628239089817),(1684,102766479715710725496938516),(1685,1035941177416278159),(1686,14020088509751603191861),(1687,15503704233),(1688,7600959387707163091078),(1689,7139717702069052737308868095942681),(1690,106389051190801168849281056),(1691,1032479776197398126353835532365),(1692,8117540287059636330629),(1693,129208186904678),(1694,954875284611965065)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755307,get4 s2755307 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755307 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2662317c6190421 0x47467b4849967a 0xd544b885671322 0x21244ca497d934e) (w 0x14544d3884986aa 0x258c4be82671282 0x99e4b8899104c2 0x25f6447833f1329)) (q (w 0x2a6e4c882671935 0x1f24683884906f9 0xcd467c8771101a 0x99c481869904ca) (w 0x25c44c8850b1536 0x1fee29087fa9093 0x25f454dc1db1a4d 0x258c42489530a3e))) (q (q (w 0x99c481826504c2 0x15ec4cc42658ace 0x21261cb89ea84cf 0x344a4f5c68d09e1) (w 0x22ba579c5670226 0x25c45ca826784ce 0x153c5364c9b84ca 0x264464d8cf29977)) (q (w 0x28bc1334cf391d2 0x994579826792e2 0xb8469884f099ef 0x1ec037876d095a) (w 0x76c3fd8cf7029a 0x15a41308963084e 0x1db6679856704ca 0x13c411387fb07c5)))) (q (q (q (w 0x125c1b3830503aa 0x27b42bd8aa9115e 0x109c3b888051332 0x9942b4826112c6) (w 0x25c44c8850b0d2e 0x1db44478cf30ace 0x9941338c9b1206 0x147c3d4426799e6)) (q (w 0x159c13389530edb 0x9942b4826112c6 0x99607f86ee84c3 0x7c022845f0745) (w 0x12e454c883301b6 0x34dc4dd84d7096a 0x24343e187c113da 0x1b0c2a785730b3a))) (q (q (w 0x197423d89951332 0x187c31586050c12 0x17d467c89230c52 0x25c4285869704c2) (w 0x99e24c89910d66 0x17d467c8b6d15e5 0x79c1d1c56704c2 0x99c47484b103b6)) (q (w 0x34ea30fc56712c6 0x17d44c88a030bee 0x258c13388e904c2 0xbbc4d889948ee3) (w 0x154434b81eb12fa 0x2aa43d386ff01fa 0x223c4c8850b1206 0x331a486c9710932))))) (q (q (q (q (w 0x21c4a08c7f0c06 0x243412881450292 0x264467c86290842 0x23a425882610bea) (w 0x2b5a0a2c56704ce 0x6ec0ea88af0aea 0x27b43e18567029a 0x264428589031552)) (q (w 0x5144b88499111e 0x5164b1861f0ee2 0x21c30fc4950cb9 0x99c47481450102) (w 0x109c210862b12c6 0x17d42b38cf90c52 0x34044c3414584c2 0x18b431585ff0c12))) (q (q (w 0x99e13085f51322 0xe8c0a680810c3d 0x108431581db0ff6 0x17d467c8629084e) (w 0x159c13388e904c2 0x49c2c98c368747 0x261c4e7802f19ca 0x2f542908a7104a2)) (q (w 0x10ac213862b010e 0x17d44c88cf90c5a 0x159c13388e904c2 0x25042fe8d3a8843) (w 0x99c47483a30842 0x12c413085f5028a 0x18243cb41459322 0x254c67689870c0a)))) (q (q (q (w 0x9842fa8991028a 0x99c49288e884cf 0x5144a98ced130e 0x51613085f51322) (w 0x138a130c04518c1 0x99e09486f50796 0x160c26e845f189d 0x1d143dd855a8747)) (q (w 0x109e31a86d48843 0x22ca215c31f0e19 0xc3c058455b972a 0x187e36386d48acf) (w 0x1c32314c1d1114d 0x34dc20c462b8de6 0x18b62be85830d86 0x2a5a1a8c351152d))) (q (q (w 0x309a379c115069a 0x2882386c3990782 0x1bca10bc3c9042e 0x1dc644986f383b6) (w 0x25d23cbc2d91371 0x1bcc3ddc8870ab2 0x21fc2b388650a82 0x26e43dd47fb8b62)) (q (w 0x25ac43f82d90d52 0x159c47d88650ff6 0x16c43b88a4c8f77 0x241c2a8854f0a82) (w 0x21fc3dd854f0ace 0x1fee11885ee8ee3 0x224a447c6f31111 0x293444786a90f2e)))))) (q (q (q (q (q (w 0x153c2a885410ace 0xc023b8c7bb0ee2 0x672360c6c117e2 0x6760a2830106c2) (w 0x1eec2a78771120d 0x1894380477190fe 0x1aa451c47978c4e 0x1eee5e788930de6)) (q (w 0x264a457c2af0e7d 0x2cf2474c62119fe 0x13e44ba890395b6 0x248e3658baa921b) (w 0x1b8c22f86c90831 0x1b2438049258dca 0xe5c1c9870d03c6 0x23ea0f1c0ef0932))) (q (q (w 0x1c6a4a0c90d0616 0x1b456b80fb0382 0x117c3a5495381b6 0x19cc33686df0856) (w 0x6642d2442b97a2 0x121a4b1c92508aa 0x1b8a243c455085e 0x233a4b8c6cb0632)) (q (w 0x15365e8854d12c6 0x153c48387bb10e1 0x1ba400f84b50a82 0x1dc44a980e901b6) (w 0x1f2426e80450616 0x200c40689ed1376 0x250435f8b37100a 0x13e424c86b30d2e)))) (q (q (q (w 0x1e23ddc56700da 0x233e1e083c50e96 0x25062ab85490f19 0x25da158c2b1115d) (w 0x7c13048af8f76 0x27b44dd84b509ba 0x1afc59b88051006 0x13e424c86b30d2e)) (q (w 0x1144a9426180da 0x20344dd87c909ba 0x1a5c35f8b371006 0x98427c84990d66) (w 0x1eee3dd899e84c3 0x1dc43dd854f04c1 0x1dc62b388af0616 0x1c361c983c70e19))) (q (q (w 0x173a3ddc4390c71 0x15cc4cf48af8c7e 0x258e4ba89538ee2 0x25f62d6860b0b8d) (w 0xd8a134c14504d1 0x5143c74363828a 0x261e0a28ac28f1f 0x1ec24c8c14515a1)) (q (w 0x51458b47b1828a 0x3e0a2800e932b 0x4a4ccc1451711 0x51400a4013828a) (w 0x26c60a28c2c802b 0x1182501c14517f1 0x51448d4461828a 0x278e0a289e29237))))) (q (q (q (q (w 0x2342561c1451671 0x51411148d1828a 0x88e5da8992828b 0x154568c14d10e5) (w 0x9b4138821d0472 0x1d8439a834304a6 0x138c1e787790efa 0x15c4074806d18c2)) (q (w 0xfc06047618ae6 0x9b413880570472 0x1d8c3958343039a 0xc08087150e22) (w 0x1b1c0dd817b0ec2 0x10ec69b85a70dba 0x126421783930872 0x1dc42ba830b0ace))) (q (q (w 0x1ce400f84b3046a 0x20144de880f0e16 0x20343e488031376 0x1acc27c86970d7e) (w 0x9d405680c0807f 0x15e1a1825304da 0x18e2056c27303e9 0x94c31c40c184da)) (q (w 0x2b40608239043a 0x169c0e680570dba 0x1c041f483ed0d8e 0x36c07680dd09c6) (w 0x15d418584990dea 0x26ec407870b0e72 0x1dcc40687c91006 0x1cd43978709003e)))) (q (q (q (w 0x6ac20c872d0eca 0xfc3a587e918ce 0x1afc40289bd0446 0x12cc35984f912c6) (w 0x1dc42b8856b0d2e 0x15e11a856700da 0x2b641b81df02a1 0xd744d340c190b2)) (q (w 0xfe424280c10357 0x149402b83c700ba 0x88c01f877307ce 0x201440689bd0f0e) (w 0x12cc00f89630d7e 0x1acc34b84d90962 0x159c036830b09f2 0x15cc2b8857501d2))) (q (q (w 0xfe11a87710ad6 0x15e34b854f19cd 0x1acc24c803f12c6 0x67201fc23509f2) (w 0xb64354805d95a6 0x1c6a060c96b11f6 0xbca0fac06d01b6 0x26e444a421d8f62)) (q (w 0xc2c060425385b2 0x2a7a01fc03f01d2 0x25ec36d82d10d52 0x188431389010f2e) (w 0x30640289bd1006 0x1b4c36b83410c71 0x2be43f28bcb0cde 0x10643b9873b0dea))))))) (q (q (q (q (q (q (w 0x169c0bd86dc84eb 0x3b413a842f0872 0x15ac2b8856700da 0x7c2a782350ee2) (w 0x20144de849900ae 0x1f244018a571376 0x13e434b86bf101a 0x1aa412942758d66)) (q (w 0x9d448488731306 0x258c2a786bf0182 0x13e435986970932 0xfc074830b0ace) (w 0xfe11a87710ae6 0xcd44438b3512ed 0x1aa416c8a391372 0x159c432896b11f6))) (q (q (w 0xfc07482350616 0x3064f08864807f 0x2254129c34d1471 0xf1e0ed888684eb) (w 0x223c3548253110d 0x8d401f896284a7 0xfb62a7887e807f 0x1f4a217c03f12ee)) (q (w 0x10bc4b1443b801e 0x2e5443a442f846a 0x12cc08a82528967 0x94e11a88650a82) (w 0x1f4c1be827d18e9 0x584027899504d2 0x6cc0db82a302c6 0x21ec44d8367060a)))) (q (q (q (w 0x1504060825310b2 0x9f635489b884a7 0x159c43f8b6304a5 0x15cc01f85690616) (w 0x8d43b8842f0b0a 0x2f1201fc23512c6 0x7546574253855e 0xbcc42c889b106e)) (q (w 0x2f611c80bd03d6 0x1c2c39c803d006e 0xec02080bc806f 0x854129803709c6) (w 0x5ec0be8a210b4e 0x1b426c83350682 0xde385873901d2 0x6ac42c8caf106d))) (q (q (w 0xabc12985a70376 0x1dac12c803d0536 0x1d2c3f9864b0832 0xdf201ec21500da) (w 0x6ec484835d0f62 0x8e415682530b4e 0x85401e84e30076 0x16dc31a8a21051a)) (q (w 0x1b426c80370dba 0x8645dd873901d2 0x15c42b58c670dde 0x26ec407806d0aea) (w 0x20343e4880314ae 0x1acc35f8805137a 0x159c18584b112ee 0x3ec07682350ee2))))) (q (q (q (q (w 0x12d401f85330faa 0x1afc402849913da 0xde34b86b309f2 0x18b467f82d71739) (w 0x12d45dd80370d86 0x201440189ed137a 0x1acc34b84990d7e 0x1b4185877109f2)) (q (w 0x3b401f82350ace 0xee6878342806f 0x21cc56881db1129 0x2884147823900aa) (w 0x1b742db8635042e 0x16a438086c70076 0x36c06e84e319b2 0x1c443b281010006))) (q (q (w 0x26d44de89bb14ae 0x200c63384190e72 0xe5c1ce880f100a 0x15ac02b86bf073e) (w 0x1a5c24c85710ae6 0x1b418584f90d66 0xfc11a87710ace 0xe4bb803701d2)) (q (w 0x16cc08080dd0e01 0x1b0c3168cff0e2e 0x26f425a839f0006 0x1afc402880313da) (w 0x13e435986970932 0x159c036830b0ee2 0x21fc01b803f046a 0x23ec37988868007)))) (q (q (q (w 0x1b445ce403790ca 0xf63768bb28077 0x15042a78559006d 0x8d42b3830b0006) (w 0x265a001c03f0b62 0x1dc4001896f0ae6 0x8d44a94003846a 0xe00189750006)) (q (w 0xfe001856710ad 0x3ac1ce82670831 0x317c25c84b5177a 0x13e435986970932) (w 0x89c4f689bb131a 0x1afc17f88051006 0x21cc5d682d906ce 0x13e4359869709b2))) (q (q (w 0x25dc2b58571007e 0x3762ba8976817b 0x3b6484830d10e5 0x21c56840bd817a) (w 0x15c1f6885d01d2 0x16c427c86b30932 0x75400188ef026e 0x2f44cf88b512ee)) (q (w 0x40600180b0817b 0x221a05ec0dd0179 0xd3444a40dd8c52 0x21cc4c180f31906) (w 0xfe01f80bd01d2 0x2afc0bec21f0f61 0x1aa430c891b0496 0x21fa0d5c91303fe)))))) (q (q (q (q (q (w 0x4c21d403f807e 0x7ec2044215802a 0x3b210cc619042f 0x7ec678403f807e) (w 0x14940a842538c32 0x1b7421c877307ce 0x26f41298ac3066a 0x1afc1c8801f100a)) (q (w 0x15ac5d6805703aa 0x126426c84b10ae2 0x1b427c86b30d2e 0x260c16580e9026e) (w 0x40405e899f12ee 0x12ba01fc87f007e 0x246c1be405781d2 0x75450340bd86c6))) (q (q (w 0xa3e100824c84b3 0x1dea10dcbcb0435 0x16f214dc9d10fc6 0xdac18242ad8b52) (w 0x214407e8858855f 0x294444342d79576 0x73c0e9882e86d7 0x21d40ec8830873b)) (q (w 0x79c470439d873a 0xb3430e824e8813 0xd463af8350885f 0x1f4221dc30d10c9) (w 0x2afa257c1070226 0x25da259c6a903fe 0x67201fc03f0a9e 0x16ce179856783ee)))) (q (q (q (w 0x2632314c2d9173d 0xfc4cf464b9422 0x1a5c6488d1c807f 0x982363c4f90d66) (w 0x9861f686c719d2 0xcca0fac0ff03e9 0x6ec0f343338d06 0x3a43e485a10d8f)) (q (w 0x12c435f887f101a 0x13e4359869709b2 0x1b6e0b089e28da3 0x288a376c6c50eb9) (w 0x28444b5470985b2 0xb845cf471592da 0x1cae1b082688e2f 0x20343e48d33133d))) (q (q (w 0x13e435986970d7e 0x1cb601f887312ee 0x1b42397c0f316e5 0x25dc4cf875f8a9e) (w 0xc477872d007e 0x1a2c30989f6807f 0x1a2c4fb472d973e 0x9823b0c615173e)) (q (w 0x1062130c5730a9e 0x2e6c592812908aa 0x15cc09c80f70b4a 0x98443841398706) (w 0x1f242b98b370272 0x200c4dd8a99101a 0xfc35986970d7e 0x156a09cc4f90932))))) (q (q (q (q (w 0x15cc59b8871025a 0x241c01f813907da 0x16ca09cc13907da 0x3302130c2d9069a) (w 0x98443a888b06ce 0xe0c316826705b2 0x3a440189bb0932 0x219439780f701d6)) (q (w 0x1afc40289ed0202 0x4e435984f90d2e 0x18b2075c03f0b0a 0x1ebc27c86970252) (w 0x219407b80eb09c6 0x26ec40281390932 0x1a5c01f86bf1006 0x1baa075c6b309f2))) (q (q (w 0x4041a688a70596 0x221c01f858501ba 0x3760758b630272 0xbfa05ec1630179) (w 0x2f40c640eb8d16 0x4e406e88fa81ef 0x113c16480a481bb 0xd8c07b818906fa)) (q (w 0xb640ce40bd817a 0x4a617981f701ef 0x2c541b2821f1605 0x3744ba42618252) (w 0x87c15740dd8272 0xfc27c8902855f 0x986074826087db 0x982271c07314d5)))) (q (q (q (w 0x98608080dd07da 0xec38085db00f1 0x1b7c4b8861f063e 0x336201dc6c309ae) (w 0x10ac38687010bb6 0x11434b835b0262 0xe043a587690532 0x137426b86df08be)) (q (w 0x126435984f91376 0xe0422f874b0076 0x135c25d84dd0dbe 0x15244f689bd1376) (w 0x2cdc40288030aae 0x1b0c59e86bf10fe 0x13e435986970932 0x4e44ba403b807e))) (q (q (w 0x1e606e82610076 0x23ea06ec91b049d 0x102203cc13900f2 0x278400184d90962) (w 0xd3459a88868273 0x161409c4261866a 0x3a409cc03f0ae6 0xfb64678700863f)) (q (w 0x46400b8a2f10e9 0x2d8c09c81150212 0x4e618f803f0b0a 0x244c30d891b04a1) (w 0x15cc4ba431f83fe 0x40409c8409807e 0xfc2b988fb00f2 0x1d7c2a888928273)))))))) (q (q (q (q (q (q (q (w 0x10ae48681db0da2 0x1caa2adc22514d5 0x10ac01f45b386ca 0x10ae09c80790202) (w 0x1d7c2a88d1b1125 0x187e26c84b10da2 0x984179824506f9 0x13e459e8355029a)) (q (w 0x4e4215861f007e 0x187c4ba810100f2 0x40403c81390856 0xec30f8974848b) (w 0x404215824501d2 0x1b42122c13900f2 0x23ec0ed887b0aa2 0x136425881e684c3))) (q (q (w 0x1e409c82610857 0x93a03cc2450202 0x241a080c2490c5e 0x4e403c80e90076) (w 0xe64636403b848a 0x4e603d87b280f3 0x1932122c3630609 0x15241f642618532)) (q (w 0x1acc34b84990d86 0x28bc25743ed8706 0x2ddc1b5888703ce 0x12c435f880513da) (w 0x1acc34b849909b2 0x1614453803b09f2 0xdae204803f0ae6 0xe0438682d507d9)))) (q (q (q (w 0x15cc21d42d5872e 0x2c401f803b06d6 0x1bbc4a0436b8006 0x12ec25a80ef01fe) (w 0xf3c2ed8bcc87db 0x15244a082d50eee 0xfb43618d3706aa 0x11426b8c4f08be)) (q (w 0x1f9c4f689bb09ba 0x126434b84f90d66 0x3bc07f8be685ab 0x29b425c8bc112e2) (w 0x313c022829905aa 0x26f44dd84d709ba 0x2cdc402880313da 0x1b0c59e86bf0fce))) (q (q (w 0x13e435986970932 0xb561b5803b007e 0x1c6c37a854d078d 0x3f407f804503ce) (w 0x12ec26e80e901de 0x27b44dd84d70f92 0x2cdc4028803101a 0x126426c84b10d7e)) (q (w 0xfc27c86b30d2e 0x4dc036836b0076 0x1c6c37a854c879f 0x3e407780ff008a) (w 0x135c3e484bb09ba 0x200c40689ed1376 0x1afc3f38b37100a 0x13e435986970932))))) (q (q (q (q (w 0x10ec1b5803b007e 0x1d821e7c03b079e 0x28443e543ed9492 0x1fdc0aa806f0f36) (w 0x4dc38d825901b2 0x150c2a8870d0262 0xe5c1e285250e2a 0x136425883e70732)) (q (w 0x1141df83cf0702 0x1afc40189bb09ba 0x126435984f90d2e 0x24f2204c36b166e) (w 0x1d844c5443b8e5a 0x41c3db443b8876 0x6ec0f3802f1126 0x2db4207847b0b4a))) (q (q (w 0x21c165861d04a2 0x150c4ba44218842 0x10ec1e489450842 0xe4427c84d90962) (w 0x10861df84370702 0x12642108aa912e9 0x1f2426e840909f2 0x200c40689ed1376)) (q (w 0x1a5c24c86bf100a 0xdac01d84f90d66 0x21c21e7c3cf05aa 0xec1e782d5061a) (w 0x19cc0cd874c85ab 0x30ec0f18079124a 0x135c07784b50726 0x26ec26e80450002)))) (q (q (q (w 0x13e434b84b90d66 0xf1c0f341e38932 0x21fc36880e901fa 0xdac01d84d90962) (w 0x71424343cf85aa 0x78c43285a10b3a 0x11400081f50f32 0x26ec3e484b509ba)) (q (w 0x2014401880d13da 0x1a5c35f8b3710fe 0xc34036836b007e 0x1acc27c803b05aa) (w 0xc05883cf0932 0xe21883f28003 0x135c36f857312dd 0x1acc34b86bf1006))) (q (q (w 0x4311862709f2 0x21aa000c001132e 0x2b241fb403b861a 0x2244079886e807f) (w 0x2c6c0fb821c81e7 0x78e07482d9033a 0xf202ec2d900b9 0xdae14c82d584ee)) (q (w 0x78e00081e31209 0x4a40868a231255 0xb64000834d1352 0x1ec42d98a4a8253) (w 0x135c5c343cf8696 0xd541b3879d1162 0x12644cd89a7160a 0x4a40008891133a)))))) (q (q (q (q (q (w 0x153c4ee412983c6 0x1026661824e83c7 0x4a600081291209 0x13d4210c00112e5) (w 0x1a744cd41298252 0x10be042842e8863 0xd344d489fd0179 0x10ee32985ec817b)) (q (w 0xdf2243c06f1255 0x1bc3dc454383ba 0x1ec03787b68a9b 0x4544c882f28bb7) (w 0x18b64f785328c3f 0x17342e480310801 0xb6c0fb82688803 0x31da317c2f705e6))) (q (q (w 0x172a329c5750386 0x1002368c63d074e 0x10ea386cc831696 0x102221dc269028a) (w 0xb7c2e8846f1236 0x10261138b9f0e5a 0x104420a846707c9 0x8041d785ca8e2b)) (q (w 0x199c55a471b8c36 0x1cae58c838a8ccf 0x2e2a397c2271639 0x1b5c4d5875f866a) (w 0xbae17585ba8ec3 0x291426b881d0ec1 0x79c07484b90f3a 0x1b0c24c84d90962)))) (q (q (q (w 0x76c64588908ec3 0x15cc16587610376 0x266c2a786a5133a 0x4094842110de) (w 0xcd40dd837c8ec3 0xb2c36b8aeb06aa 0x267436185731356 0x27b43e1879d09ae)) (q (w 0x3e425c8a45103a 0x1a9424c899b0a9e 0x108400081290ec2 0x302431c4421946a) (w 0x108427a89728ec3 0x11bc66144218002 0x12e44f7859c88df 0xf2c1e48c268ec7))) (q (q (w 0x6e00d83f68ed7 0x1dc6516837516d9 0x246a204c6130811 0x3f444a477994be) (w 0x1e5e5228aa88efb 0x2d52316c62d0b39 0xe0403c4799890a 0x1ebe2d9878e80f3)) (q (w 0x24aa3f1c08714c1 0x8242e647e780e2 0x18144b543af875e 0xc2c058487f91c2) (w 0x233e5378982911f 0x2352486c60510cd 0x372492c8fd0c0a 0x89c5354941828a))))) (q (q (q (q (w 0x21c4a04953810e 0x60c04b80949283 0x258e2fe8000812f 0x1c324c8c5b305fd) (w 0x1f43f3470d83fe 0xf4e32883d28fcf 0x9a24eec48b0429 0x182c51d49e39802)) (q (w 0x27f61b1878e93df 0x5d2503c6b916f9 0xb45d04a118a76 0x90614e82409477) (w 0x1b4214ec17704b1 0x10dc3ba46d18c2e 0x292635b8af48eeb 0x313a528c51f1a15))) (q (q (w 0x1a4c67f4a6f8d5e 0xebe35483ae953f 0x2a321e9c61107a5 0x1a7c5e04611870a) (w 0x1c0e2808702951b 0x1ba22bfc49f0afd 0x1ae451546e980da 0x2b260368c609457)) (q (w 0x21b2568c6b51a45 0x3e40fa486d8d42 0x250630a894083eb 0x1e9240bc69d102d) (w 0x1ae43de47a58d3a 0xe061c087728f7b 0x1daa3b9c38319b1 0x1aa4386476b8706)))) (q (q (q (w 0x2b4e3598b308e1b 0x194a343c6870d81 0x1ae413346538a02 0x4f628b813c84cf) (w 0x8da360c5f91455 0x41c36d4237872e 0x2f60e880bc8db7 0x6ca329c12d0ca5)) (q (w 0x13dc49c4a2b82ca 0x3f447a4af389ea 0x5840c44af59102 0xf9c26c840895f3) (w 0x200446d4b059312 0x226430288a8962b 0x215c2ff8868962f 0x243648688569633))) (q (q (w 0x200458a860311c5 0x23bc2ff898c9003 0x2c56345830091c7 0x2632598c3d90715) (w 0x23fa59ac9830bee 0x25b259bc8fd0bee 0xd543724a05940a 0x17c43458643060e)) (q (w 0x135c54c83bf0bde 0x137259cc5731376 0x17dc4344b4b8baa 0x17dc49e4b6390ce) (w 0x17f44bc4b778c06 0x6125becb771276 0x26640694b89805e 0x2e7622f8d109717))))))) (q (q (q (q (q (q (w 0x2e8604d81210325 0x125d5c0b5036d 0x8045714005844e 0x190c58e4bb38b5a) (w 0x19c44d986df06aa 0x2c7626b85731672 0x27de1c7838b13ed 0x15f424f86c90a59)) (q (w 0x2ce608787d28a5b 0x24aa572c10f15c9 0x141c5b84bb5821e 0x4c00a838896e3) (w 0x2c725dec3b50762 0x525e0c6b7044e 0xc344b9453f8a7e 0x15f424f84e09797))) (q (q (w 0x1bbc099883a979b 0x1b9459484dc97ab 0x46c3e84b299366 0x1ec2434bf18216) (w 0x2fe61718b82890f 0x29f60d78a7d036d 0x250a613c1f705e9 0x2422616c84b00c6)) (q (w 0x140c49c4c3b911e 0x141c281885e98bf 0x319e186886098c3 0x21d262fc4ff18bd) (w 0x323c1414c6d838e 0x34c1428c6898eb 0xe0c1c284dc98d3 0xeac29184cc8707)))) (q (q (q (w 0x31fe11882fe870b 0x172641c5231965 0x4c45ea4c8b823a 0x97c2304bd59076) (w 0x326e035814c88c3 0x1b7a659cbd1132d 0x11843c7426184c2 0x26cc503446186ce)) (q (w 0x331e1ac86e49987 0x228266cc10b0f71 0x330a65ec83d197a 0x2d94661c9bb09ae) (w 0x148c6564b658f7a 0x188c3608984995b 0x1cf414b8c5699cb 0x315e67286c116d6))) (q (q (w 0x192e1df83c50c95 0x1ee2673c11b0f71 0x2cc42084ce9815e 0x148c04384170756) (w 0x2d2c5244b319766 0x17f44a34a49893e 0x17f447a4ced931a 0x17f442f4cf191fe)) (q (w 0x46c6544cf390d2 0x287e50f88729953 0x153267bc1250f9d 0x15363fb81550216) (w 0x33e6245848f001d 0x137a605c0611815 0x2952097c12f0796 0x14143994a558942))))) (q (q (q (q (w 0x89c5814733878a 0x33ee03787d09607 0x33fe4b984fd1285 0x1cce4dd8a570e65) (w 0x1582680ca0f02ad 0x64c0c484430a6a 0x34641824d0581ae 0x337603e8cdc9a0f)) (q (w 0x153c2f287dd0445 0x34344a883bf0426 0x1894311876d09de 0x24fa3eec6b11326) (w 0x15a42fe87dd0a42 0x135c5298bd10d7e 0x1a4c35788151036 0x147c54d47dd9326))) (q (q (w 0x15544a8888d1a17 0x1f74474c8e90a9e 0x223a3eec9930d26 0x269c1828901044e) (w 0x205426b86e106aa 0x23a435786230c4e 0x264c34987dd130a 0x23a664384ea8fbb)) (q (w 0x10423eec7dd12dd 0x29c404388cd0062 0x17f4473893f0a42 0x17841df85f50bfe) (w 0x179631286230bca 0x189611a888f131d 0x142c49f8be512a1 0x17944c2896f0a2a)))) (q (q (q (w 0x84c37088270fc2 0xb644d3830306aa 0x263c35786230c4e 0x46c60387928bcb) (w 0x254453884a50216 0x25bc28a850b127e 0x1794480862511ce 0x263c3ee84f3131e)) (q (w 0x18963288b788bcb 0x2612313c68109d1 0x294c35f85f7173e 0x25ec5e88695104e) (w 0xf3c45684b30af6 0x146418788e7172a 0x21ac4c782d90d5e 0xec48047dd92de))) (q (q (w 0x265c4b085e50fba 0xcfc55a403b931e 0x239e0e385550fbb 0x25ee0c28ca90999) (w 0x315422b867509b9 0x13b42c683e2930b 0x19f41994b7989d6 0x69c045824e8667)) (q (w 0x19f635789688117 0x237c4b2860512b9 0x119c00983e291bf 0x1a5c34c88f69953) (w 0x104c30b83bc9a1b 0x1b6433086dc9a1f 0x13b429b85928db3 0xb1c06b453789de)))))) (q (q (q (q (q (w 0x146449342c78926 0x13cc35f89d48dbb 0x20dc04188f4924f 0x1a0c3468cbe9a23) (w 0x346e0e48c849a27 0x2d361048b4d15c5 0x39a691c5450831 0x13a2693c4ad05c2)) (q (w 0x31f2698c38b071a 0x1c4c00b4c7d8a1e 0x15042a785550f6a 0x34ce046814c8e27) (w 0x8b43c782a717c1 0xb7c4d8478f84ba 0x34ee2428a8a9a6f 0x281a69fc1f90491))) (q (q (w 0x30526a0c49f0afa 0x33ea6a1c41b0882 0xdcc6494cfb80f6 0x2cc438a8a2d16da) (w 0xdce043861b0756 0xb641e78c270b65 0x1ec43174715934e 0xe21b80028c5f)) (q (w 0x12943b68c9d09d9 0xf0c1f944378a3e 0x142c56a4b3198aa 0x11745104ad58d2e) (w 0x996077826496db 0xf8a64ec3e309e1 0x201c25c4d4588ce 0x15e62bc859c9a8f)))) (q (q (q (w 0x11e2f080470bbd 0x13c26a3c6971a8d 0x26526a4c38d0716 0x6ac3e94d4b8166) (w 0x1e56187830d0f2a 0x15042aa8c3909a9 0x1a7455e4d4d8d56 0x353e08d84d2957b)) (q (w 0x17ca6a8c51f09d5 0x156446345f3823a 0x1bc03d87be9aa7 0x19cc33c8a089aab) (w 0x1bc634e86f105de 0x32b44a3864b1179 0x2bf433889f5111e 0x136445a8bad190a))) (q (q (w 0x7542aa84ff146a 0x181435f464b8376 0x32b62a7899e9413 0x27b44da88490969) (w 0x1ae439948498d42 0x169a399c06100b6 0x18926abc4810aa6 0xcc5c4462587b6)) (q (w 0x35c23580cc9713 0x33a26acc1dd08d7 0x74c0a780cd0216 0x33a62c58cd2829f) (w 0x356e2b8847d15d1 0x35760ce82df04d1 0x89c134832d060d 0x357e60082e115da))))) (q (q (q (q (w 0x129420b8c070f71 0x23ba6b0c9590a3a 0xc34187890903fe 0xbc6b08d6390e6) (w 0x35864ac899d04f6 0x333a6b2cd631339 0x359e57b8d17009a 0x42c3dc84a50a3e)) (q (w 0x35964ac802f1aca 0x33b43c183f516a5 0x8f42d38b330f8a 0xfd602a89470a2a) (w 0x2abc3c285691851 0x23bc046860916aa 0x213c242851507ea 0x6ec0ef8153128e))) (q (q (w 0x13442a0839102a2 0x129428f84d30066 0x25646b08d650d4e 0x2ef21fac977133a) (w 0x243c276852f08da 0xfd46b14aaf894a 0x157400743f5933a 0xa0c4394b338abe)) (q (w 0xfd4477820f061e 0x21ca141c959133a 0xcc61d830f169e 0x25644ce88ef0506) (w 0x2d4e1e884ec8507 0x13aa5aac0e70f71 0x14ec5aa4c298a5e 0x1a0c27684eb07ae)))) (q (q (q (w 0x2d4c4688c2909a2 0x234601984a5074a 0x213c4398081029d 0x22546428d1b038e) (w 0x164c13c827f0322 0x2424108899f0ad2 0x106c20f844b09d6 0xee428a86ab0992)) (q (w 0x23444a388bd1826 0x53e01984a512ee 0x34606881a901ad 0x21cc186805d1211) (w 0x53e0a7851f098a 0x1ee4586810b01d9 0xcc25284ed07be 0x25da076c14f098e))) (q (q (w 0xa0c0a78a1f0a32 0x6464ac899d07ea 0x28b40d4c37702a9 0x233408587b9009a) (w 0xcc0c8830d10e6 0xfd4141814f098e 0x16f2019c959133a 0x30f459a85a915e2)) (q (w 0x7ac01980ed131a 0xa0c1c889830d2a 0xce4ac899d07ea 0x3b645e8be51669) (w 0x33620a7c54d02a1 0x251c5c48185180e 0x32142c985150a5e 0x25dc0a781bb03aa))))))))) (q (q (q (q (q (q (q (q (w 0x32e44cf8a9b112a 0x2d3c3b689090ad2 0x1c520c8c4a50a3e 0x21cc18689090d56) (w 0xa0c01980ed0322 0xce4ce895907ea 0xbfc51382250f71 0x3b616c86ab079e)) (q (w 0x3b20c8cbad1189 0x24240fb81fd0b66 0x3b6187830d11de 0x5d2141c5b3000d) (w 0x3b44ac43f58a6a 0xa0414140ed933a 0x8143d742838326 0x2d0a262c8e3119e))) (q (q (w 0x28ea263c6930aaa 0x73c36d44c98502 0x6ec04080d68a9b 0x31642d0847b109e) (w 0x1afc40687c90b3a 0x84445e82790502 0x1ef44014279928e 0x263467682130d7e)) (q (w 0x7ec2d987af060a 0x15d427f86b304f2 0x2bfc4274279928e 0x31642d08bf308f6) (w 0x1afc40687c90b3a 0x940158201117a 0x13fc34986b304f2 0x292a015c9470aea)))) (q (q (q (w 0xa0c13cc99506e2 0x155444a811703b6 0xde4291802b0a82 0x1f32015c977133e) (w 0x168407486731902 0xcfc2aa864b15fa 0x2a6c0a788950376 0x15d427f899f0d26)) (q (w 0x24244bb81eb0056 0xbc66c402b86f2 0x754182823d029a 0xac45a835d145e) (w 0xcc4b4899d12b2 0x642015c0ed10e6 0x9d419a85550382 0x24243558a39098a))) (q (q (w 0x25a427f899f111e 0x26744ac802b116a 0x72426340338066 0x223c5ca8908829f) (w 0x26744bb802b0066 0x26741858a1e8067 0xcc01588ef01da 0xce165824a8057)) (q (w 0x353a076c50b1339 0xb843dc8191875a 0x301c35e8b23087a 0x29446734275894a) (w 0x301c13a808714e2 0x21cc4a38969094a 0x267428c851509fe 0x3b607684f312b2))))) (q (q (q (q (w 0x9d601780e30715 0x1d02141c9af0415 0x1c43e9443d9846 0x131e2b98c1c898b) (w 0x3a2c9c50d1761 0x852325ca0307a2 0x19ce29784690886 0x226a36dc2a90171)) (q (w 0xb2454e47158af6 0x1a7427a843e8e83 0x1264622443f8ae6 0x1672462c54f0d3a) (w 0x1a742a788cd9522 0x270c3388c4491a3 0x155442c82d70a1a 0x23a2286c69d10f6))) (q (q (w 0x15a42bd889b06ce 0x26be19a84c691d3 0x1b3a501c643189d 0xcbe197868f0a7a) (w 0x167229ec515029d 0x1fa439d8c2308fe 0x1a3a367c6390fca 0x1f9607184eb0a72)) (q (w 0x1f942688aaf09a5 0x134e2d686a7094a 0x1f965de863d12f9 0x1f4c2698625042a) (w 0x16b446a8c531766 0x17d447a8cf10c12 0x19cc2054a3b8d4e 0x13ba548cbc707aa)))) (q (q (q (w 0x94254ec40b0ce6 0x10a4100871b0cb2 0x123c2028215186e 0xe1c54e83d71016) (w 0x30dc3e946598756 0xf5c32c841500fe 0x19661d58387153a 0x1b4411e82750605)) (q (w 0x14bc3398215082a 0x235454e83d70cb2 0x2a4447f85ff1016 0x28ec1d5827b070e) (w 0x27e459b427b8bea 0x9ee252827b1232 0x2ecc3e982171abd 0x235435385f518a6))) (q (q (w 0x33c42d688f50c12 0x85e13d851d1232 0x135213dc00d09a5 0x2a7c1058541005e) (w 0x173448386310c7e 0x182c2d686a712fa 0x82e4118906805f 0x1b6a1c3c53d106d)) (q (w 0x1a9c1dc44d388ee 0x13bc2028d448cb3 0x1016008800d121e 0x6c40b681610ac9) (w 0x1d4065806b0fa6 0x32622186730192 0x158c2b081691a4d 0x23e420281490a3e)))))) (q (q (q (q (q (w 0x14543498609028e 0x23543e9889b120a 0x20403a806b0192 0x110c339854108f6) (w 0x32648388fb11ea 0x32e252851f09d1 0x72c42c852109dd 0x5a629084ea828f)) (q (w 0x334c27884030a51 0x12e424c88f90807 0x158429886930ce6 0x169c3e189ed0886) (w 0x23dc285847b0a82 0x100a202c90711f6 0x110c2b085310ce6 0x1b6e2b989088807))) (q (q (w 0x4ec20188f909f6 0x169c3e089bb080a 0x23ec285854108f6 0x6d2201c85911ee) (w 0xb241b3837d1a96 0x70c44d81b59706 0x6ec42c81cb106e 0x110c2b085350806)) (q (w 0x1aec47d86730ac6 0x101635789088807 0x26b400f80451591 0x26ec25c84b509ba) (w 0x16743e187c113da 0x27da27dc4990ae6 0x76446a8c4b0e2e 0x125467883df0c12)))) (q (q (q (w 0x23e40b484f111ea 0x150423d890909f6 0x241c2fa86930ce6 0x4dc0bb88fb0a16) (w 0x14c42018443080a 0x110c2b08563084a 0x2f043e0440391ee 0x235448485730b3a)) (q (w 0x11ec47a8cf10c12 0x23ec27f85f50a82 0x13ee201821711f2 0x1f042fa8bc11211) (w 0x124c41b81c90b4e 0x15042ae887b09f6 0x23e447d84ff08f6 0x242235dc403042e))) (q (q (w 0x1aec49283ab005e 0x7242d387c3137a 0x150423d8493106e 0x85c47c88fb09fe) (w 0x157443d84a709f6 0x2c542e3402f8806 0x16cc4848a9f0c62 0x17fc46a82530bea)) (q (w 0x13fc2d387c3137a 0x23e447d86a70756 0x124c41b81c9042e 0x21ec01788ff166e) (w 0x241c2a0847b0aba 0x277427d840311f6 0x10a2017c44309f6 0x31c0c481070226))))) (q (q (q (q (w 0x226c27881b107be 0x20343e4859d0af6 0x1abc53686bf066a 0x14a40ec85350d26) (w 0xbc47d853109d6 0x11ec2a08673120e 0x110c2b08425092a 0x29d2201c9090ac6)) (q (w 0xf5441b8147080a 0x150423d84030926 0x23ec01786930ce6 0x354442c4147920e) (w 0x12942ae887b038e 0x20dc0e588588807 0x85423384790196 0x16742bd889b0806))) (q (q (w 0x1afc53a880d0f92 0x19cc2a0847b0d5e 0x23ec01786930886 0x51e4848147120e) (w 0x20343e486db0b39 0x51c47c86b30d7e 0xbc349854108f6 0x23da0a3c90711f6)) (q (w 0x142c47c88f5178e 0x23ec0a384ff0a2a 0x19cc3b641478ce6 0x142c42c88f911ee) (w 0x100e47d851909fe 0x19cc325853102d1 0x19cc29084ef0886 0x23ec0e58a74880b)))) (q (q (q (w 0x101442c8493106e 0x241c349854108f6 0x51c47f86b1005e 0x2bc0d844058806) (w 0x14d40da44fb9a8a 0x20dc44d848d042a 0x71c0e581c310f6 0x6ec2218673026e)) (q (w 0x51c47f86b114ea 0x11ec4838693005e 0x12da0dac4030a82 0x1cf4298c0e90726) (w 0x31c2bb89951a0a 0x28540d98909054a 0x23c444d81cd0e52 0x100c33985411202))) (q (q (w 0x32405d81bb11ea 0x14d4295840510b2 0x31e2ae88f702ee 0x31c064c57b1211) (w 0xb3c221848d042a 0x226c27d84ee818f 0x21ec2b181c10a3e 0x6ec20281470ce6)) (q (w 0x123410a8535018e 0x167440289ed0886 0x29d435f880d0f92 0xbc0a388ff0d62) (w 0x150423d89070d26 0x31e0da88590806 0x109423380cb0ac1 0x6d442c80c7092a))))))) (q (q (q (q (q (q (w 0x23ec20284430ce6 0x1f2469288fa818f 0x23e448486bf101a 0x23fc3588403018e) (w 0x241c349802f028e 0x25f2017c54108f6 0xbc48240c78c7e 0x32e45d8d46805f)) (q (w 0x2efc31d86491811 0x51e2dc85bd04e6 0x8520b2c16510f5 0x31a20dac58b0b1a) (w 0x73615c81d70166 0x9ce2bd81c30b49 0xa9643d82d715a9 0x32d215cc07d192d))) (q (q (w 0x18745c144038836 0x12563058624880b 0xfca130c2610dc5 0x15dc23e86df08be) (w 0x14cc3358c7a89f7 0x1f0c3e289ed14a6 0x158e28a86030b42 0x162e2bb847d0b39)) (q (w 0x135c369836b14dd 0x20144018319137a 0x1b0c35f8b3d14da 0xd54397436b8d5e) (w 0x135c53789ab0c86 0x2e922c6c6af0f82 0xadc08045b980ee 0x894037800b04ba)))) (q (q (q (w 0x26540ed80068c4b 0x93a003c87b0c4a 0x1bc00383750c32 0x283c0344007844a) (w 0xb2c12481eb0ede 0x16a435f8805136a 0x145400388fd122a 0x89403788f519e2)) (q (w 0x23fc48286b103b6 0x8940378a6b10f6 0x1e112806f04aa 0x23ea312c5f514d1) (w 0x1bc3124007800e 0x53c483463b844a 0x53e28a88f90d66 0xa04339c65b01ad))) (q (q (w 0x93c12486190422 0x2c0a788370592 0x18ec003822500de 0x275c0aa46bb920a) (w 0x1bc47c81290d76 0x147c093463b8c76 0x2c008814d02aa 0x1c6e53588f48d77)) (q (w 0x1bc35d863b11f5 0x1c6a31dc00702ee 0x1aee48284d9029e 0x2454648471b8c4a) (w 0x23d40fd851518b2 0xb2c53581010492 0x23e40a98127042e 0x2424357857b0e36))))) (q (q (q (q (w 0x1bc0058011120a 0x23ec0038177044a 0x75444d81df106e 0x1ac453a41018c76) (w 0x241412a88ff19e2 0x34342a888f5090a 0x23e428f852111ee 0x189427989050d76)) (q (w 0x23ec0ef88370202 0x894003863b0376 0xd5459e400780de 0x71c0b281b08203) (w 0x12442d28215036a 0x20dc0eb80d508f6 0x28bc44d416590ee 0x155448341b18af6))) (q (q (w 0x3540ee887b042b 0x70c2d085a508f6 0x21dc0b288371136 0xf7428c82cb0362) (w 0x4dc5c1804d00a2 0x15445ec88f682cb 0x7742d9887b1616 0x92406b81f917be)) (q (w 0x1f4c03b8b3b165e 0x241a0d8c54119fa 0x7744ca837d0202 0x6c410f821510f6) (w 0xb3c28c81371706 0x40c2de88fc8203 0x43c3ba801d0363 0x6402f87d30286)))) (q (q (q (w 0x89c47f812f0ed6 0x240409488f7044a 0x85647a854109be 0x43c082801f0361) (w 0x1cc0f587d30286 0x29ac12581a700aa 0x1e3430e8711042a 0x316422a854111ea)) (q (w 0x137c2d285a1164a 0x1c8c4da89bb0f92 0x23dc24b86750942 0x203c4028803101a) (w 0x23c435f812915a6 0x241435982cb1202 0x7e09688fb02ee 0x40c59b83771981))) (q (q (w 0x1f4c17084a9021e 0x31642a088f500e6 0x23ec0dd89050b42 0x69c12781d11136) (w 0xa3a081c5f50596 0x33f43e9410580fe 0x23da082c5f5020a 0x15ec2c68aeb0206)) (q (w 0x226c0dd8b371212 0x17d447d851903a2 0x40c27181048207 0x12643294103920e) (w 0xb840ce41058a9e 0x8040fd87d30253 0xb8464441b1844a 0x6c4128807f0fa6)))))) (q (q (q (q (q (w 0x8941138b370596 0x22a081c5f50206 0x89c16584091996 0x17d40818cf11232) (w 0x22e42c8b830176 0x241c3498acb003d 0x23e43598575025a 0x328c3c641b18a32)) (q (w 0x8562b986451346 0x95647a851d0371 0x34e2147c11b16f5 0x6d427543dd8236) (w 0x2e2a271c51f094a 0x344c073816b035a 0x1d462487d30216 0x14f441b81d500d6))) (q (q (w 0x106c2af844f10f6 0x85c25283e709c6 0x241c28f889b005e 0x1f4c1708b22805f) (w 0x954043807d0d7a 0x5ae28f84a511ea 0x1db458883db19c1 0xf9c0ca851f086e)) (q (w 0x316405641ad82d6 0x15a41fb87850f8e 0xe4427684eb077e 0x1f4c08581ad030a) (w 0x85c02a851f094a 0x2bda056c16b0a2a 0xfde28f81ad809a 0x13ac1df85691515)))) (q (q (q (w 0x20dc24281c509da 0x14541fb80ad00ea 0x15428f84a502d6 0x2fb2056c8fb042e) (w 0xe4427686bf077e 0x129426881850d22 0x1f4c02684ec87ef 0xbc1ee83f70216)) (q (w 0x1abc47d816b0a2a 0x129410b80ad1212 0xbe48280550a3e 0x2b60ef838711f5) (w 0x35a0b5c56f1441 0x9521c3c1df059e 0x46c507838b015a 0x12c4528815302aa))) (q (q (w 0x147c2768217005e 0x283c51b402f894a 0xbc48340ad90f6 0xbe48289090d5e) (w 0x285a227c1211671 0x157c348887b038e 0x138e28c8541197e 0x241a312c6190cb9)) (q (w 0x1f1452986bf0d26 0x226c0e185a10c77 0x129428c84e3036a 0x1abc10b802f10b2) (w 0x23ec2a08569120a 0x34416688d489c7 0x20dc1fb805500ce 0x112c1d288f510b6))))) (q (q (q (q (w 0x6141c884030882 0x146435f880d0f0e 0x1a44017885911f6 0x34610b84a509a2) (w 0x18d436a82710b7d 0x27145ee85451442 0x226c0e183570b42 0x313c14c80d1036a)) (q (w 0x26d44de84d70f92 0x2cf44028803101a 0x1b0c47d85190d7e 0x1a9c1c8890711fa) (w 0x138c26881850d22 0x129448088f10ad2 0x1abc10b802f10b2 0xdaa068c7a9120a))) (q (q (w 0x15ec6644271838e 0x1f2413885a0859b 0x146434986bf101a 0x25c41ad42718d5e) (w 0x1b0c3718c4f0532 0x9521fbc74b0ed2 0x155443d844f02ca 0x13ac276856904e2)) (q (w 0x1f2406884a51202 0x146434986bf101a 0x23ec357802f10b2 0x3464838905042e) (w 0x241c0b2c55504e1 0x241c080827084ab 0x40648080d5009a 0x4040ee825510f5)))) (q (q (q (w 0x406164890108f6 0x13cc080863b04e5 0x23ec2bd86af042e 0x216406889051706) (w 0xbc405c4101805e 0x13c4080805108e2 0x226c0178b83094a 0x12146188a8a8203)) (q (w 0x70c080883700c6 0x13cc252889b0af6 0x23ec10b851d11ea 0xbc42c80d1120a) (w 0x109423881728203 0x89c16f82e107c6 0x2dfc1b38a2f1726 0x2e0c08084f102e7))) (q (q (w 0x34428e802f094a 0x85c279863a8203 0x95606889050d5e 0x292c220c99506f9) (w 0x2cf443d835503ba 0x241c164890102ca 0x216443b88371706 0x4042b48255120a)) (q (w 0x23d447d8905042e 0xbc06884f30a3a 0x4063498d1e81a3 0x85e35383b517b1) (w 0x1f7212ac47d18b5 0x113e36185550d3e 0xeda271c1d503cd 0x217a016c02d0896)))))))) (q (q (q (q (q (q (w 0x112e47a8881022a 0x218222ac4551309 0x28d433e45118a22 0x18ee2e98c568b7f) (w 0xe6c24f8bd70429 0xe542de8a0709be 0x209c4da8a850fc2 0x1a6c2b986b5104a)) (q (w 0x17e44fd83c50b52 0x8541cd801a8ca7 0x137c1ca8043093e 0x17e45b58a070d82) (w 0x26d42b983c50ca6 0x1f843c18a85104a 0x249a00dc5a9104e 0x1adc2ee85d715c2))) (q (q (w 0x18aa10aca8514a6 0xbb400e80db0636 0xf2c25c867b0dae 0x177c24c89ad0a9e) (w 0x13cc361806d124e 0x26f44f686b70ae6 0x1f845428a53104a 0x275200ec827042a)) (q (w 0xe6e2fb85d915c2 0x36c18d82e70c55 0x12e433d86d7073e 0x26b42a783cb0b7a) (w 0x249c2ef801d0932 0x1b0c03682150736 0x1adc2b984f30d36 0x20944de89b513da)))) (q (q (q (w 0x209c3f08a8514a6 0x5ec374401d8b52 0x1b5c06d82e7073e 0xf2c25c867b096a) (w 0x126468e89ad0a9e 0x13cc34d89270bc6 0x294c41289bd13da 0x1f2441387e1150a)) (q (w 0x305a0bdc5a91052 0x17dc4ea84990a9e 0x1a6c361801d02f6 0x27b435b857309e6) (w 0x6a00ec825137a 0x1b42e9801d19ca 0x6e41387e109e6 0x86a00ec6030d7d))) (q (q (w 0x26ec26f84dd0cea 0xf643fd417b94ae 0x1aa42d680ce842b 0x16b41028ac10c1a) (w 0xc9417b421b8d52 0x1aa407289a705b2 0x1a3c19689a681cb 0x1aa416c85ad01ca)) (q (w 0x8b4067826881cb 0x2c0407286a90b5a 0x172414382fa81cb 0x2d7a173c6a9040a) (w 0x1aa410483af0802 0x1edc2d98c7e85f7 0xb6417d80e50436 0x8144c3421b8b5a))))) (q (q (q (q (w 0x1ec41188abf071a 0x1aa43958c010bde 0x16b416c82fb01ca 0x100410a838885f7) (w 0x81417385cd0062 0x39435482d90b5a 0x33e35480ce8063 0x129c5de8ab10025)) (q (w 0xf84183832d0d1e 0x9a435482d90bd2 0xbec2d68c01019e 0x2b8c1c442e78ca2) (w 0x195c2e3431b8b9a 0x8c418d8bdf064b 0x1aa42d682e70bde 0xc6a173c2fb01ca))) (q (q (w 0x17ac118838b0412 0x39435485ad0bda 0xeac192432d85f6 0x16b417d832d05ce) (w 0x195c2f542e78d52 0x8245ef838b0b8e 0x1aa42d680e50636 0xc6e1ef87fa85f7)) (q (w 0xe241d98651001d 0xc413486cd064a 0xb642f785eb045a 0xc6c17d80e50d52) (w 0x278a192c5ad05ce 0x17341d9800f0d9a 0xb64018838b0412 0xc6c17d80e50d52)))) (q (q (q (w 0xb9c19283db0b5a 0x146c49b40318c16 0x3965b8896518c2 0x1aa42d987b11589) (w 0xbee5de85c685cf 0x23dc482800111f1 0xbee35382fa864b 0xcb624d85490dd9)) (q (w 0xe6e085811b0845 0x322a1cfc11119ed 0x148c66e43af8d56 0x42c08d892a8767) (w 0x1a9c1d580c68797 0xb5618c82d4818f 0xf6620d841f0b1d 0x2a2214dc6b10535))) (q (q (w 0x2c942d085a50a8a 0x100601888aa87c3 0xc54f84330651 0x20343c38805137a) (w 0xe34986af0d7e 0xca655c8299189d 0x33fa20fc6970861 0x1aac513443198be)) (q (w 0x39609b80e48b1f 0x309a1cfc11d073d 0x1a9c1c245bd8696 0x175e0928b4c870b) (w 0xb9a2ecc69f1a59 0x1a7468a42e786ca 0x177e6668c748bbb 0x1dba2f4c60318f9)))))) (q (q (q (q (q (w 0x1a5450445ed8d42 0xb5631082d48c57 0x350a328c62317fd 0x1ae422a44498892) (w 0x194e27a88c488ab 0x212232bc3c11ab5 0xe0c41d467b872e 0xe0e1c18bd48cfb)) (q (w 0xdca35dc6a712f5 0x1a7c47343738a46 0x1b362b48d488d83 0x2922374c6b71639) (w 0x19c39947118d72 0x25e0df80968e37 0x284a0dfcbd107ed 0x17f44c543f7821e))) (q (q (w 0x17dc4544729928a 0x17dc4c0472f9156 0x7dc01947339316 0x1da61138b030b66) (w 0x17d43b482e71669 0x1dd61708cc08edf 0x7fc48981450065 0xeea019c5ad019e)) (q (w 0x2d2c62740cf85c2 0xeee2be8710828b 0x15f64c0860511d9 0x181644085fd1115) (w 0x2352388c03111e9 0x1e0e38886090062 0x250c49c89a11975 0xe342764785928e)))) (q (q (q (w 0x120469a47a98716 0xa6422c86508f8f 0x2cf4537859d163e 0x1fee08c82f28fbb) (w 0x29ba405c09f031d 0x29ba22ec45d08be 0x9a222bc45908ae 0x2c5452588238432)) (q (w 0x1a2c16f88229077 0x212618c86509047 0x2a8414c845f04ee 0x1adc53f89c3183e) (w 0x216e2a786c30ae6 0x28aa3b2c7650831 0x2a541fd48c5839e 0x27b44da8b1291cf))) (q (q (w 0x244c48d824a921f 0x1da4399491383fe 0x1fc38c49158bea 0x241c0d589148e33) (w 0x4187830d0162 0x15c48a49279336 0x247c0e08907188a 0x223c48340578aa2)) (q (w 0x17d4258821b12f7 0x15f447685ff1316 0x22ca10dc99b0002 0x107c27a849900ae) (w 0x266c4cf85730002 0x103a02bc21b12ea 0xe1c12889450992 0x3494040847b07de))))) (q (q (q (q (w 0x27b40e487c3109a 0x138c0748ad5188a 0x136457083bf00ae 0x107c27a84990962) (w 0x267c2b980010bea 0x21c410d82cb1336 0x25d44498551124e 0x2b5c07486c680af)) (q (w 0x26ec4f687c115aa 0x136444980570f56 0x267c2b984990962 0x21c410d89751336) (w 0x10ac10d4057924e 0x249c438805703b6 0x176c5b487b68857 0x17d42158113020e))) (q (q (w 0x86c165899b0002 0x15e02b892710e2 0x86e08c81090f6d 0x804128442b8e12) (w 0x138e3308aa08993 0x1f0c57083ef0b3d 0x13d43ce89ed1376 0x27cc57046c78ae6)) (q (w 0x1b1c25a83eb07e2 0xfae2b984f50932 0x1b1e2a881db1125 0xaaa384c04b0609) (w 0x182c11785f100a2 0x1d403587b6845f 0x9429080888557 0x123c368840f0816)))) (q (w 0xc44bd4089874e 0x23b42be85ff1316 0x123e67c840c874f 0x15f65fa852f0ed9) (w 0x1caa2f8c57316c9 0x1b4616c81190212 0x15c4b3842b14e1 0x493c3af12ae)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,314474553374930035568724746310),(2,70126220951341722898866310),(3,810740851927998516),(4,1769950938648330244),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(13,7768700182563646550120300613918744),(14,113643491687329514616717385),(15,134707429758226726988501067224235353188618326920863761),(21,11073994836),(22,116561655931021),(23,968391029953863732),(24,15504023733),(25,1044962122512375977),(27,68916889042083812607229976),(29,876630),(30,32038784983802034472189980),(31,446491011560228776893611102292954302693384),(35,59489565169092874325779411905010057288),(43,8322211925),(46,16376045716),(52,761196308224704647),(54,548888),(60,262470492295739760873408970758),(68,4706086069572507117210593181958278),(69,445707079199938640603626504209),(74,3166850113202627131669033295454382120826470417),(75,386578382959305066761281567924922548912145),(86,534844504499920678024336801820),(88,1376296),(94,815244451958202516),(96,88517128732696),(97,124523196739434889154707464),(99,1040457422299799725),(100,810701265616404511),(101,309521583664725558138837106708),(103,120407060545683),(104,968391029953650740),(110,1044937379474096264),(111,124824616366432827151122451),(112,837758051981418645),(114,117661166673945),(117,15235268774),(118,8456511577),(121,702645112807268373),(123,1482924),(128,14020097521899533074492),(129,33400504646297066942905117062522413073),(130,37783285731455555479003161),(148,1409171),(151,103366958029716727928135687),(156,60452526669359389095280712),(158,58492684702407144246499531251719020567),(162,520008283728189317666372485627078737846354),(163,266402428491628762521073868255235540654073544505311290),(167,4340881350169443610622839100776465),(178,21104030033899525819792412863057076249),(180,999917328870744217),(181,17614238573113873849913672600012554271),(183,12617996333166656643094),(185,999909081795076255),(189,68627358603005040672876071147077681192),(190,103915996913831),(194,990910679573102740),(200,73752444949314405024342149),(206,1458348),(211,1044931881915957381),(212,118760074846344),(213,15369412777),(214,972895731307323527),(216,2386424767630085800715061769514771379799662609),(218,8228216242956611608628),(220,972895731307847815),(223,519972560685220440430326427030716512968734),(230,62871669742819338093822097),(241,20771581045703950444950140085680128020),(242,972895727750684807),(243,7896161319588161855636),(244,815235655193903188),(250,3136185199805092503558),(261,467995741197774389682648055860),(266,1044962122311213191),(267,8449599695888791535749),(268,1099004218327802025),(269,815235655193903228),(270,99517480599700),(273,208914994782300),(279,71939609694261269792940167),(283,31133566511758590756855849),(288,126455716831369),(290,11544084639),(297,125907236135081),(298,106389051190797869844267039),(300,88520953937948),(301,1769972931565568044),(304,945896811412547767347213746254),(305,103915929854108),(306,14647097636781151133702),(307,67963718123630520544414784668303507460),(308,12483674284),(310,14020088509750529368109),(312,21104030033899525819792412865741619225),(313,106390158035979637335777305),(314,896314743211597958),(316,12684959901),(317,69823915677937673894011027),(318,1031423832416821401),(321,445709195115306919975552450692),(327,73752444949314401802985605),(328,14093884496544902029359),(330,108203214755541699262930991),(333,7424248318090267605799171332358214),(334,88521223381022),(335,8080619758073603588243),(338,6896464970809426001198861569900596),(341,689131017068421244),(342,107598678058758090038738980),(343,11745435807),(344,14610298719827592028177),(345,562209947727087625842204203496954823041094),(348,950370032562618505),(350,7674633752569565028492),(355,7416370328337436999816),(358,106390158035981836895903769),(362,4021673968383801278492),(363,810733705034899477),(371,15369494709),(373,881448370804924729788666912789),(376,1433769),(377,103366241058964),(381,71335183677961896652873934),(382,99517413433477),(388,10200981545),(397,1044962122311327879),(399,1031434827734524040),(401,124826092160020613624643610),(402,963886880570277940),(404,115457101809206639326847023),(406,15385147559110341468186),(407,1099002567986659483),(408,314474552673922235021151223861),(409,9039760383413524357277),(424,66497598579374392717058196),(430,12818825246),(431,21103847432788343848839105142306635796),(433,12819202207),(437,172884214037729674921246318026002264391708),(441,8449572673190710550681),(444,117110136447129),(445,711654512695975969),(447,80273342496835),(448,262473514794756239832910438404),(449,8052963399303364421297108674666500),(450,8449599694789079015577),(451,936832844864520328),(452,108311694327940),(453,109411205955716),(454,116008275722372),(455,124804368744580),(458,107599010100150317097787465),(461,959380530352267398),(462,725163654659670032),(463,959366236432547864),(464,963880279541031001),(465,7748727257969816292311925057536079),(467,92367299223657),(468,8560262140434175819909),(471,14295670937),(473,117111478493317),(475,954875284611965060),(476,1026932878649892996),(477,945889557857553510131424755799),(478,1026937276964839556),(483,88520954478620),(485,959350843269759096),(486,12027664488512367419398),(487,12685058217),(489,127008761307337),(492,14967029965),(494,8117540287059971874949),(496,3925101313739088712783034078501311690052042784),(497,1035941177416278150),(498,1035945575865442438),(501,2576153253490758199678393177940000),(502,127007083274372),(506,995397782834733202),(507,66498890031623881197068435),(511,968391031363379333),(512,1031423831074193438),(513,14966956190),(514,128106594992280),(516,127007955943593),(523,1031441426146336915),(524,15053020595190753755202),(526,112709740839044),(527,958549),(528,92915712581717),(529,113809252466820),(531,114852565098911131977089069),(532,120406322233476),(533,815244451555483772),(534,990910129817165977),(535,110512261349521),(536,13422501975),(539,8486470664937689784454),(541,8560329705972452130985),(542,2576128492272046993798201285656620),(543,314474552489432276285918461972),(544,855780697901891741),(548,8560325190828690899118),(549,7379368705414207340568),(551,314474552489441284032781615133),(554,886468435123296014099766976591),(555,14093884498194371059791),(558,14093884498194371043399),(560,127006210777233),(561,968384434159108228),(562,815243898041131048),(565,7637744768020833730696),(567,1076477972109123721),(572,1040449725315408017),(579,761192459464155256),(580,262472305868950137102397882384),(583,65894427067769522454855813),(586,127008962699471),(593,14757800630218742456338),(599,707149264137011296),(601,125906699329705),(603,12544200349672429617172),(607,2352999702199755993894608833871892),(610,60755163952632667999076404),(611,2576175539736011340464121482543136),(612,8560320671284265549957),(615,841837009925958029095454613524),(617,131402243891334),(619,3383679),(623,12617996333166656798742),(625,2576158208877692809053328533602336),(626,108313439240333),(637,520005957579189266423322271170029530193988),(642,12618036865012607426579),(646,29910794337430331660473976126420975648),(648,954846689859633225),(662,15495837029652341907482),(664,102764192211356995230998601),(665,102762421323925919114084425),(667,972895730838061214),(670,309521584181288440345229762577),(671,75566055071188231870718099),(673,855787295105851537),(678,8191345248066774179987),(685,110512261103751),(689,299612018463099035160114962464),(691,99517749076133),(700,106389051208817216626221087),(702,4949455178078299040048485089091732),(703,103367511418528140332621849),(708,2555846082063747991168796903096350),(709,106390158035981836896297033),(710,874055793956173062789131083870),(711,117110606307475),(712,14967029918),(713,106390084249001693230137369),(714,8412688192242479177875),(725,1040449724912705683),(727,15436906723),(729,1564844),(732,62870636635070971340005509),(734,1098977826827509929),(735,14362288247),(737,170160791926406762045179126039182974386198),(741,1062977070777794724),(744,1071984270166614182),(747,1044961021927006341),(748,1711436585125765173),(749,761192459464155260),(750,1711436585126027349),(751,8117526769665899298969),(754,118207768682603),(756,99136381775375726545518600),(758,107598235323386772274618404),(760,1022576859681883562968399667273),(761,959370086871089305),(770,8486403079601895841820),(776,32039670540121858879045636),(783,815247201072816281),(786,8781713154505847472297),(787,1103503968993730758),(788,15503630505),(789,13872496543862459400233),(790,2048763558749591434808852929445961),(791,1098977826559041684),(796,1639370194458083372),(797,59485508650031222213458178638443257922),(800,130307430383788),(805,981902929958609095),(806,1648378493358686254),(807,1648386740299874350),(808,4095636594410358423596),(809,37782510954693660795731988),(810,131407076245678),(811,29319698144468333557448726),(812,9039863975001919627396),(817,36573843412016810471006228),(819,2535595865248236584062326535585824),(822,1720444882952634419),(825,8596975459853730414728),(829,1032473428561973812063675949092),(830,8052963399303364421297108674592772),(835,1720513054888607838),(861,4706086071084070274140598082797721),(862,1040449725517078681),(864,309521885637935051961304064025),(867,5940540710653694550101),(870,968354193227153503),(871,32154452266980697172005022584618911483533176700945),(872,109413554921621),(876,1711436585126035516),(877,810701265616691252),(878,116554742833177),(882,1720444884026638398),(883,1589840494832894014),(884,1022608598670405184976264560727),(885,103365905481887),(886,126035128804232467466305562),(887,1787965337157812228),(888,309512818362206001125912772628),(889,8412706189046654935193),(890,1842008532686258180),(891,945855437886095507),(892,15384998937023700566036),(893,314471832406338143370275766292),(894,812119194395110487953636663321),(895,3547445),(896,124826092412252981700476978),(897,12986944727638752878617),(898,14315015698960621871108),(899,3219725),(900,12751806599),(901,3547409),(902,70126147101307335890870441),(903,972877036053012627),(904,1040457421426327604),(905,4361203391989789400602839052197981),(906,6641539505102061822004),(907,15503532179),(908,8560194570494967881861),(909,8376892688969767052955846304800777),(910,3350807),(913,3547417),(914,3547421),(915,3547423),(916,1035937873780482153),(917,109413353537668),(918,15503769769),(919,8486529181490973843486),(920,3252519),(921,1035953266943271017),(922,3350823),(924,3547433),(925,14352044320389790793794),(926,14499618272979467206722),(927,1783483730447679532),(928,1044928033289543813),(929,1842030525603495980),(930,14794766178158820032578),(932,314474553264204533479919493149),(933,14942340130748496445506),(934,124826092304153396034289690),(935,3416373),(936,8412616116498780954676),(937,106389051217826615441072201),(938,1026930671908069381),(941,3350841),(942,126035018123768025208995866),(943,96767761178685),(944,32947139744644019507281964),(945,2352999702804366491168061698736148),(946,11695713173775615361090),(948,127558852452521),(949,262474421489161483201370275844),(950,122060220833945),(951,7047471480606792032361),(952,127554691473543),(953,262474119257666047147497807878),(954,127006345076883),(955,3252551),(956,11879653542),(957,13208413748962578186278),(958,702630816807034901),(959,102762421323924269040902169),(961,69823915592342886385786932),(962,64080447700211963810873404),(963,3514697),(964,129661795582611912733114394),(965,13208413752811003355174),(966,14610298737421724516418),(967,15571148975),(968,126035018231867610875183154),(969,80273342496875),(970,8449266384980709154841),(971,129660873218382780596396061),(972,812120101421584147895967621137),(973,1026900988382969956),(975,977398225181523992),(976,3449173),(978,126035128930331057606770765),(980,972895726811005060),(982,113260906021007),(983,1892524),(984,12685058222),(985,900800198816596040),(986,954843394345042004),(987,80273342496892),(988,80273342496894),(989,1639370194458026028),(990,1022569908321500267456127115302),(991,963850593599782998),(995,106389051190801168647921696),(996,3514721),(997,1035908187637710950),(999,684627416702812184),(1000,80273342496864),(1001,810728206269186100),(1002,126035128849273411341033549),(1003,3449189),(1004,3481957),(1006,2341916595716227707821982196874970546871308372211944341548),(1008,3449191),(1009,8560194573243746951321),(1010,73752998423698609201070285),(1011,905307647540011128),(1015,3006791),(1016,657604719426961424),(1019,118757994471557),(1020,977365238222061640),(1021,846776246755074181),(1022,36574286151890077655572502),(1023,9002984003701568995476),(1024,1026930677478531177),(1027,37783396443447944108728380),(1028,8449581680390435315848),(1029,66497856833787026402918545),(1032,16443564201),(1033,119860593524856),(1035,126035128817741066922393660),(1036,1031423831812808851),(1040,3137889),(1041,1099004215173693609),(1049,14093884498193632993367),(1052,118211593625671),(1053,1099004215911989417),(1060,33551454981412405991817260),(1066,15385147562958430838861),(1069,172884213936282961861214553786247660437535),(1070,1026930674659663941),(1078,102763306808175503287689289),(1083,12986944728737324933137),(1087,1026913082138239072),(1095,11275280437),(1099,14020097521897922011165),(1103,711649014467035166),(1111,9003042556542897725604),(1115,37783433336941040001228877),(1116,114860497212358231730036813),(1117,103065538353158300222816316),(1118,1026930674659958889),(1119,314474553264218049226603929629),(1120,945889557857576023181557948438),(1121,314471832406347149468475039769),(1122,8191340761509711290521),(1123,448172077617814162800445661257),(1124,38388007003775089955758153),(1125,7416248718502241697832),(1126,2535603292888472296343975930495036),(1127,1026913082473914473),(1128,309521885637935051963451965500),(1129,1035937876733272169),(1131,19275915537287626663686616996913905672),(1132,8412616104406569263134),(1135,1026938374059794518),(1137,1035920281728655465),(1138,15200662117170553880664),(1139,54502972711784679621792043742261747720),(1140,65289927169859428966719540),(1145,8412670170691841892436),(1153,54708579373573173236449368),(1158,8412471985919958523928),(1159,1032473428561955796015093415956),(1160,15301812341),(1161,1044961019779424422),(1162,8412530542061164634217),(1164,8412616116501197168692),(1165,12483698857),(1166,1026930674525741161),(1167,240188780625134525140777033757),(1168,130857387237542),(1169,14093884494344268242975),(1170,8412526037911579992116),(1171,905323042246434940),(1173,80273342496888),(1175,34439353320007497334100019086650666873569285840966),(1177,102762421346446116274118676),(1184,8523301087845039808665),(1193,127007083274393),(1201,544992185599828041),(1208,14093884494344268259387),(1214,1099008066954502340),(1224,11946786982),(1226,12685000861),(1228,12483698833),(1232,954873080286290009),(1233,103366958043230825345597513),(1234,117661972242521),(1235,1556661),(1236,846776247090651269),(1237,14093884498194169839678),(1238,103367511432038939215175702),(1239,3833689889643356141197864492261408),(1240,1523889),(1241,1720444882952806462),(1242,3416421),(1243,12618009843414641926169),(1244,1098977826827378841),(1245,3383639),(1246,3416445),(1247,14056855885013754445856),(1248,2535603292888878138225496202870864),(1249,2535603292888878138225496202870816),(1250,309521885785522518650746675232),(1251,2576175541550174941234547688718396),(1252,2393564522011669845528404686012438),(1253,547207885371119329798789759007),(1254,7969952822025367494789),(1255,118757927362696),(1256,108203214782563847118823494),(1257,977365239832674376),(1258,977347095474798616),(1259,8006697660041149349940),(1260,14130750960895399886936),(1261,15436013655),(1263,113260906135695),(1264,88520954478622),(1266,14130642861308324216864),(1267,36573474423088291454156820),(1268,977365238222078024),(1269,122060220711091),(1270,3416405),(1271,1099008066954502308),(1272,73753182891143743537709225),(1274,2393564522011669832017055712854048),(1276,1040450275608510665),(1277,314474552969101674194794111049),(1278,15503556767),(1279,314474552895283167754157989920),(1280,999917878962102407),(1281,14094388902452416921694),(1282,1035953266741813344),(1283,103366958029716727928602697),(1285,7010478906672380321934),(1286,8458230324885248585012813404741700),(1287,689132662241525788),(1288,1004404982089474194),(1290,8191070527389791625358),(1291,2454463750953809599534918328320032),(1292,7379386762146062336052),(1293,689132664657707060),(1294,841837009926003066741935742996),(1295,671105619348324376),(1296,262470492037476332793191841836),(1297,11946762375),(1298,1098981675319402643),(1300,1458239),(1302,12752068743),(1303,11342700679),(1304,720662262310920328),(1305,1556627),(1306,974935),(1308,134153036538004),(1310,574473094970082794893887996036),(1311,720662262310903941),(1312,108203546823956623799140390),(1313,977365239832690760),(1314,3514709),(1315,972895731106168987),(1318,684600475916083224),(1319,127554691563656),(1320,968391028141875336),(1321,3449209),(1322,103367511432038939214684179),(1323,3383655),(1324,14093884494344469831742),(1325,1728678),(1326,131407076188334),(1327,1532070),(1328,1044934630963486856),(1329,972877035851686024),(1330,703187724824897537175839735820),(1331,103367622126017478889357334),(1332,127554691580040),(1333,110512261349512),(1334,38388007003775639376035900),(1335,14093884498194371297374),(1336,968384432145899668),(1337,972888031169290385),(1338,2454463750953809599533818548191264),(1339,103365838430368),(1340,118757524570133),(1341,7969898751339095335045),(1342,7896134309535269773454),(1343,2576175540340953888138649257287712),(1344,8560262144832491298952),(1345,274854729019115366590001463342),(1346,3449175),(1347,3137879),(1349,2109610787560398836092710112460808),(1350,14020088513049064284205),(1351,15385147574505182036028),(1353,2535603292888472287334577115463712),(1354,1026930674525446213),(1355,564567155771003225575670390932),(1356,103367843486943064869191750),(1357,118761551274137),(1359,14020097521899533074524),(1360,2576168112700238546999185020272672),(1361,14130642861308592717904),(1362,3514711),(1363,981897982155882520),(1364,102762273731957281459183645),(1365,14020097521899197399100),(1366,2535588435190149223542019976560672),(1369,954862087519248519),(1370,2535603292888472296343975930331168),(1371,12654903335411828588576),(1372,14093884498192559169598),(1373,810733700538114069),(1374,2535603290470768222057908778188873),(1375,134153036538020),(1377,846773498512924825),(1379,125906229428372),(1381,309520676712101926535528972310),(1382,1026918033095172228),(1383,1098981675319574661),(1384,14093884496543895789647),(1387,106389936675054051691593757),(1388,106390084249006641569308697),(1389,1482815),(1390,12987512183940916641824),(1391,314466089824209518745889587232),(1392,12618144956902162473030),(1394,66498779238544706425299091),(1395,62870636653085369849487502),(1396,240188780625143531241661005846),(1397,106390084249006641368006681),(1398,1126034062429560979),(1399,117108659953811),(1401,109957136179285),(1402,7379508363184359145493),(1403,118761685950662),(1404,56825417196149820615712908),(1405,118757793144980),(1408,1482918),(1409,127006345175209),(1410,761174314569097289),(1411,2150128559605231334346751075393563),(1412,1044962122512515238),(1413,16443228326),(1415,13171538285660035973180),(1416,118761685827731),(1418,1859774),(1419,8412471989218493407262),(1420,8486258962214796730392),(1421,1482927),(1423,314470321470415540720478142508),(1424,103366958029716727928528918),(1426,12986944728738331992096),(1427,113262449524879),(1428,520008285837809994842003416201910221987902),(1429,7969952817076222886035),(1430,127006345150639),(1432,59489605733910268203474826212166672452),(1433,995412629462950021),(1434,1035953267077488745),(1435,8486529193585601749044),(1438,38388007003775639510253630),(1439,103366240837765),(1440,66497856896837421320347796),(1442,314474553374930040517265162269),(1443,1035945576267300947),(1444,7969952822025031950489),(1447,968391031027835033),(1448,1067447680156934276),(1451,972875386315767943),(1452,15503605895),(1453,3910970979345934680080),(1454,114852565098911130903347229),(1456,108203214782563847118823462),(1457,8486529178192438960152),(1459,122057536045215),(1461,13208332683068834390054),(1462,2150170653798176453410861072367660),(1463,6494006103054195196039),(1465,102763306898245296610058260),(1466,8781668101464324505702),(1467,1035937873579024485),(1468,69521204589670402100551814),(1470,1035953272043544681),(1471,1360031),(1472,14093884498194169970750),(1473,12080971928),(1474,118761685925959),(1475,14093884498192089202719),(1478,64079746868077093224218708),(1479,968373436022988947),(1480,102266460635152),(1481,1458335),(1482,1482911),(1483,12147687454),(1484,102762974748767778006278212),(1485,106390158035981287140532256),(1486,2251609936497299083896645445173292),(1487,15503605929),(1488,66498779238544706290983045),(1489,1004420928095117432),(1491,62871559003799854209179781),(1492,53199119357155448965939336),(1493,8191286718314249969809),(1494,117658348167263),(1495,115758115495227372037423126),(1498,7859020122464376094840),(1499,448172077617814162800781205577),(1500,14020088509750529458235),(1501,14020088509750529450013),(1505,707149264137011320),(1506,262470492148165809933201719312),(1508,122060220833993),(1509,6442885145),(1510,103367843581520306378563606),(1511,103915996545052),(1513,815241702440665116),(1516,9003002018100078477460),(1517,8560194582591139094664),(1518,7748752016770491319457928652120096),(1520,130857454854310),(1521,1040449725718479049),(1522,127008023158985),(1523,262463237744553761983627837444),(1524,314474553374930040517265178655),(1525,7859128208856238309500),(1527,6235684119378567299088),(1528,959350843269759072),(1531,7637744768021773295756),(1532,11275534389),(1533,900799098633592913),(1534,269902968788186869195566759980),(1536,127558852821167),(1537,9002898420463094104198),(1538,7768455063181427584327969562476580),(1539,972895731106521223),(1541,812120101569158100485778120709),(1542,14295670941),(1543,8523368657784785150088),(1544,119860794826872),(1545,604183655912936430039030988932),(1546,71335183682455599869984942),(1548,62870636653085369849487496),(1549,86869740888159),(1551,2576175539736011340464119670374431),(1552,119860593524832),(1554,119688342092277903713206338),(1557,12544222866020157857817),(1558,900799098364567561),(1559,7822068058931142991945),(1561,1040450275608510599),(1562,125731864331660682236395552),(1563,122060287959187),(1564,959366236432547868),(1566,15436030071),(1567,66195625320336024197562508),(1568,7969961829225025052831),(1569,954848886466486293),(1570,2352999702804366491168061698342932),(1571,15237582629114894729278),(1574,2576168112700718175857000131002400),(1575,14093884498194169970782),(1576,109957673066521),(1578,108203214755541699263078479),(1580,106389051217824415410806801),(1582,11946811561),(1583,109959283679319),(1585,16846110911),(1586,8117540287063193264261),(1587,954846692007116853),(1589,67102983767833649421090950),(1590,5829873742162616893465),(1591,7969898762884168753285),(1592,118760477499525),(1593,113643491687329514750935113),(1595,2393564522011669832017055712542742),(1596,972877036053045401),(1597,13872496543862660702281),(1601,8449568167941815607444),(1603,1728702),(1604,1458337),(1606,38388006895680449608409117),(1607,990909029500002437),(1609,972888031169290375),(1610,118761685328007),(1612,69823399128548118870745222),(1613,720660062952104071),(1614,69521425950599287018160262),(1615,8486475169637500256390),(1616,20106967047813608239390048746373120029),(1618,73752887527039391577047172),(1619,1031423831812767891),(1620,8486484173537817460935),(1621,118757927362708),(1622,69275742871637),(1623,7896161314639889727633),(1624,12027736547755672788998),(1625,210014640627806),(1627,62871559003799853940744334),(1628,118761685926095),(1630,60452526669360484243980304),(1632,127006345150633),(1633,1022576859644949537476464681022),(1634,8560081976655523029127),(1635,14093884489946221633567),(1638,8449599694788474871961),(1639,118758397124744),(1640,115457101795695840645857311),(1641,122060489294039),(1642,106390158035981836895911967),(1643,314470019017617729175188652064),(1645,7563957791726800871560),(1647,534855084371945943980223701127),(1648,122610379243678),(1649,1040453574143393927),(1652,120411020517535),(1653,115457101795695841048772687),(1654,1035937873914699881),(1655,4259615217133407037068699517697311712884391967),(1656,8486403092796035375156),(1657,8486403077402872586264),(1658,972894628239057043),(1661,761192459464155232),(1662,1360019),(1664,65287897906419077906595868),(1665,720662262310830213),(1667,1035941177416278206),(1668,7859209275848755560580),(1669,118211795460249),(1670,116560313131125),(1671,4381525423837087609684344062410884),(1672,6641516992599805034512),(1675,972895731106242695),(1676,1035941177416278183),(1678,106390084249006641502658592),(1680,21104030009139818081447655068085469228),(1681,1010196854899879905402200621122),(1682,106390158035981836896362576),(1683,118207835963539),(1684,102766479715710725496938516),(1685,1035941177416278159),(1687,15503704233),(1688,8191327264453851922564),(1689,495226796502223160088556781700),(1691,1466545),(1693,2109610787560398804565860903165960),(1694,954875284611965065),(1695,6494033129601170997381),(1696,103367843513966311968006217),(1702,527425932573040667241065750621),(1705,448172077617814162799975800861),(1706,7895967656007152246870),(1707,106390084249003342296588320),(1708,7637744766371566289032),(1710,1425580),(1715,7969961830874493427847)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755307 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17d448e80330e51 0x25ee0e98c9a923b 0x31ea4c2c53b02e1 0x206447349878d5e) (w 0x15404085db17f6 0x249c4a2850f123a 0x1e1c0a683af12ae 0x255c4cf8987101a)) (q (w 0x249c48e8945075e 0x75460d8ad68bb7 0x6ec1d78957179e 0x267a2edc2f30bb6) (w 0x1f1452988e7930e 0x251448e89750bb6 0x27761d78957124e 0x7f43db82dd0acd))) (q (q (w 0x1b1c33d456793ba 0x176c0f581ff1302 0x2474402880d0f92 0x53449389450a1e) (w 0x255c2b3806f12ea 0x251448e88e7075e 0x266c1d78957124e 0x127403c442b8856)) (q (w 0x1e625b84b90936 0x6dc179820506c5 0x7242b48c1b179e 0x1e6453a859d152a) (w 0xaac024884d17f6 0x162c03c80e9029a 0x20344f687870f92 0x23b44c98987100a)))) (q (q (q (w 0x1abc21583a70d2e 0x143c01a8011133e 0x25d41d78957128a 0xaae2908c928093) (w 0x454449855112e9 0x159e1d78957029a 0x1242b3804b1601 0x255c02b89670556)) (q (w 0x1b2c0a34049875e 0x15a437186e50cde 0xfec1df848109e2 0x135c3c38b990bd2) (w 0x200c40689ed136a 0x260454a8987100a 0x1a043548975128a 0xd54279852100aa))) (q (q (w 0x269c0a8814d00ba 0x267c35780490436 0x15c4b3892d1326 0xe9c1d789570d2e) (w 0x285a024c99b0856 0x15444cf8c1b0d5e 0x76c4ba88930a16 0x266c34b83a703aa)) (q (w 0x255c21580490376 0x2eb42d04049875e 0x15242ab8488828f 0x10ae1138a688437) (w 0xd842d9891b1a7d 0x55e08b81568913 0x15262d081c106d5 0x1684536817906d5))))) (q (q (q (q (w 0x1f2452985450a5a 0x14b62b984ff101a 0x23e22abc5730651 0x13fc42c88f7005e) (w 0x24222b3c5190a16 0x14840aa40d181a2 0x70c42c85db9a22 0x23d2363c1bb11ea)) (q (w 0xc3c0bd45db8bb6 0x1154240878d0e62 0x268c533849f027a 0x295c3c387c90db6) (w 0x31cc401880d1376 0x17f435888f11202 0x1a4c1e288590a36 0x77c539413d920e))) (q (q (w 0xe8e35b83a28d97 0xf5c32583a90fa5 0x13bc66984ad0572 0x10942b043a989d6) (w 0x18e42ee45618836 0x9822eec7eb0832 0x18e62b986c30d5e 0x1a2c002807f0fa5)) (q (w 0x17d46608a2d0856 0x1a4c26c86bf1706 0x18e2002c905120e 0x1f245ee874b0fe6) (w 0x14401880d09ae 0x23c4480889b15de 0x241436186af0ba6 0x155443d85530a8a)))) (q (q (q (w 0x18e6483854f11ee 0x4dc1aa8d2f1705 0x1041f787728dcb 0x4b40d289b708b6) (w 0x226c1b386388083 0x2a143e485a50082 0x20ac41388290e4e 0x154c37286e3167a)) (q (w 0x141c35785d30a8a 0x4dc48385730d86 0x2e0a020c901120a 0x9c42d085f50b1a) (w 0x241c28389010082 0x1062b98905026e 0xd9c00287751705 0x2a7c16a86d6800b))) (q (q (w 0x27ba0d2c6c30d26 0x4fc26f458d8d4e 0x15142a98a8308ba 0x20cc2ab8ab9034a) (w 0x200c4de89bb09ae 0x70c44d8005100a 0x24042b98041038e 0x141c35785d311e2)) (q (w 0x24244828137120e 0xf7c396400591f6 0xb2c67e81a70fa6 0x208a020c613044e) (w 0x10447c413f8d06 0x1609b8b83000a 0x1fb4230871504c1 0x162c3cc873d106e)))))) (q (q (q (q (q (w 0x240447a875110da 0x215436185d311e2 0x200c26b880513da 0x18ac40687c90f0e) (w 0x29b419a86af11fa 0x23dc48385670a9e 0x2414492890911f6 0x7242d04041846a)) (q (w 0x1b2c474883706d6 0x153c3e480410a42 0x18ac1928907101a 0x1abc48088fd124a) (w 0x23ec2b38909046a 0x21644828d0d11ee 0x6d429b4041800a 0xf5436583a90112))) (q (q (w 0x1442c82350a42 0x16b41e9860d042a 0x216c56f40898082 0x69e24c854f038a) (w 0x226c0ea836714f9 0x242441b80b7034e 0x2de47c89050ace 0x2e44fe828508c1)) (q (w 0xb3c041838701aa 0x22405b849303be 0x23ec2e983d31802 0x21644828d0d11ee) (w 0x18342d68215000a 0x241a044c9070082 0x159c2ce80b78a9e 0xa1c2e441a7920a)))) (q (q (q (w 0x1b342f38461040e 0xb8427882311932 0x321c18281b70d06 0x226c0ea83671726) (w 0x16b448485690af6 0x1442c87af04ba 0x19745018906836b 0x11ec305863f058a)) (q (w 0x1f243d781b5034e 0xc94401880d09ae 0x22447a878318f6 0x8d435788f70082) (w 0x106484890511f6 0x1f4c1da8207115d 0xd5457683050462 0x15cc3578ab90d0e))) (q (q (w 0x241c48488fb11f2 0x24140028859005e 0x22602086a70b5a 0x31e48280c70f05) (w 0x1afc40184d70111 0x242411a86af018e 0x241c34988fb0ace 0x1942044c9050082)) (q (w 0x1abc2c58a6d12e2 0x2a0c1c884fa818f 0x31c2a0855309aa 0x1f4c1d9811b11ea) (w 0x1a0c34682e10462 0xc0418288330aae 0xd5426b87870f92 0x14b459e8803101a))))) (q (q (q (q (w 0x22447e89250c56 0x23c448087af04d6 0x159c11a86af0ba6 0x1a4c47d88f90ae6) (w 0x10401789070d86 0x1442c8909120a 0x1b843218920805f 0x200c26b830506aa)) (q (w 0x1abc34986c30d7e 0x242401788d5044e 0x23ec48389050ace 0x1e3c41189188083) (w 0x17d44a98811173e 0x216401788d50082 0x31ca002c905000a 0xbe34b86b10a1e))) (q (q (w 0x1892020c47d0b49 0x29ec26240898c7e 0x73c47b8523015a 0x23dc43d8aef10f6) (w 0x10c2508134815b 0x10643de89a30e3a 0x10e4dd84810b36 0x154c2ce84330da5)) (q (w 0x275c6888d00818f 0x21640dd81c50382 0x24142b387030b42 0x148c54d41358aea) (w 0x6d64648908834f 0x23dc43d81a711ea 0x1447f854f0aaa 0x23fa0d3c905120e)))) (q (q (q (w 0x24144838005036a 0x16e451887d2836b 0x17fc46a82cb000e 0x6d409a8d110002) (w 0x7140e0883710f6 0x16742d0847b0376 0x159c00288ff034e 0x2e2003c575120a)) (q (w 0x354112821f08a6 0x2ec042842f178a 0xd1c41d413588f6 0x94c2d9837d036b) (w 0x7c59b86a70756 0x24041658135106e 0x1ff447a819511e2 0x1447f8859025a))) (q (q (w 0x2e0c48289070d26 0x41447b8acb164a 0x159c0e185a50d62 0x15d400288ff025a) (w 0x2164381855510f6 0x7e4828907000e 0x77441b81030361 0x155447a887b003e)) (q (w 0x70c09687030ffa 0x23fc00388591706 0x241c3498575000a 0x782003c90509b2) (w 0x7e41b89050116 0x23dc24c81451211 0x241c2b386b106e6 0x17fc46a8b3709b2))))))) (q (q (q (q (q (q (w 0x22e482800511fe 0x26dc2ea88331211 0x1afc47a808b10b2 0x26ec26b8a5318e6) (w 0x1a4c00387c10f8a 0x23fc3588575120e 0x1e4828567000a 0x15ec60f875f1541)) (q (w 0xb2c2a789090d86 0x1ac42ff88d5120e 0x23dc2b3800511fe 0x1c47c80d11a1a) (w 0x3242d0408b920a 0x20343e489070a9e 0x71404586bf0207 0x159c00288ff0d62))) (q (q (w 0x23e40688d0d11ee 0x242209ac905000e 0x21642ed85fd0a92 0x23fc48085a10386) (w 0x24146868567000a 0x34447b854f026a 0x6c6064800711f2 0x31cc35f86c70115)) (q (w 0x159c00288ff0d62 0x1c47c80d11a1a 0x241a045c135120a 0x22c40687c90362) (w 0x114c10f8c148117 0x17d45fe8493085e 0x10e416788f51706 0x31cc35f82770b6a)))) (q (q (q (w 0x26f452986d71856 0x19c424d863113da 0x311428687c30f8a 0x1ac447889010b42) (w 0x34342b3800511fe 0x216455d81bb120a 0x21ec2a8890703be 0x34447b808b03ba)) (q (w 0x20dc064800711f2 0x4fc0fd819c8193 0x21c16582f104a2 0x17fc59b801f11aa) (w 0x31cc35f88f50bea 0x159c00288ff0d62 0x23e40688d0d032a 0x2ec0458905000e))) (q (q (w 0x22c0dd81030192 0x1c47c80d111ee 0x3052003c9050ace 0xabc165863107a2) (w 0x125c5c186d309e2 0x34447b82a50ce2 0x20144de89ed000a 0x169c23d85690d26)) (q (w 0x15540dd85670b42 0x7540e8887b120e 0x20343e480071136 0x1b6c47c401f920a) (w 0x159c0dd85a1003e 0x74443d89070aaa 0x20343e480071136 0x226c0ea8405120a))))) (q (q (q (q (w 0x154447b401f800e 0x12140a785a701a2 0x21ec00f88f519e2 0x6ec0eb81d1106e) (w 0x226c4828567000a 0x7e40687c9000e 0x22e06880b711ed 0x2de47c81a70279)) (q (w 0x22c482800511fe 0xf8c64384f08193 0x23e40db80b5015e 0x15a424288370db6) (w 0x1406485a10b4e 0x226c1b389050ace 0x7c40687c9000e 0x5cc11940c987ce))) (q (q (w 0xc145b384f1009e 0x141b381b7190e 0xb3c105837c8207 0x16744848485106e) (w 0xd9c2b381030ad2 0x20343e480071136 0x24142fe83e7003e 0x4f2081c00511fe)) (q (w 0x115424f8043026e 0x24042ce8a070ffa 0x26ec003856711e2 0x20343e4880314ae) (w 0x32400288ff0bfa 0x40c483869311f2 0x40c47c86db120a 0x10c04580b68087)))) (q (q (q (w 0x10e00288ff120a 0x643e98a2f1705 0x2b447b887b15de 0x23d448385550a9e) (w 0x19c456889088117 0x1bd43b5841909ba 0x24040978a550116 0x1447f86b111e2)) (q (w 0x135c4dd89050ace 0x21642a285531006 0x1c44d854f015a 0x10c47a89070aaa) (w 0xeec296408b8db6 0x1b0c06386d7037e 0x1ac4478890108ae 0x26f4003800511fe))) (q (q (w 0x200c26b89bb100a 0x1f242ce89070d26 0x24244828567101a 0x1bb2045c08b0db6) (w 0x6fc16a81790936 0x26ac54f86d70c8e 0x242422b86c314de 0x23c42d0859d1172)) (q (w 0x159c00288ff0d62 0x20144de89ed000e 0x20343e4880309ae 0x23dc2a789050d26) (w 0x241c04588f901a2 0x2de6438168815b 0x124c0578ba70fa5 0x21ec41b8161059e)))))) (q (q (q (q (q (w 0xdf2057c1c70396 0x11c58f83171362 0x1b3c3bb85f70b52 0xcd413b8bc5184a) (w 0x15dc3618a9f0dae 0x153c34986b10ada 0x26f44f685931172 0x2dc42c80af1212)) (q (w 0x2b42b481b3036e 0x22c47c80d111ee 0x1447f88f11202 0x226c1b389050ace) (w 0x200c52b8805000e 0x241c00f880d0f92 0xc0200fc04311ea 0x1322021c2f1027e))) (q (q (w 0x28cc3e9404780fe 0x23d41b382cb008e 0x28bc59b85f518e6 0x1a4c35f85ff11aa) (w 0x7c3588567120e 0x226c482800511fe 0x16cc0214005800e 0x7e3a185dc800f)) (q (w 0x137a002c00511f5 0xdc41454043825a 0x18fc0fd8253005a 0xa245a840478596) (w 0x2b62388d2a8117 0x29b44a085f712bd 0xc42057c335068a 0xcec14c825b0eae)))) (q (q (q (w 0x29fc55a8aa104ee 0x16fc4b081c113fe 0x153c4b486c30d26 0x79a064cbad114a) (w 0x324442811503b6 0x187453080af1586 0xb8c5db8937010e 0x26941658235026e)) (q (w 0x153c4b285bf12d2 0x256c02483791292 0x18646aa8250815f 0x2bc4ae881903fe) (w 0x1ec400240af8596 0x18bc2c78bea8193 0x2642068c6ab0f62 0x40e35582d90b7a))) (q (q (w 0x40c10f822501a1 0x23b4187899a8207 0xbca097c04910e2 0xda41b187b1040a) (w 0x4f62a88956826b 0x1afa09fc3691329 0x2a4a0a7c6b30a06 0x1a7419f8aa90ce2)) (q (w 0x153c2d387c313da 0x5e627a8c8c82e7 0x259c0d3c05712ad 0x72e2a784b88363) (w 0xd7a103c6c3138d 0x15cc329420b8af6 0xa640228be6842b 0x3fc550833d0672))))) (q (q (q (q (w 0x131c53f8c7701de 0x85435b8adf0d86 0x153c24c86a50ae6 0x1aac60187fe81df) (w 0xa960848a7081ff 0xc7a157c50b1941 0x5f44894311810e 0x6cc23a81ae82fb)) (q (w 0x14c025840c8367 0xc962268640862f 0xd1e35986b112bd 0xda616c86ab1949) (w 0x1e0a1b8c30d10bd 0x22821c8c801111e 0x2e54400835517d2 0x223c0028711134e))) (q (q (w 0x1ec1c543a98a16 0x184c215872d0ee2 0x25144a383a90e2e 0x22845be8be88753) (w 0x2e4c1aa8047808e 0x357428584b10602 0xcfc06543bb85e2 0x1457a8b7d080b)) (q (w 0x220434182d91046 0x154428582f10776 0x26aa1ddc3a91102 0x135c1aa88a10af6) (w 0x1440189a7172a 0xeec469888f0d7e 0x24f4358850b0d2e 0xea64a289470752)))) (q (q (q (w 0xdf41aa8367008d 0xb2c17889951aba 0x11e0ed8947128a 0x31c3ee81970659) (w 0x15ec59e89710b42 0x1f2440184d70d86 0x26f454f8277101a 0x1abc34b86bf100a)) (q (w 0xdf20cbc54f0a16 0x22841b38b931a6e 0x234c3c28335032e 0x142c258890b008e) (w 0xea40ed8947128a 0xb141be40479272 0x22841ddc7af06ce 0x242c3c28335032e))) (q (q (w 0x76c4a389450962 0xea602389390752 0xe461d48391008d 0x1dc438b81390855) (w 0x11c1d485f50722 0x10ac3b88138808f 0x4e644787170c26 0x121c8c4f302a1)) (q (w 0x11c49a8139075e 0x31c434187fe8273 0x13cc1d083550602 0x46c4a28c8d117e) (w 0x25121d4c57b0d5e 0xd544a3857b117e 0x22040ea88a11272 0x28b4447440d83b6)))))))) (q (q (q (q (q (q (q (w 0xea418082e10f66 0x76c44081d51142 0x1ac449c840d128e 0xdbc4d343a9927a) (w 0xea400282d90be6 0xcd45a243a9926a 0xe4446989471102 0xb641bc8c0d0be6)) (q (w 0x24d449c80051432 0xea4447840d928a 0x2202217c0470272 0x251c536855504f2) (w 0x6d44404279866a 0x29a0dac6a70aaa 0x32f404083870236 0x6cc0d781c9164e))) (q (q (w 0x22844ca83271102 0x66431e82f11076 0x11ec533865d0112 0x2ae469286430baa) (w 0x26ec26b87c91066 0x1b5c2638815103a 0x17d45be86a7036a 0x24dc1d0857304f2)) (q (w 0xdf45168335086e 0x1b0c1658693127a 0x2882044c945128e 0x2a60548bfd0bb2) (w 0x16840d184530a8a 0x130c0e281590a7e 0x1ecc54d883d01ce 0x9440138449013e)))) (q (q (q (w 0x18fc34286890516 0x208c10c81fb04a6 0x2df45bb85910d4e 0x31c35f84370bea) (w 0x294c3e480690722 0x45c1a78727137a 0x20ac41288271052 0x15ec45f86e31102)) (q (w 0xd9c1b2826b1142 0x1b0c04483550b66 0x103421782cb128e 0x1ac41d489450d26) (w 0x11c49a8139127a 0x11e49c893f1216 0xc34044cc0d0009 0x153c2aa89351102))) (q (q (w 0xd5428c86c31542 0xd9c450857b0386 0x4e64a289470d5e 0x2f620d7cd2909d5) (w 0xb8414f41b58d4e 0x26c44ca8b4084f3 0xdc214fc1d10576 0x65c4504371808e)) (q (w 0x2df40e88785128e 0xb2c58184b306fa 0x24d41a689391216 0xc3c46d4391981a) (w 0xe4649c81390722 0x22845be857b02c9 0x236c5818b950356 0xe444408947061e))))) (q (q (q (q (w 0x4e44a28371000a 0x24fc49c804710be 0x197424981e0808f 0x2c40ca82cb06fa) (w 0x17d43b3830f06b6 0xd5414c827104b6 0xcd41a0833b0c62 0x270c55086430c46)) (q (w 0x4dc3578c4d156a 0x5dc36186930a32 0x5f42594139838e 0xd5458f8c4682cb) (w 0x22dc1a0833b1006 0x29b435f85a9134e 0x227445588a914ea 0x1da40b28b950e5e))) (q (q (w 0x1a4c28c86af0c3a 0x15b42bd81c70d86 0x6ae187846482fb 0x14023813902fa) (w 0x5f620384f08273 0x16cc61b84ad14c2 0xd344d489a7113e 0xb645d688751446)) (q (w 0x6ac30e8b950ad2 0x1baa0d5c0470af6 0x9c20f0c34d03a2 0x222c44688890bee) (w 0x2a8414c82d486e3 0x70c60f8c4d1386 0x22b41b543918d86 0x5941b881e10e5e)))) (q (q (q (w 0x14165861d0ed2 0x1abc28c86930722 0x2c5c2ff840083c3 0x1444c88ad04e2) (w 0xea65ca800486e3 0x1abc349839106e2 0x4e40d581e10a32 0x237209cc005008e)) (q (w 0x28820d5c4b3061e 0x17dc48141e186b2 0x237430e8769129e 0x303428c830f129a) (w 0xd34451857b0356 0x1aac02e41ab981a 0x156a1b8c5551872 0xdc4187887900e6))) (q (q (w 0x15541d481ab1106 0x1402381390a9e 0x6c4081812e8273 0xe9c0b289148207) (w 0xabc4ab41ab8bea 0x288c62e891101a2 0x6ac16c861d02ca 0x2f4a068c1c7025e)) (q (w 0x1edc0868d5d03ee 0x23b45118c5d1352 0x3444498bcf061e 0x11c09c8b951836) (w 0x346357800505b2 0x2d8a097c04910e1 0x4e62fa890d0ed2 0x6ae2bd8b9510a5)))))) (q (q (q (q (q (w 0x142c435869306d6 0x214460688610a9e 0x12cc58c436b800a 0xd341b581390062) (w 0x1f721b5c00510a2 0x26f426b87c9018e 0x2014401880d0a5a 0x29b435f83410676)) (q (w 0x1b0c34986af09fe 0xb9c4d343718aaa 0x1721d3c0050723 0x129428e8c07073e) (w 0x70415788610d56 0xdc44318b9510a6 0xdac0d583a70272 0x1b4357800510d6))) (q (q (w 0x16ac11941398d26 0x7a43d48a710357 0x100c1de42af8a42 0x14841578a01062e) (w 0xdae16c83031636 0x14da101c2030ff5 0xabc1b583d70916 0xb641818b1b0a42)) (q (w 0x6ec63c837a855f 0x30dc5008d3086d7 0x153c1b58aa10ad2 0x17cc10182af0a16) (w 0x35743d8835505ce 0x2e543658b1b134e 0x1b0c35782d90a42 0x1456d8aa0873f)))) (q (q (q (w 0x2692200c6c30d5e 0x4e41cf8401075e 0x177c44143af800a 0x54c0a8808703b6) (w 0x15042a78555141e 0x2eb4365836b075e 0xebe0028139073e 0x9f41a681e7152d)) (q (w 0x1554507888303b6 0x101e00285410a9e 0x714422862b1069 0x2cf44138b1714a6) (w 0x9f44d383550dc6 0xb640f38caf06f6 0x6ec5d686c30d5e 0x2cf43af8a6c83cf))) (q (q (w 0x11dc5ac8654881b 0x17d432e82a909a6 0xe1c06a808b081a 0x5241bd82cf0926) (w 0x6ec0f38119022a 0x13cc29184070802 0xe7c16c8bad075e 0x145ca80050272)) (q (w 0x1554441408b808e 0x22c09741398a9e 0xda2045c00501a2 0x44a5811d0766) (w 0x2068c39110fe 0x1da4188894b140a 0x346068861d06f2 0x1ea20f3c61d0fc5))))) (q (q (q (q (w 0xef418b41ab8356 0x280429b84030916 0x17cc0f381ab07ae 0x357417387b10406) (w 0x2e544d38b011636 0xb64068895b13d2 0xaa618788e081a3 0x17d443f87691409)) (q (w 0x1aa4355894b0002 0x15a40be84ea8623 0x252c4ad8513167a 0x281434086ab0622) (w 0x18743b485bd14c2 0xb9c1aa82d9033a 0x34443282a9134e 0x14023808b12ea))) (q (q (w 0x1cf431b825a8117 0x178c22f864f0fda 0x2eec33786c50bc2 0x26f452b86d90dae) (w 0x1afc2aa88051006 0x22544c68c3d0d26 0x24c4471899f01da 0xa34596821f132e)) (q (w 0xb6410987b10b66 0xd2c1a6833512ee 0x34616c834b1322 0x5f6173876f119d) (w 0x21cc10185210355 0x18a45ac88ef061e 0x16cc16c8c3d0b7e 0x2b7450042a986ca)))) (q (q (q (w 0x1b2c0d5854f06d6 0x21cc2f98521055e 0xd9c16c88ef061e 0x20343e482e706ca) (w 0x5f434982a90d7e 0x20e457542af81da 0x21cc3bd89590386 0x79c4c686810d56)) (q (w 0xb6430e87690b7a 0xc3c101887283cf 0x84c0f388ef055e 0xb9c4c1835d0b66) (w 0x20343e4880314ae 0x5f434982a90d7e 0x1aac55f40ed81da 0x238a0f3c9590056))) (q (q (w 0x5962fa8b3502ca 0x5945818031119d 0x3b44d3416582fa 0x79c0b2800112d2) (w 0x3444bb899f1602 0x11e002808b008e 0x22e28c850b10c1 0xd6a068c5531a41)) (q (w 0x2872076c25b0ece 0x5f6280869f01f2 0x4ba0f3cab709bd 0x18b2154c335183e) (w 0x72422742af8a12 0xc5e1fa81888623 0xaba1adca8f0f55 0x1942157c4990ae6))))))) (q (q (q (q (q (q (w 0x1a2c5ac43698532 0xca442486d686d7 0x135c40e8ab91066 0x14cc31a879d148a) (w 0xabc24c847d157a 0x1b0c34d85730d6e 0x12157c5090a9e 0x47c5c643918c52)) (q (w 0x1140fa439f9106 0x126427a81ca83eb 0x23321d7c0570d3a 0x121fac5450d8a) (w 0x19ec3c040ff81fe 0x3c1c644018f32 0x151c4e444078026 0x1b9c2d0442f8ad6))) (q (q (w 0x11360e88c3e8867 0x1ad44dd84d70289 0x13d42a784b4828b 0x133c02b44618932) (w 0xd361a6800488cb 0xfde2af851d07ed 0x12238cd4d0009 0x65c53644a1959e)) (q (w 0x28820cbc50b0a9e 0xf4466f432d865a 0x148c1d586ba8967 0x48e0918004896b) (w 0x1020aec15d0645 0x45400240418ae2 0xc8e4d38004822b 0x1f9216ec2dd0009)))) (q (q (q (w 0x183c38644c38d4e 0x252c3b68864898b 0x89c24444c992b6 0x7dc00244cf9606) (w 0x134e4dc800483ef 0x1217ac2f50009 0xbf400242f985f2 0xbde17b800485fb)) (q (w 0x121a2c3450009 0x474002434b8696 0xbce1798004823b 0x1226ec9a90009) (w 0xb8c093411f823e 0x4360868004824f 0x12084c1090009 0x46400241118222))) (q (q (w 0x49609280048233 0x1227dc2e30d59 0x1aa4002450d8d56 0x7f60fe80048a27) (w 0xd4a16cc2d90009 0xb6c002435385c6 0xd261a4800485b7 0x120ffc1ff0009)) (q (w 0x8240024205840a 0x83e171820e8413 0x12108c2e30421 0x2afc002452d94c6) (w 0x151e59f80048a7f 0x122a4cb490009 0x2c6c002455b969e 0x98e17182628acf))))) (q (q (q (q (w 0x122c8cb970009 0x329c0024593941a 0x16f651c80048b73 0x122cac5950009) (w 0x273400245bf9656 0x175661c80048b93 0x122edcc6f0009 0x300c00245dd999a)) (q (w 0x179e5c780048bbf 0x120f4c1e90009 0xffc002460d8dee 0x1896563800487ff) (w 0x12216c42d0009 0xde400246299032 0x18ae387800486f3 0x2aca316c8c70009))) (q (q (w 0x2edc002462f85c6 0x18e637980048c6f 0x12327cb010009 0xf3c002405d80ba) (w 0x9f613e8004879f 0xb5a18fc31f0009 0x87400242d785c6 0xd461a88004843b)) (q (w 0x1205ec0bd0009 0x2894002461f8c3e 0x19be38680048cab 0x122f9c5f30009) (w 0x1c4c00245d78bae 0x163e2c780048d0b 0x12141c2e30505 0xb9c00240318062)))) (q (q (q (w 0xce019800485cf 0x12024c0490009 0x354c00246878da2 0x4be09780048d53) (w 0x12057c0af0009 0x59400241038206 0x4d609a800482cb 0x12101c2030009)) (q (w 0x3dc002439f873e 0xa96152800481ef 0x12d2154c2a90009 0x131400242e385c6) (w 0x162678004896b 0x313a202c5590809 0x5c2262c6af13b2 0x73406441718a6a))) (q (q (w 0x7545fb8d32839b 0x9a405388130576 0x1834193816102da 0xec426080a79256) (w 0x16344be822f0412 0x1b7c31889890c86 0x26ec26b86d91346 0x34943e187c1137a)) (q (w 0x32415d899d0ae6 0x1a441bc81350696 0x25fc33286610cbe 0x27543cf84f30d36) (w 0x21bc291869f1436 0x155419a869d12aa 0x110c40941359122 0x225a117c52f02db)))))) (q (q (q (q (q (w 0x2ed215dc555137e 0x323c684432798ca 0x133e3618cee8983 0x7229ac1fd0e81) (w 0xcfc5ae401d8d2a 0xfbc4f3458d8d3a 0x13dc24c876307e2 0x183602b854f0002)) (q (w 0x1986302840910f1 0x247c0e083eb02c9 0x15d400084f70932 0x21a20b2c0570a9e) (w 0x198457d88570812 0x3a40b284d90a4a 0x15c08285750c1a 0xf9c25886b3083e))) (q (q (w 0x59600085fd0c12 0x594470840912d9 0x17f430484d907ce 0xfc42ce41658002) (w 0x26ec4f687c108c2 0x107c24c8a070f56 0x13dc21080570a9e 0x2f0c0a843eb960a)) (q (w 0x6ec4378b090462 0x3bc08283bf1122 0x28d44ce833102f2 0x263c02b860b0062) (w 0x26721f8c9891252 0xfc44bf8057055e 0x12c426c852509ee 0x144c2de42af87ce)))) (q (q (q (w 0x21bc079817d069a 0xaa21f8c0e900ae 0x16f44ce88910382 0x4dc16c851304fa) (w 0x3f457d88908813 0x287407483f10812 0x281c4bf87ab13da 0xfac47582af046e)) (q (w 0x12c42ba854f0a4a 0x15c24c84d907ce 0x224211bc41f09ee 0x15042ac82af8c72) (w 0x59411b897287d7 0x1dfc2ac899a82cb 0xfc62a78972846f 0x22441a685931336))) (q (q (w 0xe5c39089ed046e 0x189a11bc97f0c0e 0x1f0c37e83bf15ba 0xd342c985bd0f02) (w 0x70c0a180e901e6 0x12c41f889730a52 0x19c09b839707ce 0x266c11b897f0c0e)) (q (w 0x50c2c9872080cf 0x6f42ac85f9046f 0x1444880f31312 0x4dc1cb854709ba) (w 0x6f42ac8236800b 0xbcc074810d1122 0x35744c481f70bf2 0xe5c002892b0722))))) (q (q (q (q (w 0xf3c16c8c5d1446 0x16cc1be40059336 0x774204c1f7046f 0xb2407480f305e6) (w 0x16cc0fb82f2883f 0x774495837d021a 0xe52210c2c909ba 0x19dc1a080990bea)) (q (w 0x37c0c0817f0a6a 0x36424e815b1256 0x1f643ab87070012 0x1e743d183130e4a) (w 0x6f42ac84b70f4e 0x30b420f84211122 0x14030805b00c6 0x23ac51183cf1336))) (q (q (w 0x259449483e700ce 0x25fc1cb82d902ca 0x1d32002c137074e 0x1d2c583849b0b02) (w 0x2d8459883950c8e 0x1e043ef87d90eb2 0x164c3ce87a30626 0x1b0c1cb8559096e)) (q (w 0x2635a85a90bf2 0x224426e810d1255 0x262417980e90012 0x288c1c881f71336) (w 0x25fc494803b11d6 0x9ac3278213074e 0xb640b2819d0696 0xfc425b4009933a)))) (q (q (q (w 0xb3202dc7db148a 0x27b44b987c30a9e 0x16c2f686750976 0x18630383970d42) (w 0x266c17981eb0276 0x26741a5892b021a 0xbf41d3897f0012 0x18e16c8005033a)) (q (w 0xbd434085291a2d 0xf9c258806103d6 0x26740ce834b026e 0x4ec4cd82d90c9e) (w 0x141d3897f00c6 0x16004816512ca 0x1f0c4b9857b15d5 0x266c0de85590b26))) (q (q (w 0x2430380051122 0xb640ce834b133a 0x161d3897f072e 0x25cc2ac81c10415) (w 0xd544bf86a11336 0x3342004c99d0646 0x17b441289730cd2 0x7ac361859300b6)) (q (w 0x18e430f812f0a82 0x3241cb80091122 0x267419183550ace 0x25fc303823510de) (w 0x11ec05c8ae68013 0x12c04683fb0ac2 0x76c31c814d00aa 0x674327856707ce))))))))) (q (q (q (q (q (q (q (q (w 0x70466a405b85b2 0x16c448897300c3 0xfac2c987810f86 0x3a410e812f159a) (w 0x12c411a86070012 0xe9c4bf8397032a 0x159c064819d0406 0xb64002886f133a)) (q (w 0x24ac084821c8013 0x244758a2303ee 0x159c0ce80c90406 0x1616c800510de) (w 0x14004c50912e5 0x16e646899a800b 0x5445e180639122 0x2b9a033c99d12e6))) (q (q (w 0x26612e80b902da 0x13c4234847515cd 0x27c0c9809907b6 0x12b40a4808d04f2) (w 0x2f0c0a640999256 0x22441a780990173 0x6544b9899d00b6 0x97467e823300ce)) (q (w 0xb1449582e1033a 0xb841f3819d0012 0x26ac4cd40679256 0x212c62c87c109ae) (w 0x22445e1814d0102 0x2e7c4c4805b0d6a 0xc041aa800900ce 0xb844ce89730af6)))) (q (q (q (w 0x76c031405b9256 0x244ce897300b6 0xd5c19b815c80b7 0x2ac37780c50562) (w 0x19e4338849d0732 0x27b455484b700f2 0x1f343e187c10e16 0x1214352857b0b3e)) (q (w 0x2674032855101fa 0x2449488eb00c7 0x77c42581bb006a 0x19e4b981db1122) (w 0x19e03383771459 0x23ac03580631095 0x7040938069029a 0x4449484b102ee))) (q (q (w 0x181c33d4063806a 0x167c4bf87c303de 0xedc2a082890b9e 0x100c141818d0312) (w 0x13c424281c51422 0x524035804d1096 0x440ca83e70962 0x2664b9857b11d6)) (q (w 0xd7c062c54f1335 0x63a06fc57b038a 0x1442788a11045e 0x27c06680d71ab2) (w 0x3a406f884b1722 0x1a2c1a78099029a 0xc0c1aa85b30d06 0x1a9452f8a5b060a))))) (q (q (q (q (w 0x25cc00881950012 0x2ea204cc05b03ca 0x56e12f884b1722 0x27b41e180c500f1) (w 0x19462c8a8b0f86 0x3a40ad8485038a 0x26240a68d5d0c02 0x13c118804b0456)) (q (w 0xd4352857b0132 0x19c4b980631122 0x2674475800900b6 0xa04339884a80c7) (w 0x3a41aa824901be 0x35743bc80dd133a 0x121c0348a2d05be 0x18c51182f1044a))) (q (q (w 0x16c008806712e6 0x64a008c0090d4a 0x16e12f834f062e 0x266c2a78c1f1339) (w 0x35741828a77066a 0x840e2805b0b66 0x2f0c51f814d1096 0x86005800d032a)) (q (w 0x266c02dcc8d1339 0x25cc01080639122 0x4600880090d4a 0x444b981db00c5) (w 0x263c0b289650012 0x462a7895a8013 0x320a010c3550645 0x148c4044063822e)))) (q (q (q (w 0xb8a033c4170572 0x122c20340698c2e 0x129c03380998886 0x101a034c069082e) (w 0x27c4208844508ce 0x148c1d586a70c36 0x105c15c84a70d12 0x1772034c06900ce)) (q (w 0x129c03380690132 0x1c41c54067882e 0x24aa034c4150816 0x148c0338191082e) (w 0xaec4ce40998d4e 0x212c0e488b10aea 0x25944e7889112e6 0x1c420883d71336))) (q (q (w 0x11ec03185490132 0x64430b80690926 0x105c29186a700ce 0xf5c1b940998756) (w 0x148c03886170822 0x152404c888f0756 0x2661d5852300ce 0x110c04c84290ac9)) (q (w 0xe140c8861700d2 0x105c291806700c6 0x1a031c3ab0d4e 0x24aa003c3ab04a6) (w 0x129c2034067861a 0x1a4c36940698952 0x31608882f88133 0x2fe206ec3350b79)))))) (q (q (q (q (q (w 0x1e00383a700c6 0x135c4dd85731181 0x56e2b9837081bf 0x1e20aec57b1245) (w 0x12b42784165806a 0x1a94132807882db 0x250c590896482ff 0x6462878510831f)) (q (w 0x6f662182d710c1 0x2c42fa866f11e5 0xbca105c9350c12 0x77c65b422b83fa) (w 0x250c5218a00845f 0x160c159425389b2 0x135c4dd84570c8a 0x8e01187fe84cb))) (q (q (w 0x122213cc5030039 0xa0e67e87cf00fe 0x24345b1871907d9 0x1a6c27f86bf0bea) (w 0x21bc13c885f10e2 0x219443388730d6e 0x21cc5c3882714a6 0x2e142f1428990e2)) (q (w 0x223c3f082830426 0x15ec4d58047104e 0x217c28e8c0710ca 0x2d8c3578863094a) (w 0x16cc1ba828910de 0xd9c429887106aa 0x219c43485a910e6 0x15ec28a8b3c8507)))) (q (q (q (w 0xa0c159c8650563 0x21c41aa886f16c6 0xa0e439836710a6 0x21c443386030565) (w 0xacc5f1885e8567 0x218c252886f0506 0x16cc1aa83750512 0xa0e1b3885310e6)) (q (w 0x217c05886090561 0x16b435380070432 0x866432887310de 0x21bc42f85fd0561) (w 0x8644348865000e 0x21cc2d983550506 0x866438836710a6 0x2654145809f1059))) (q (q (w 0x2a8442881fb038a 0x1abc04588bf111e 0x1b0c4d8863f10de 0xd54430854f0af6) (w 0x214c2d9836106ca 0x21c410c887306ce 0x10aa141c86505ce 0x2d8c30181c517de)) (q (w 0x65c55085f5121a 0x153c43786af0116 0xa0c43388650af6 0x21c4361821910c2) (w 0x1b41b3887310a6 0x180c42f421986aa 0x9540b5428390ce 0x4f4449416b87c2))))) (q (q (q (q (w 0x724556413d8272 0x5ce0e4817284ab 0x73c0d987ad1415 0x161c05581a28367) (w 0xa265d786e28157 0x11a0e9c1d31755 0x237a159c9650a2a 0x11a057c3a7015e)) (q (w 0xe9c4ae89650c6e 0xacc06e8a6c85c7 0x252408e850d015e 0x25944b486af05c6) (w 0x155431c8884815f 0x25241bc83a70a82 0x25944b486af05c6 0x2be4ad8967015e))) (q (q (w 0x16fc2e481b90711 0x129428f855b06f2 0x159429784c881bb 0x4dc609828f0a5a) (w 0x147c08e850d0962 0x10b42ad8447094a 0x179a06ec0af01ba 0xe241a6834502e2)) (q (w 0x156c216850d0bbe 0x5c608e851f1956 0x147c08e81ad02a5 0x5c41da80dc835b) (w 0x376057855b035a 0x2c20dcc11902a5 0x1824536428f84a2 0x25dc4b982b38a1e)))) (q (q (q (w 0x24e402488870ab2 0x1f40588335069a 0x340dc8cfb0a8e 0x150401b400d9296) (w 0x8244b5862d0d52 0x46409b82f30456 0x1ec15b8250806f 0x25ac05885f50412)) (q (w 0x156435482b314da 0xcd41a680c9110e 0x25dc3578049006e 0x3427989e912e6) (w 0x1e6a006c0dd1296 0x180c3e580b10066 0xce2fa85fd0c12 0x25aa01bc55914d9))) (q (q (w 0x182430180b10b72 0x6e40108b3c8373 0x144c2d6832e8043 0x13c41df85e912d6) (w 0x221c19a80368413 0xde289827d05ee 0x7ac171c34d05e5 0xe5c35482ad110e)) (q (w 0x8244b6803712d6 0x201440689b50f0e 0x1240108c7b0ad2 0x1a5c2f384ad05ba) (w 0x53402a862b09e6 0x25dc35781090372 0x1f4431589e91296 0x8605780dd001a))))))) (q (q (q (q (q (q (w 0x291a01bc36f0645 0x12b435786a913d2 0xdc17b851312d6 0x252c01081d5078e) (w 0x42416e85e70092 0x2bc06e800d0fa2 0x25aa006c97312ee 0xf4c24a89390c5a)) (q (w 0x30cc1ef85370d12 0x1e9400f40218d5e 0xcec1a08299137a 0x29b42628b3d100a) (w 0x143c316802f0bfa 0x1b0c2ac86af0d2e 0x1c468784b2803f 0x114c234801f1272))) (q (q (w 0x1b42768537092e 0x25b44b7800b026e 0x15a44a585590042 0xef200fc4ef0806) (w 0x11a425984130b8a 0x8603884ef0016 0x25cc0ea801f078d 0x7c029864e803f)) (q (w 0xb6c4d8401f8092 0x3400f8976806f 0x25aa00fc0dd015e 0x180c4b680b1096a) (w 0x1aa2029c5fd0c12 0xb9c118896b187a 0x252c4b989750c9e 0x27a41e3800d01ba)))) (q (q (q (w 0x1a2c17b401f803e 0x7c19141b98cfe 0x124354896a803f 0xb2c05842098a26) (w 0xbc60ff80b0855b 0xba104c2090a7d 0x8240f5890f100a 0x5340748115110e)) (q (w 0x12c4b5896d187a 0x14c32782e70462 0x25cc15589390a1e 0x3400f83231296) (w 0x2c2029c0af01ba 0x29b415985f5198a 0x221c150855912ee 0xd34064836d0092))) (q (q (w 0x143c1918053066a 0x25cc00f82ab1272 0x3406e80af1296 0x213c29e8894801b) (w 0xa345ad401f928e 0xbdc44a80c91776 0x9b44c1851304fa 0x265c16e854f0c6e)) (q (w 0x1a4c3dc8959128e 0x37608a82e280a7 0x17b2104c609008d 0x8743d181eb0fb2) (w 0x25644c181090a66 0x19a433586af0f72 0x22a43198a8284db 0xac43708a9f0522))))) (q (q (q (q (w 0x1b0c206856d0aee 0x8740f5823900a6 0x203c39c813700da 0x200c26b8805137a) (w 0x8244d0826d0d7e 0x5243d440538d26 0xd4409e421d8212 0x11c10e80530a82)) (q (w 0x23405d81df0586 0xd2c2e985470be6 0x84c119835505ce 0x193c19185b306ca) (w 0x15405882d90752 0x14c025864e80a7 0xc8c1b281aa8097 0x1f429080710c9e))) (q (q (w 0x34057803b0096 0x14e1f380468097 0x253a0d5c34b0405 0x1afc33586b10396) (w 0x1f0c3e289ed14a6 0x11f403c42038d26 0x1f2c4a7893d006a 0x12dc49987ba843b)) (q (w 0x7040df894684db 0x9dc3f4826d0896 0x126c04c8c550e96 0x12e445c86710cea) (w 0x1684074806d0196 0x295c4f685690b3a 0x26f4111880309ae 0x26634986bf100a)))) (q (q (q (w 0x256441f82cf0819 0x26450780cb8392 0x27b44de8223043a 0x6ec61e86bf100a) (w 0x234c10185a10b3a 0x4640748693026e 0x4e402989a10212 0x15a40068115023a)) (q (w 0x16840dd80ca8133 0x1abc4ac40cb8ad2 0x32c3e28a530d7e 0x1a4c50789350c12) (w 0x45408e81391342 0x82435f40cb801a 0x27b452984b90cd6 0x193a0dfc7c30f8a))) (q (q (w 0x4643d9821d8462 0xc43cd42318212 0xc64998079006a 0x9b608481190f71) (w 0x22540e0835d0645 0xc44f68805130e 0x82401d823108fa 0x32c0df85a10b3a)) (q (w 0x1a4c05885690132 0x2684084811901d2 0x45408e813900a6 0x27b40e54031801a) (w 0x13c435f8497100a 0xb643438b59187a 0x227a04cc0e90d26 0x1b413683a9032e)))))) (q (q (q (q (q (w 0x2640848119026e 0x4744d080af0412 0x80c0304099801a 0xea45ac88a3143e) (w 0x7a449a860905b2 0x4e40188099141e 0x3a408a811d1342 0x14c058800d026e)) (q (w 0xd5415889588063 0x24d41d483231146 0x1294296857c8133 0x264286842d0a3e) (w 0x30bc53a40cb8412 0x6fe34981bb03be 0x532065c0cb0161 0x19446b41cb83aa))) (q (q (w 0x213c42e866b090a 0x153c2858693003e 0x65c31b88a88407 0x251a101c2030d5e) (w 0x80c118c8a1032e 0x53417381db03be 0x32c10481cb0646 0x1b402580530062)) (q (w 0x2c400680af026e 0x22a42a880608063 0x12e28589831112 0x14e45080611101) (w 0x47428f81ad01fd 0xc601880488197 0xc7c0fe84631479 0x1484043861d149e)))) (q (q (q (w 0x14cc4a340ff854a 0x80e403898312b2 0x186409c8a6d1176 0x293c06e83350bea) (w 0x268408c81fd0456 0x29b4101420986f2 0x2eec1a08b1e8407 0x25e424d83930bc2)) (q (w 0x12dc33188891306 0x26f44f6862d0972 0x1afc4018a57100a 0x10f4206422b8d26) (w 0xd043c586330c8e 0x253c0df8a9f1776 0x8ac4ac8883129a 0x200c52b813700da))) (q (q (w 0x1afc40289bd0446 0x18420dfc6930272 0x1f5456880350eaa 0x1ecc25c84b70d86) (w 0x28644a3893b127a 0xbcc0748109037e 0x135c1118203066a 0x201440189ed137a)) (q (w 0x18641098c3d0d7e 0xb2c52782490c26 0x3fc10486931342 0xc41bc8139015e) (w 0x14c4a341bf801a 0x264316804a80a7 0x80c19a8ac300a6 0x201440689ed0f92))))) (q (q (q (q (w 0x4e434989a10d7e 0x6fc0fb80f68097 0x10ac5be40538062 0x14c2fa825103fe) (w 0xde405780ff0596 0x76c0a640538062 0x12402981150133 0x3de1bb832280a7)) (q (w 0xcac025843b16f9 0x6e41be81f7048e 0xde407f82cb05e6 0x6e608485b90bce) (w 0x12c46c82a91179 0xb2c09b81b90696 0x3dc1bc80ff1342 0x12e08485b90d26))) (q (q (w 0x12e02587171879 0x1ecc44f8033032d 0x64a0dcc7b90f6a 0x1974192864108a2) (w 0x2df461e8a7508f6 0x91c134843b054e 0x59c33f837d03ee 0x12c269834d01ba)) (q (w 0x42416e85e70b72 0xb2c09b806d0372 0x1bc1bc80ff1342 0xc402980f700f6) (w 0x124349800d015e 0x2f608a80bc8097 0x1ecc3f880330a79 0xea40254167802e)))) (q (q (q (w 0x6e611889348097 0xdec1a6840901b9 0x204165804b0752 0x34018805301ee) (w 0xdf41aa82b08097 0x256410589351146 0x153c1a681db017a 0x3fc0258049027a)) (q (w 0xc41bc80af0596 0x144584031801a 0x186424382508097 0x1642029c62903fe) (w 0x250c1bc8955000a 0xde401880af01fe 0xe5c2c98c34817b 0x3de3038509090a))) (q (q (w 0x1484155862b1255 0x5c60d6817081ff 0x6b601883a712fd 0x6fe290807d02a5) (w 0x250a101c5670191 0x72c4588005037e 0x80c065854712aa 0x1608c8031015e)) (q (w 0x250c521846309d9 0xe5c24284be8197 0xbd20dfc6a10a12 0x6fc06586810d1a) (w 0x3a408485510392 0x3406e82f31122 0xc4057817112aa 0x100c01085368197)))))))) (q (q (q (q (q (w 0x290c1298463139e 0x15440e481bf1286 0x45408488911256 0x5c44aa800d01d2) (w 0xc4002884b015e 0x154407b4021835a 0x54c0ed8a431122 0x22c42bd81c5029a)) (q (w 0x2c400680210396 0x32c057817112aa 0xc44ce80051096 0xaba010c1ad017a) (w 0x100206ec5410aa2 0x3de3038509072e 0x6fe655898509d5 0x179c0df81d501c1))) (q (q (w 0x1c40ed892b095a 0x3dc4a18a4301fe 0x7ac106825f0042 0x255406e80b10196) (w 0x16c4057800502e2 0x212c00680bd035a 0x1642006c2030062 0x250c0258031032a)) (q (w 0x255400681df01fe 0xc4057800502e2 0x1f1c2c485a0800b 0x117c14c832c801b) (w 0x1f0c13b83570336 0x27d426389c51162 0x27fc5508c4d18ee 0x263c0dd81d51a3a)))) (q (q (q (w 0x126434e854f1252 0x15cc3618a3509ea 0xfa44a14021933a 0x1e841178a9908c2) (w 0x205440d847b1376 0x126427a86d711a2 0xc636185730d3a 0x13640e683d9036d)) (q (w 0x324059834d000a 0x175c053404b83aa 0x1234248865b00d2 0x286c0318c9b0096) (w 0x2cc029803112aa 0x7544ce884b1722 0xd1419a8363000a 0xd3444885550192))) (q (q (w 0x4d40a840319336 0x250c2188485098e 0x7242aa8335026e 0x176c49540539122) (w 0x14c29185bf1926 0x7544aa8a1b06f2 0x14e4cd834d000a 0x1a634e84f5098d)) (q (w 0xcd400281c900a6 0xd344488555133a 0x10c446640539336 0x25fc23d84930d36) (w 0x14c42580310096 0x22441b186c30aaa 0xcd41a6834b1336 0xc64ce80050ae6))))) (q (w 0x326c657858f1255 0x3a41d78a1a8097 0x1b8c41289ed0096 0xdf436181ab06aa) (w 0x754167899b1586 0x2674002857309b2 0xc60188005146a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,314474553374930035568724746310),(2,10268360756),(3,15369674953),(4,5645244165244550815775),(6,263409181593790168759257686229037033839690056481374238),(7,119860593524869),(8,963839045975851093),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(13,7768700182563646550120300613918744),(14,13872496543862459400265),(15,4056868201548569772084925674881121),(16,398662938674719213997970350165),(17,73752444958323253210849413),(21,11073994836),(22,116561655931021),(23,1693419987257696329),(24,5866753745905271971892),(25,44130736737887397350023220),(27,12013936692),(29,876630),(30,32038784983802034472189980),(31,446491011560228776893611102292954302693384),(32,106389051190802268293767200),(33,103366625961301252495368217),(35,8120762420),(36,10268672052),(43,8322211925),(45,37783359518432397925539869),(46,16375775284),(48,106390158035981836895903773),(49,125908377215129),(51,657599221733957657),(52,314474552489432276285918773280),(54,548888),(60,56494542842844045061542538519756570630),(68,14295474228),(69,954846692007223385),(74,3166850113202627131669033295454382120826470417),(75,386578382959305066761281567924922548912145),(76,86321931649160),(84,34712057827480193221319086663090532467538193948687),(85,708140088780875086135868735505),(86,126457260597391),(88,1376296),(91,999917328266674329),(92,5903665252850321113208),(96,88517128732696),(97,124523196739434889154707464),(98,9002970472558433034292),(99,7708187196958725059795520710180941),(100,12685000756),(103,120407060545683),(104,2576175538225075449395465035399212),(111,124826276843654475745517590),(114,117661166673945),(117,15235268774),(118,3910993502291873857566),(119,21104029996758603967796020398598299680),(121,702645112807268373),(123,250093207781356225952919879697),(128,14020097521899533074492),(129,14362312756),(130,37783285731455555479003161),(132,84122639949876),(134,86321663205428),(136,117107988783156),(138,86321931657268),(140,84122639835188),(142,117108257234996),(143,86321663090740),(145,117108525670452),(146,117107988668468),(147,7822122130718134927413),(148,1409171),(151,8321925144),(156,954848891298914397),(158,116558702321757),(159,105016045330589),(162,8376949640860924514815124446044242),(163,106393368044172988675457056),(167,13872496542763149090889),(171,7969952794534623781000),(173,21104030033899525819792409015706091549),(174,14093884494344469569567),(178,56494928233389546616944317454810161172),(179,272251816444256945998564842140578140135476),(180,999917328870744217),(181,32154429962150614613394446988229873694625247789087),(182,122060220711059),(183,12617996333166656643094),(185,309514329519480530407497375761),(188,314474552489409757186122571805),(189,68627358603005040672876071147077681192),(190,102763306790158905553362969),(191,540424893010434364458247192645979915853830),(194,990910679573102740),(199,846815671781787608762110640150),(200,954846692007157833),(203,314474553374930040517063884831),(206,1458348),(210,7707630123941009637078583111696412),(211,14228095063),(212,118760074846344),(215,6896568975908937534593931405860884),(216,14363033724),(217,57430138360374167539490960),(218,8449599695888791928980),(220,4300366059747050387775792737747010),(222,954848893110493205),(229,87421443276936),(233,8191286718314182811793),(240,21103644591356310488466181659103166495),(241,20771581045703950444950140085680128020),(242,972895727750684807),(243,240188780772721991279255486486),(244,689132665597231156),(250,3136266277243238670357),(251,95119098552372),(254,92919806599220),(255,125905424130100),(257,1548340),(258,125905692565556),(259,314474553264303625318252920892),(263,1026913085091250229),(264,1026915284114505781),(266,38388006895679902000087060),(267,8449599695888791535749),(268,12819038232),(269,2535563672762438451610998977085456),(270,15503253556),(283,103365905580192),(288,126455716831369),(290,11544084639),(298,20771540461077702439256227647985000465),(300,88520953937948),(301,1769972931565568044),(304,945896811412547767347213746254),(305,103915594154037),(306,8376949640861514810622184549638214),(307,67963718123630520544414784668303507460),(308,12483674284),(312,21104030033899525819792412865741619225),(313,106390158035979637335777305),(314,896314743211597958),(316,13872496543862459392073),(317,69823915677937673894011027),(321,8412616101108034379800),(324,2576168112700127722386565512773654),(327,1044931881580167208),(330,108203214755541699262930991),(333,7424248318090267605799171332358214),(334,88521223381022),(335,990889235472162964),(341,968384431541919879),(342,1450024),(344,314474553374930040516258545695),(348,950370032562618505),(349,314474552489441279634735104029),(350,7674633752569565028492),(355,7416370328337436999816),(358,106390158035981836895903769),(362,4021673968383801278492),(363,702645110458195989),(364,1466420),(365,12550823988),(366,12013690932),(369,90170490781748),(373,881448370804924729788666912789),(376,125905154768936),(377,103365100077108),(378,1098981675118133300),(379,1098981675118002228),(380,1098976176620339252),(381,71335183677961896652873934),(388,10200981545),(392,314474552489441284032781590545),(397,1044962122311327879),(401,1556532),(403,544758907139044796178082349176),(404,115457101809206639326847023),(407,1099002567986659483),(408,314474552673922235021151223861),(409,9039760383413524357277),(419,126458199482487),(420,103916399468596),(421,12684992564),(422,12684861492),(425,851282595698409525),(429,12655029451596168396860),(431,21103847432788343848839105142306635796),(433,12819202207),(436,4095636594410694066220),(437,15504007303),(440,172884214037704915515739446193407505367069),(445,711654512695975969),(447,80273342496835),(448,262473514794756239832910438404),(449,8052963399303364421297108674666500),(451,936832844864520328),(452,108311694327940),(453,109411205955716),(454,116008275722372),(455,124804368744580),(458,107599010100150317097787465),(461,959380530352267398),(462,725163654659670032),(463,7822090597270244720668),(464,963880279541031001),(465,945889557857643573877366472783),(467,1876020),(468,1302580),(471,1531277205459083284),(473,117111478493317),(476,1026932878649892996),(477,127006210785439),(483,88520954478620),(485,959350843269759096),(486,12027664488512367419398),(489,127008761307337),(494,8117540287059971874949),(497,1035941177416278150),(498,1035945575865442438),(506,309520072249205631669158674492),(507,7933059331129169125523),(511,968391031362986036),(513,14966956190),(514,309521583664707542088912445460),(518,3570100269443272320078323456376920),(524,15053020595190753755202),(526,112709740839044),(529,113809252466820),(531,114852565098911131977089069),(532,120406322233476),(535,292183169080179185646930468886),(536,13422501975),(537,314470019017617731374748778528),(539,8486470664937689784454),(543,314474552489432276285918461972),(544,855780697901891741),(548,8560325190828690899118),(550,8080520668436440973452),(551,314474552489441284032781615133),(554,886468435123296014099766976591),(555,14093884498194371059791),(558,14093884498194371043399),(561,968384434159108228),(562,102762974703728482190598164),(565,7637744768020833730696),(567,1076477972109123721),(568,527425932572828993108897931316),(572,1040449725315408017),(583,65894427067769522454855813),(586,127008962699471),(592,1098981675117879348),(593,14757800630218742456338),(599,707149264137011296),(608,66498779297112941655138438),(609,8523427206229543993549),(610,314474553374984090860693209176),(611,2576175539736011340464121482543136),(615,519972560685220443149892958278675641761823),(619,3383679),(623,12617996333166656798742),(625,2576158208877692809053328533602336),(626,108313439240333),(637,134705476960309),(642,12618036865012607426579),(646,16443416628),(649,16443547700),(664,102764192211356995230998601),(667,972895730838061214),(671,134153036398644),(673,855787295105851537),(675,103363288014900),(678,8191345248066774179987),(683,115457101809206639528173615),(685,968391031027605556),(688,14832795855),(689,299612018463099035160114962464),(700,106389051208817216626221087),(703,103367511418528140332621849),(709,106390158035981836896297033),(710,14020088513048594522141),(711,117110606028852),(712,8053489694),(714,8412688192242478899252),(725,1040449724912705683),(727,15436906723),(729,1564844),(734,134153036267572),(737,170160791926406762045179126039182974386198),(741,1062977070777794724),(744,1071984270166614182),(746,959348643239198748),(748,1711436585125765173),(754,118207768682603),(760,1022576859681883562968399667273),(761,959370086669557812),(770,8486403079601895841820),(786,125905088446516),(791,954848892909838389),(795,309521584181274929547153317940),(797,59485508650031222213458178638443257922),(805,981902929958609095),(806,1648378493358686254),(807,1359924),(808,4095636594410358423596),(809,37782510954693660795731988),(810,1098981673708707892),(811,29319698144468333557448726),(812,9039863975001919627396),(817,36573843412016810471006228),(819,2535595865248236584062326535585824),(822,1720444882952634419),(829,1032473428561973812063675949092),(830,8052963399303364421297108674592772),(834,4361203381411245748106015319760948),(852,309521584181274922949278072861),(862,1040449725517078681),(864,309521885637935051961304064025),(869,118760745934993),(870,968354193227153503),(876,1711436585126035516),(878,116554742833177),(884,1022608598670405184976264560727),(885,103365905481887),(887,1787965337157812228),(888,309512818362206001125912772628),(890,1842008532686258180),(892,15384998937023700566036),(893,314471832406338143370275766292),(895,3547445),(896,124826092412252981700476978),(898,14315015698960621871108),(900,12751806599),(901,3547409),(909,8376892688969767052955846304800777),(913,3547417),(914,3547421),(915,3547423),(916,1035937873780482153),(917,109413353537668),(921,1035953266943271017),(922,3350823),(924,3547433),(925,14352044320389790793794),(927,1783483730447679532),(930,14794766178158820032578),(932,314474553264204533479919493149),(933,14942340130748496445506),(935,3416373),(937,106389051217826615441072201),(941,3350841),(942,126035018123768025208995866),(944,32947139744644019507281964),(946,11695713173775615361090),(949,262474421489161483201370275844),(950,122060220833945),(955,3252551),(957,13208413748962578186278),(958,702630816807034901),(963,3514697),(964,129661795582611912733114394),(966,14610298737421724516418),(967,15571148975),(968,126035018231867610875183154),(969,80273342496875),(970,8449266384980709154841),(971,129660873218382780596396061),(973,1026900988382969956),(975,977398225181523992),(976,3449173),(980,972895726811005060),(983,1892524),(985,900800198816596040),(986,954843394345042004),(987,80273342496892),(988,80273342496894),(990,1022569908321500267456127115302),(991,963850593599782998),(995,106389051190801168647921696),(996,3514721),(997,1035908187637710950),(999,684627416702812184),(1000,80273342496864),(1003,3449189),(1008,3449191),(1011,905307647540011128),(1015,3006791),(1016,657604719426961424),(1019,118757994471557),(1020,977365238222061640),(1023,9002984003701568995476),(1027,37783396443447944108728380),(1029,66497856833787026402918545),(1033,119860593524856),(1035,126035128817741066922393660),(1040,3137889),(1049,14093884498193632993367),(1083,12986944728737324933137),(1099,14020097521897922011165),(1103,711649014467035166),(1115,37783433336941040001228877),(1118,1026930674659958889),(1119,314474553264218049226603929629),(1121,314471832406347149468475039769),(1122,8191340761509711290521),(1124,38388007003775089955758153),(1125,7416248718502241697832),(1126,2535603292888472296343975930495036),(1128,309521885637935051963451965500),(1132,8412616104406569263134),(1138,15200662117170553880664),(1145,8412670170691841892436),(1159,1032473428561955796015093415956),(1169,14093884494344268242975),(1173,80273342496888),(1175,34439353320007497334100019086650666873569285840966),(1177,102762421346446116274118676),(1201,544992185599828041),(1213,716156463324733575),(1219,13872523567109692366921),(1224,11946786982),(1226,12685000861),(1228,12483698833),(1232,954873080286290009),(1233,103366958043230825345597513),(1234,117661972242521),(1237,14093884498194169839678),(1238,103367511432038939215175702),(1239,3833689889643356141197864492261408),(1240,1523889),(1241,1720444882952806462),(1242,3416421),(1243,12618009843414641926169),(1245,3383639),(1246,3416445),(1248,2535603292888878138225496202870864),(1249,2535603292888878138225496202870816),(1250,309521885785522518650746675232),(1253,547207885371119329798789759007),(1255,118757927362696),(1256,108203214782563847118823494),(1257,977365239832674376),(1261,15436013655),(1263,113260906135695),(1264,88520954478622),(1266,14130642861308324216864),(1269,122060220711091),(1270,3416405),(1271,1099008066954502308),(1276,1040450275608510665),(1277,314474552969101674194794111049),(1279,314474552895283167754157989920),(1282,1035953266741813344),(1287,689132662241525788),(1288,1004404982089474194),(1290,8191070527389791625358),(1292,7379386762146062336052),(1293,689132664657707060),(1296,262470492037476332793191841836),(1300,1458239),(1305,1556627),(1306,974935),(1311,720662262310903941),(1312,108203546823956623799140390),(1313,977365239832690760),(1314,3514709),(1318,684600475916083224),(1319,127554691563656),(1320,968391028141875336),(1321,3449209),(1322,103367511432038939214684179),(1323,3383655),(1324,14093884494344469831742),(1326,131407076188334),(1330,703187724824897537175839735820),(1333,110512261349512),(1334,38388007003775639376035900),(1335,14093884498194371297374),(1338,2454463750953809599533818548191264),(1340,118757524570133),(1343,2576175540340953888138649257287712),(1344,8560262144832491298952),(1345,274854729019115366590001463342),(1346,3449175),(1347,3137879),(1349,2109610787560398836092710112460808),(1350,14020088513049064284205),(1353,2535603292888472287334577115463712),(1357,118761551274137),(1359,14020097521899533074524),(1360,2576168112700238546999185020272672),(1361,14130642861308592717904),(1362,3514711),(1363,981897982155882520),(1364,102762273731957281459183645),(1365,14020097521899197399100),(1366,2535588435190149223542019976560672),(1370,2535603292888472296343975930331168),(1372,14093884498192559169598),(1377,846773498512924825),(1381,309520676712101926535528972310),(1382,1026918033095172228),(1384,14093884496543895789647),(1387,106389936675054051691593757),(1388,106390084249006641569308697),(1391,314466089824209518745889587232),(1392,12618144956902162473030),(1394,66498779238544706425299091),(1396,240188780625143531241661005846),(1397,106390084249006641368006681),(1399,117108659953811),(1401,109957136179285),(1403,118761685950662),(1404,56825417196149820615712908),(1411,2150128559605231334346751075393563),(1413,16443228326),(1415,13171538285660035973180),(1416,118761685827731),(1418,1859774),(1423,314470321470415540720478142508),(1426,12986944728738331992096),(1428,520008285837809994842003416201910221987902),(1433,995412629462950021),(1434,1035953267077488745),(1438,38388007003775639510253630),(1443,1035945576267300947),(1451,972875386315767943),(1452,15503605895),(1457,8486529178192438960152),(1461,13208332683068834390054),(1462,2150170653798176453410861072367660),(1463,6494006103054195196039),(1465,102763306898245296610058260),(1466,8781668101464324505702),(1467,1035937873579024485),(1468,69521204589670402100551814),(1471,1360031),(1472,14093884498194169970750),(1475,14093884498192089202719),(1481,1458335),(1484,102762974748767778006278212),(1485,106390158035981287140532256),(1486,2251609936497299083896645445173292),(1488,66498779238544706290983045),(1489,1004420928095117432),(1494,117658348167263),(1500,14020088509750529458235),(1501,14020088509750529450013),(1505,707149264137011320),(1506,262470492148165809933201719312),(1508,122060220833993),(1509,6442885145),(1510,103367843581520306378563606),(1517,8560194582591139094664),(1520,130857454854310),(1522,127008023158985),(1528,959350843269759072),(1533,900799098633592913),(1534,269902968788186869195566759980),(1536,127558852821167),(1538,7768455063181427584327969562476580),(1539,972895731106521223),(1541,812120101569158100485778120709),(1543,8523368657784785150088),(1544,119860794826872),(1545,604183655912936430039030988932),(1548,62870636653085369849487496),(1549,86869740888159),(1551,2576175539736011340464119670374431),(1552,119860593524832),(1554,119688342092277903713206338),(1557,12544222866020157857817),(1558,900799098364567561),(1561,1040450275608510599),(1563,122060287959187),(1566,15436030071),(1568,7969961829225025052831),(1574,2576168112700718175857000131002400),(1575,14093884498194169970782),(1576,109957673066521),(1578,108203214755541699263078479),(1580,106389051217824415410806801),(1583,109959283679319),(1585,16846110911),(1586,8117540287063193264261),(1587,954846692007116853),(1589,67102983767833649421090950),(1590,5829873742162616893465),(1595,2393564522011669832017055712542742),(1603,1728702),(1604,1458337),(1606,38388006895680449608409117),(1609,972888031169290375),(1610,118761685328007),(1614,69521425950599287018160262),(1615,8486475169637500256390),(1620,8486484173537817460935),(1621,118757927362708),(1622,69275742871637),(1623,7896161314639889727633),(1624,12027736547755672788998),(1625,210014640627806),(1628,118761685926095),(1633,1022576859644949537476464681022),(1635,14093884489946221633567),(1639,118758397124744),(1643,314470019017617729175188652064),(1645,7563957791726800871560),(1648,122610379243678),(1649,1040453574143393927),(1652,120411020517535),(1653,115457101795695841048772687),(1654,1035937873914699881),(1657,8486403077402872586264),(1658,972894628239057043),(1662,1360019),(1665,720662262310830213),(1667,1035941177416278206),(1669,118211795460249),(1675,972895731106242695),(1676,1035941177416278183),(1681,1010196854899879905402200621122),(1682,106390158035981836896362576),(1683,118207835963539),(1693,2109610787560398804565860903165960),(1694,954875284611965065),(1696,103367843513966311968006217),(1707,106390084249003342296588320),(1708,7637744766371566289032),(1710,1425580),(1715,7969961830874493427847)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755307 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12e27f85731679 0xbcc56681d50dd5 0x7dc1658ac280a7 0xdc561407185e6) (w 0x14c289820505ee 0x53201bc07105e6 0xde0ea80370a8e 0x1364292850d00b9)) (q (w 0x25fa029c151000a 0x864b989550042 0xb642f9852502a5 0x232038c00509b2) (w 0xb645ab819d03ee 0x1c40a582f3004a 0x2a82029c05303be 0x3ec37740718d86))) (q (q (w 0xc6416a80450e7e 0x36c31082770532 0x29fc0348adf18ee 0x1264038821513fe) (w 0x32bc42540698a9e 0x25545d68069038a 0x25cc458899d0042 0x16f402385f30a26)) (q (w 0x136409b806d05b2 0xdc0028a3507ce 0x13d44aa402180a6 0xb6402385f312e6) (w 0x14c1f38021000a 0xcc3d940218092 0x160c22b892e806f 0x14e40184d70a06)))) (q (q (q (w 0x324a010c2030041 0xc4458406983aa 0x8540e481c11096 0x224450d8049133a) (w 0x3a4002804712e6 0xf9c018c021022a 0x15cc1b88048814f 0x1b450d85fd12b2)) (q (w 0x28644a88a0f026e 0x8408e894b014e 0x4e437d4049800a 0x2057c0570d3a) (w 0x250a059c99d19da 0x15cc1e281450002 0x1e7424c8057015e 0x45407480b3075e))) (q (q (w 0x2bcc2e98021023a 0x2f600280a70092 0xc405e896312e5 0x25e2024c0050092) (w 0x293c12781ff0452 0x2c403780490596 0x46430186090066 0xce2fa80210212)) (q (w 0xc2037c06f0161 0xfbc2ce40318066 0x267427b80af0ae6 0x11944f687c312e6) (w 0x22442ac80a71286 0x47408a80e90062 0x1402b869d0042 0x12410e89888063))))) (q (q (q (q (w 0x8408481191256 0x1600280310002 0x140f4821d129d 0x160248021023a) (w 0x3da010c57b0575 0x345c667403183de 0x2bda019ca510f52 0x316441740498e56)) (q (w 0x2be12680b0814f 0xa2a05eca6b0161 0x135c55c40cb858a 0xebc21f81990f3a) (w 0x36e2a7857b0ca6 0x3760ed82ab1785 0x1d6c1c081ef0629 0x26cc20c82ef097a))) (q (q (w 0xd64048815f0cda 0x1e8404a8a650302 0x11fc37f872509ae 0x207c40a881b0906) (w 0x224444b833f0576 0x1b2c42581c501ba 0x250c06d89651486 0x4dc036854f0012)) (q (w 0x1a94074857b131e 0x18740584091800a 0x36e2ea839e812b 0x28fa06ecb7300ad) (w 0x5f402b40e183b2 0x3ee20d84c281ef 0x15a07fc6b304f1 0x194c02b41098662)))) (q (q (q (w 0x46627e8656822b 0x1f1a08ec6b70651 0x41402b41358a12 0x52e16c8990820b) (w 0xeea0b8c6b70aad 0x5e402b417d83aa 0x10627e804082f3 0x1d82030c55500c1)) (q (w 0x1a4c26241958c42 0x6b61c486848357 0x2ff20dfc6231505 0x17dc14d41cd8c42) (w 0x7fe2a7821a83d3 0x992077c0ef00ad 0x1ae40bd42038792 0x126427a879682f7))) (q (q (w 0x15c361858d103a 0x82615f80b0840b 0x2c2105c2c10161 0x7dc05841f983f2) (w 0x85615b80b083ef 0x2c210dc2c90161 0x183c058421d8c32 0x8a630d80b08447)) (q (w 0x2c2115c6130161 0x8ec058422f8c2a 0x20604080b08463 0x2c2042c0850161) (w 0x1ec0584087810e 0x1de03b80b080f7 0x2c2039c0730161 0x90c05841fd83fa)))))) (q (q (q (q (q (w 0x87e10f80b08477 0x2c2110c2210161 0x7ec0584227844e 0x80610080b083f7) (w 0x2c203fc07f0161 0x8fc058423d847a 0x89611280b0847f 0x2c2121c24b0161)) (q (w 0x93c05842478492 0x8ce11a82328163 0x83a106c2350419 0x8d4046420f846a) (w 0x8d635a84ce811b 0xe9a029c6b300a5 0x926495821d0616 0x92e28982f10b99))) (q (q (w 0x1f3a126c2ad0161 0x89c2f7424f8f2a 0x6ec20687b884a3 0xbc40687c90b42) (w 0x153c12887cb0bfa 0x1ecc3da8c210ad2 0x148428f82ad09e2 0x1edc1c787a909e6)) (q (w 0x10a420e838d0716 0x24ac12782490846 0x94e18580048493 0x926495824f0492) (w 0x93e29080870821 0x1f2a12fc30d008d 0x2145ed426584a2 0x97c3e7426d812a)))) (q (q (q (w 0xe243d98095049e 0xbc132424f8716 0x2542084277871e 0x1a9c2e64279810e) (w 0x16cc220427d843a 0x5c10f828d83b6 0x1f443f881fb02e6 0x269414780b108f6)) (q (w 0x92c043840f04da 0x17f43cd87b3049e 0xe243db85f50bee 0x5ce3da838b071e) (w 0x1ecc3e888c90055 0x1edc28f85230f7e 0x200c07f426d8962 0x1ecc3df8b6b14ae))) (q (q (w 0xe2413682790f52 0x9b6109838b0f36 0x1f42148c5230821 0x89c3e5429b8a2a) (w 0xaa152c1fb04da 0x53c40289bd0202 0x18c41468017067e 0x17f43df82fb0496)) (q (w 0x87c3e5843704da 0x1edc34982a5044e 0x12c42118429071e 0x8fc14887b30462) (w 0x24ac1c4838b047a 0x9c4301825e8463 0x1ee42b98005154e 0x10a420e87b70f26))))) (q (q (q (q (w 0x8fe49587d10846 0x2a9c003803704e1 0x8fc2b980050f36 0x10a420e87930f72) (w 0x1f44238892b0846 0xde1c487b7071a 0xdf40e881d702cd 0x15ec19a889f06c6)) (q (w 0x1abc1388a6d055a 0x14643db87930f72 0xf9c301892b0fa2 0x2a9c18781f7049e) (w 0x1efc124855b0f36 0xe341c48471006e 0x1f442118429083a 0x95201bc7b71256))) (q (q (w 0x227a0b3c33f0aaa 0x1a4c55681c5048a 0xcac0ba41d78f6e 0xcd4561837d0312) (w 0x76c26a854103ae 0x12140b38017022e 0x2043f880a50fa2 0xe3421482ad0162)) (q (w 0x7ec14d86310c7a 0x9f43d985c70462 0xe2400386a7043a 0x5e3db8693071e) (w 0x20cc36f86cd0f7d 0xe2c1c785eb0c86 0x1efa052c7b70d86 0x1f2c3dc88c9086e)))) (q (q (q (w 0x2920b3c3e70f6e 0x1abc00e880309ae 0x1e6c0b3822b0f72 0x9e200bc515002e) (w 0x5c3e840a58a46 0xe241c580a50f66 0x92a00bc0050616 0xbb449940a5843a)) (q (w 0x153c4f6867b102e 0x8ac3e54167872e 0x59c4028277005e 0x93c124879b0c06) (w 0x5d628587b70716 0x17d4156817304c9 0xe3c0ba87bf0002 0xe2c00280170f6a))) (q (q (w 0x5e49587d104a6 0x1f3c3e885191255 0x89c1824173802e 0x75e10f89948313) (w 0x8c61b3830506fa 0x19e00b80670f9d 0xdc17a423f8752 0xde03382d90a1a)) (q (w 0xdc19a8c1f0f71 0x1ed411f889f0386 0x1edc03381ad0d26 0x1f3c49587d10a32) (w 0x1abc3dc4037802e 0xc3c052879b0c6e 0xe3c1c487b704be 0x24ac03380170f9e))))))) (q (q (q (q (q (q (w 0x94201bc0370fa2 0x6b6115838f0716 0x7a424f82670fe9 0xf1452b85070c76) (w 0x1f420f4c9bb0a0a 0x302c22a81e91192 0x1c6c3c3839507f2 0x20344da89bb14ae)) (q (w 0x1edc1bf88051006 0x1e6c2d486030a0e 0xc3c0d687cb078a 0x24ac00b87cf04be) (w 0x97c07f80370f7e 0x24ac00b87cf0f36 0x29207fc0370f7e 0xe3c03380ff061e))) (q (q (w 0x24ac00b87cf0712 0x3fe1e2817a814b 0x9401bccfd006d 0xde03d803682f7) (w 0x2bc17f81f90b65 0x82c03b80d6835b 0xff4275409d813a 0x87432e41e989e2)) (q (w 0x21c04a8412847f 0x92667e80a4848b 0x92e03d806f0476 0x259407283c50085) (w 0x48c17140439286 0xd543458b28849f 0x26ec11383050606 0x1abc472825589ae)))) (q (q (q (w 0x79408380a484bf 0x7960ed81510fee 0x327a132c10f0149 0x99e1828c871a2e) (w 0xc12019c06f0065 0x32e4683426d844a 0x61213bc4a515ee 0x129428e8c0704ca)) (q (w 0x1a3c2658d2684cb 0xb8432585390a76 0x7a43e88af70b5e 0x301c1d683a517ca) (w 0x2ccc63241e9894a 0x9f61138be084f3 0x1ffa148c21b051d 0x146c023429b876a))) (q (q (w 0x6a2152cbcb12e6 0x5a405b8c370572 0x7a42608184816f 0x25a0b4c3d700c6) (w 0xd6439284d719d6 0x15643a4881f102a 0x5a44a580fd0b1a 0x245c0ea80c119c2)) (q (w 0x1b2c42186af12de 0x25d419f89770d86 0x140f2888712e6 0x15a41ea896d07a2) (w 0x13cc1528865016e 0x3061858086816f 0x13cc4b980b702aa 0x2de1528865000a))))) (q (q (q (q (w 0x321c4a583550e91 0x13bc2768af70ad2 0x1abc0028975016e 0x794443897712e6) (w 0x2de27982a510ca 0x19620b4c4a51acd 0x3384268818507ba 0x2fc40a98cab0806)) (q (w 0x12943b68cb902d2 0x2dc49c850f1296 0xa94432897309e6 0x2c2528032816f) (w 0x317c06080048017 0x21944b980b712b6 0xb7c0d64033854a 0x82410a821104d2))) (q (q (w 0x8bc11380b1015e 0x8945f88152815f 0x13cc060c095049a 0x256c62f89a50066) (w 0xa944328973016e 0x219400289730616 0x11b468c4033854a 0x8e0138022816f)) (q (w 0x8ca0c2c227006d 0xb8467e83010542 0x7a61aa8a32835b 0x15411d823d007d) (w 0x2fc44b5814d0d4e 0xc1410982250ef6 0x229c4f08367162a 0x106439a80ff0b0a)))) (q (q (q (w 0x245c1e28d410006 0x26ec000894b12de 0x1e1c401820314ae 0x1a4c35986bf101a) (w 0xe019897312ea 0x24e43fc80870181 0x25cc000894b0006 0x77c04681528007)) (q (w 0xa01fc0a519ea 0xe4b980050616 0x291440e858d0009 0x25cc4ba86c301ba) (w 0x3f417886248183 0x18c4a580c101d2 0x174c50285fd1272 0x18e4b980030bfe))) (q (q (w 0x12bc060c2250499 0x21c03188870132 0x17d42fe85ff1272 0x97a001c9730006) (w 0x229c05885850bea 0xc143d783670412 0x25b411386930066 0x18e4b989750006)) (q (w 0x18c037807b0491 0x94c001896d044e 0x2040a6400392e6 0x266112864e80c7) (w 0x376113822b0161 0x932001c00312ed 0xa42101c22500e6 0xa545b6422f80ee)))))) (q (q (q (q (q (w 0x2c7c37089d1189e 0x8ee36186b50b52 0x1a7c31a81f10b75 0xcf431a8b0f03e3) (w 0x139c207423d8d3e 0x87c0a54249882a 0x9220a5c34b0192 0x302124c09500fe)) (q (w 0x1ca2060c073012a 0x30da129c733000e 0x29205bcb11016e 0x3e00a8013001e) (w 0x19a009c709048d 0x33200ac06f00f6 0x2c4140846b13be 0x1ee040820b051e))) (q (q (w 0x3062105c2e10029 0xc4ad425f8102 0xa5623e85788007 0x340a06dc0db05e5) (w 0x1012150c067002a 0x17f449c42a581fa 0xaa617483ae854f 0x2c2155c21b0a85)) (q (w 0x86c04282ab03ae 0x21441528870810b 0x89c0c2824c855f 0x88e11185ad0636) (w 0xbd213ec22b04f9 0xa8c11942b385b6 0xade12e82328547 0x19a0b5cd5702d5)))) (q (q (q (w 0x284070899916de 0x13c1514067800a 0xa8e0028866809f 0x118a15fc3391771) (w 0x21c1d984ed14a2 0x85a160c51d094a 0x7342ec41218242 0x1a9c14d421784ae)) (q (w 0x5e08d801684af 0x73214dc1d919b5 0x2dfa161ca9f151a 0x44c3dc42c9844e) (w 0xefc0b642cb820e 0x5b602a801507f2 0x29d216ac36704d9 0x52171c699195a))) (q (q (w 0x89c12682e799fa 0xbc661e82ed8456 0xb2c0a642e385c6 0x15bc3c6817f006a) (w 0x14ac00742f5932e 0xbd445a800d016a 0x76410d829b01aa 0x11f42cb884f0102)) (q (w 0x1364171847b090a 0x4d440289ed132e 0xbc435f880d0f92 0x7fc4cf400d8d32) (w 0x16942d0848508fa 0x1afc40687c9001a 0x265c4ac887305e2 0x3603689a10d32))))) (q (q (q (q (w 0x306a171c11302e9 0xa7417dc2ad0462 0x1a6453a854f0af6 0xb0c17d429d8d5e) (w 0x1b449984b90ce2 0x1afc40289bd13da 0xbee2bb86990d5e 0xbf60bb839d0299)) (q (w 0x15340b0856118d5 0xbf404080151062 0x5fc01a82fb01d2 0x20144f6806d184a) (w 0x20343e481351736 0x15a434c86af0d7e 0x12141ce85970aee 0x17942bd8177053a))) (q (q (w 0xbee0e88230853b 0xc4e42982fd855a 0x2684006857b053a 0x61c2d982aa853b) (w 0x2041c3809f029a 0x11ec18ac1db109a 0x1afc40687c90b4a 0x7fc43886990d5e)) (q (w 0x16942d0848508fa 0x135c036829d1966 0x1afc40687c91006 0x268434c800d0d5e) (w 0x8c61568230853b 0x15ec4518317839e 0x61c0a6431f90c2 0x255c4d583550556)))) (q (q (q (w 0x2040ec821b01ae 0x169423d8485107e 0x1f2414e8861063e 0x1afc401880d09ae) (w 0x268434c800d0d5e 0x153c4a2400d861a 0x15ec18b88a0830f 0x16820ecc85f128e)) (q (w 0x20343e481d9030e 0x251c34c86af0d7e 0x26840068935061a 0x2254152899e801b) (w 0x1f2409e85a6830f 0x21d20ecc987101a 0x27aa14ec8b3112e 0xb245c980b507c6))) (q (q (w 0x754426808101aa 0x1b0c0b382c2816b 0x15dc4c38805137a 0xab405a40d58ada) (w 0x15a440289bd053a 0xd406a88710af6 0x11ec242859702fe 0x27b40368c2503b2)) (q (w 0x20343e48135100a 0x340c38577130e 0x2d626c803b1342 0x121423e81ff1125) (w 0x32cc2d28ad70b42 0x203426b87c9016a 0x61c35789871006 0xc3400689a100da)))))))) (q (q (q (q (q (q (q (w 0x26f444b8956816b 0x35635786bf100a 0x2d444189590d32 0x251205ac00d1342) (w 0x2d449a8881054a 0xbd2006c9a1001a 0x15a40b6814d0a62 0x20343c3880513da)) (q (w 0x53416a82ca816b 0x594165413582da 0x4d445a416781d2 0x15a403680b5026b) (w 0x1a6435f880d0f0e 0x265c0b340b590e6 0x2d414a813482cf 0x1afc40687870f92))) (q (q (w 0x15a42cc859b05e2 0x2d643981bb0d32 0x11f4427816700c5 0x27b43e4859d090a) (w 0x1afc2a78805101a 0x21cc05a82f1133e 0x5d205ac1bb0d32 0x204070814d020e)) (q (w 0xc0417082a0826b 0x4d4423416784da 0x5d209ac227044a 0x41c0898079006a) (w 0xb8a01ac69901d2 0x196c03d4113820e 0x59c18a884d0b66 0x153c0dd88b3038a)))) (q (q (q (w 0x1ee00681bb0462 0x166c0b6c16d0299 0xc520bac1bb0ad2 0x11ec24282ad081a) (w 0xec01a81750b3a 0x20144f681bb09b2 0x20343e4858b0f0e 0x3403d80b5130e)) (q (w 0xab41be40359342 0x21c203dc1bb0432 0x5d603d833514da 0x268405a8035149a) (w 0x6e44a24035801a 0x1b40dd816706ce 0xc3401a800d10be 0x16644d58956806b))) (q (q (w 0x11ec12f40b586aa 0x15ec0e2859d107e 0xd9c2d988a30412 0x2d60dd8167016a) (w 0x21820bfc1fb051d 0x200c26b800d016a 0x1abc35f880d0f92 0x268434c803512b2)) (q (w 0x26f414e4035861a 0x1a6435786bf100a 0x211c0e983e2816b 0xe42f182c906ce) (w 0x13c41df83f900b2 0x198c25c8079092e 0x27b40b680e90c5e 0x1e1c4018a57100a))))) (q (q (q (q (w 0xe634c86bf101a 0xe429482d7035d 0x20144f681bb016a 0x15a434c86af0d7e) (w 0x16642cd857b0aee 0x136401d800d030e 0x327201cc9a1006a 0xb5441e849703a6)) (q (w 0x72455482c906ce 0xe4440885f1142 0x20144f685690af6 0x1a640c386af0d7e) (w 0xe64d0800d006a 0x12e409381e91365 0x53406b80e90052 0xdec10d82af0102))) (q (q (w 0x135c40289ed0376 0x1f242ce847b1006 0x1a6435786bf101a 0x2742068bfa8053) (w 0x87c05282690412 0xb5418282e105be 0xa423d83671726 0x1f240dd813d0b3a)) (q (w 0x1a6435786bf101a 0x3401a81870072 0x89c5bc40299342 0x2e4c16a83050d1a) (w 0x71c294887506ce 0x3401481370386 0x354441400d806a 0x1a6401a800d12b2)))) (q (q (q (w 0x88c45e400d9342 0x22aa014cced10e6 0x44a01ac8d90446 0xe6126814d044a) (w 0xd645085fd0069 0xe403781850e51 0x342fa854f03b6 0x32c01685ca8077)) (q (w 0x1ca2016c63f03f6 0xd40c2857b00e2 0xe41aa836700de 0x268401d81db02ce) (w 0xee357800d0bea 0x89c06e817b0485 0x864679826d055a 0xa42fa803b00b3))) (q (q (w 0x17f441e403b801a 0xd9c01a81c5026a 0x59c0378081006e 0x6ec00685f50072) (w 0x265403d40398076 0x33cc14185ad1802 0x342fa803b0072 0x82c1474039861a)) (q (w 0x1bc401a81eb1726 0x3f43948c8d067e 0xab42fa86050aa2 0x89c17380dc806b) (w 0x16415680350077 0x3401c85f50052 0x6ca014c30d1342 0x76c1be403582c6)))))) (q (q (q (q (q (w 0x253c1118c668073 0xa449a88f30bfa 0x331c510400d801a 0xa640764029963e) (w 0x125407d881280b3 0x222c08b886880df 0x262c2a7894e80f3 0x32e5268860816b)) (q (w 0x232a06accad12b1 0x2bc076ccfd00fe 0xbec45840fb844e 0x44e2aa88910af6) (w 0x49e23e89e515a1 0x4d6112804d0499 0xec452e8ca9047d 0x87c2e080cf044e))) (q (q (w 0x33f469381b5065e 0x4d4495810f05c2 0x87435382ad094a 0x7ec2d9416d8242) (w 0x616112826d0486 0x17042398469047d 0x33c0da832f1026 0x24ac08782e11a4e)) (q (w 0x5b42788403030a 0x1a9c003821d0242 0x48615682fb094a 0x250c4258c2d1a75) (w 0x87c32d824c82db 0x26c03b899501ae 0x1de15681dd1742 0x17e4491823d0475)))) (q (q (q (w 0x295c36186b50b52 0x94121409b89ae 0x2624115822701ba 0x212c43b87c10136) (w 0xab4494898f00ee 0x5b40ee80cc804b 0x91c2d985f50502 0xefc028804d026a)) (q (w 0x294278822504da 0x70c2528943004a 0x13615682fb1162 0x1474632846309d1) (w 0x202a026c4a5009a 0x2dd2028c34f03ba 0x335c3e086430136 0x144425848510ee))) (q (q (w 0x1a2c50884cd09ce 0xd542d983610d06 0xee4112826d0606 0x263c4a18025014a) (w 0x22c40e184a51252 0x25fc02682ad05f6 0x319406080a4804b 0x13420180250a3a)) (q (w 0x25fc156897305f6 0xf3458f8a40804b 0x7cc3c88c0505a6 0x1e3437a84a30eee) (w 0x9cc22d84190e8a 0x1c9c3f087c90346 0x209441388290256 0x16a44d582891056))))) (q (q (q (q (w 0x9ac1aa89890d6a 0xc04109822702b2 0xb8467e8d27033a 0x25fc01280d9021e) (w 0xbec45881c30242 0x1a7c494898f09b2 0x266c4b986c312aa 0x33c4094025855a)) (q (w 0x5cc19383a51972 0x31446328c0704ca 0xab4089802509e6 0x22442a285530a82) (w 0x153c4aa84a50aaa 0x21bc18489731336 0x14ec4094025933a 0x792026ccb909d6))) (q (q (w 0x15544aa88910f3e 0x13644b9899b0a9e 0xa3a012c025026e 0x1c140c1405180fe) (w 0x1c9424084850e76 0x207c549856d0aee 0x1a7c44b86c3089e 0x944a1899d067e)) (q (w 0x14203bc929131e 0x7e41358077012a 0x87c49582690032 0x2e4c18282e105be) (w 0x14615682d506ce 0x71c028805b1161 0x224407889731336 0xe94124405b90de)))) (q (q (q (w 0xb844098c1108c6 0x31046748af71792 0x2f1203bc4a51726 0x2b440af8435012e) (w 0x135c1ac81810306 0x205415d88bf0e4a 0x1b0c35a857b103e 0x267404bc33f112e)) (q (w 0x145c36e80771162 0x266c02d84f318a2 0x24a44c780251312 0x22440788973038e) (w 0xb445ac405b90de 0x90c0f5817b05de 0x207c37f822701ba 0x266c34f833f112e))) (q (q (w 0x3c402d822b133a 0xab44b9886f1122 0x157c2ae800e80b7 0x28c0fc828a801f) (w 0x87c1708d5d014a 0x1de13683050602 0x1ad4321827d1311 0xd540388cd70137)) (q (w 0x270419a863100ee 0xab42bd86c3183e 0x121417e88b10386 0x28e4a1899d1096) (w 0xd54038809b0865 0xbf4458857b0556 0x304432e409b933a 0x313401486430a56))))))) (q (q (q (q (q (q (w 0x27144c486b515a2 0x24a44c7897f01f6 0x307c19e8339055a 0x1b0c34f89c30c62) (w 0x33604a857b004a 0x25541af835500ed 0xab405180cd000e 0x26c16687c109ae)) (q (w 0x15ec36189c30c62 0x1a7c4ce8c1f066a 0x9417e88b10386 0x1a7c0128c1f05d2) (w 0x267417e88b10386 0x129420184ea8137 0x10941e8848e8147 0x33613c807f075a))) (q (q (w 0x24ac026810f1a4d 0x30425280a3019a 0x26c2798c510dba 0x21bc02d899b05fa) (w 0xc1a026c30912e6 0x2b4278868d009e 0x804011828e809f 0x24aa011c21d0d4e)) (q (w 0x13c0db405b84f6 0x26e0858014809f 0x95a010c1c10041 0x1fdc05240a38236) (w 0x36629081d500d2 0x16a078c22902fd 0x1e7c619806f0146 0x16e25284d9026e)))) (q (q (q (w 0x13643cf8169086d 0x196c117406f826e 0xd4c42581f9013a 0x1441be81c9014a) (w 0x3f4156899b05aa 0xd9c0ea85091122 0x22c45c982df05c2 0x2dba028c04d0012)) (q (w 0xd4c4258233050a 0x26741be831104c6 0x13c4d8899b0ad2 0x2e4c18282df00a2) (w 0x2445881d506ce 0x224403789550a12 0x19b2028c04d1286 0xf72037c2d11452))) (q (q (w 0xfc655815319c2 0x135c03782ef01d2 0x225c40f88150dfe 0x32e40b48973133a) (w 0x129426c81370f3e 0xcfc026876d0ad2 0x25fc35181ef1336 0x144176889100b6)) (q (w 0x1bc201fc04d12e6 0x1a0c4f7897f03de 0x266c19a828704fe 0x24458817d1726) (w 0xfc4aa80fd0a12 0x25cc02882ed0f5e 0x250c448804d004a 0x14600488b0807f))))) (q (q (q (q (w 0x54c4aa80911335 0x273c458899d0582 0x13401f8521010e 0xecc0d6892a80b7) (w 0x32aa037c52102d2 0x22c45c980d901c6 0x255407e899b012e 0x1b2c42581c900de)) (q (w 0x263c4948025133a 0xfc29083e71122 0x25cc02d8989009a 0x304415c8c0e80b7) (w 0x16ac2908ce913f2 0x14dc34483d280df 0x1bc1ea85210d7a 0xfe026803f00b6))) (q (q (w 0x58427880ad1429 0x5945e1405b895a 0x52037c98f01d2 0x2460aa8151020e) (w 0x2b0c4bf821d0059 0x2a3458f83350c66 0x296436b82bf0da6 0x291426b881d1702)) (q (w 0x1a7c15689290f3a 0x162a016c6c30d6a 0x26aa04ecad11042 0x212c2b484851546) (w 0x72c00a808100b6 0x1ad434f802d00de 0x13cc04e851f12aa 0x13401f899b0d86)))) (q (q (q (w 0xb601289891286 0x15a4051c48511a1 0x54040805b1096 0x206c3d0806f0396) (w 0xd541be83350dae 0x1a7c15681db005a 0x13cc04e851f12aa 0x13401f899b0d86)) (q (w 0x14401289891286 0x1344a1851f12aa 0x16e0ed8090805b 0x2672037c04d007e) (w 0x204a016c06f005a 0x28a037cba3118a 0x19c1be884b066a 0xb842b48ba31362))) (q (q (w 0x2e4c182804f05be 0x250c4cd86c306ce 0x13cc016803f03b6 0x144026851f12aa) (w 0x1344a1851f12aa 0x267401f804d03ca 0x25ec070892a805b 0xb60168972809f)) (q (w 0x14629081e5007d 0x912016c04d005a 0x19e290848b07a2 0x27601682ed0099) (w 0x338c04f8bc30899 0x1bc255813f06c6 0x2be2037cba31026 0x52415e804f132a)))))) (q (q (q (q (q (w 0x1bc14d84910142 0x1be0e78479059e 0x182c0be8c011329 0x212c018897f0b5a) (w 0x9428f895500de 0x25cc4a1802d009a 0xfc0f2803f013a 0x342c01f4025809a)) (q (w 0x244aa402d809a 0x22c4026802d0063 0x1340288943004a 0x67415b8302804b) (w 0x172c2248d3c805b 0x82431f81fb051e 0x3ac128403f84ba 0x1102026c2270456))) (q (q (w 0x131c4ce405183a2 0x224419f8555038e 0x87c4cd869f00a2 0xd9c07282ad060a) (w 0xc24012896510de 0x1fc126406f92e6 0x15cc227409d843e 0x22440e3899d1336)) (q (w 0x944b2886f0a02 0x14404e80a48143 0x2541b380a115de 0x1be03780c1055a) (w 0x259444882051339 0x2aaa04ec02512aa 0x7441be899d066a 0x3dc522881d013a)))) (q (q (q (w 0x255435280570a9e 0x944b282ad00de 0x1be184836710de 0x25ca04ec78f1329) (w 0x8fc4bf406f80de 0xcf436a86310c6a 0x57432180d108f6 0x51c6278ae90d86)) (q (w 0xab44cd869f133a 0x70c280812d1252 0x1bc458857510de 0xc240128965078a) (w 0x2a944de87c11052 0x276c02187ab1376 0x22c42ba886f1312 0x944a1896500de))) (q (q (w 0x19f454382608087 0x1d2c3c680f50fe6 0x1c7c3e080c70286 0x1ba408c8acb102a) (w 0x267451a80550d86 0xab4115822701ba 0x1404096898f1252 0x22c42ba886f0386)) (q (w 0x1a7c2e9894300de 0x944b280431336 0xcf401440438612 0x24a44ce82ef02ba) (w 0x1dac0f983c90d3e 0x25944c78575164a 0x2c943b580f5004a 0x26dc0b7857f14aa))))) (q (q (q (q (w 0x1d3c4dd84d70f9a 0x263c390871f0e46 0x21bc0e18501025a 0x276c4c488b10aea) (w 0x94037899b12ca 0x1b04448402992fe 0x22c42ba886f0a02 0x94037899b12ca)) (q (w 0x77414082c68143 0x17c147884b0422 0x6407a814300aa 0x19c405089c50ed6) (w 0x26dc2bf8a5509c2 0x70c280812d131e 0x254458857510de 0x25944ed8989055a))) (q (q (w 0x25fc012806f1336 0xa602180070052 0x57458f833d084d 0x17e34f86c31066) (w 0x20a45658b25133a 0x26ec55289bd0f82 0x1c4bf80290f56 0x70c280812d1252)) (q (w 0x2624458857510de 0x10c4cd896513b6 0x78a014c02500de 0x1a7c014895501f2) (w 0x140409689db1336 0x1bc458857510de 0x372014c02512ca 0xab4014822701da)))) (q (q (q (w 0xa64b983090086 0x6fa021c82118b1 0x2f3408e845f0ea6 0x37c3e4818f09be) (w 0x205440e89bb09ae 0x250c4948555112e 0x26742b98a350862 0x532037c02512ca)) (q (w 0x1bc44880a1822e 0x1392051c02903aa 0x2b9426a818b069e 0x2332056c1610952) (w 0x121434180ad0a82 0x12a40b0884b01ce 0x45c05180150102 0x75421889430d3e))) (q (q (w 0x1b0c01289650ae6 0xa40378891133a 0x28c29280908147 0x940ea806f1122) (w 0x76c05040918052 0x37c08e81be8143 0x1f042a983c509ae 0xfd4549811915d2)) (q (w 0x15d424281c518b2 0x28401840a38d86 0x2674051884b0102 0x244458806f1122) (w 0x259449489430862 0xc634f8029004a 0x26b2048c9d3139d 0x13d42a780d986b6))))))))) (q (q (q (q (q (q (q (q (w 0x15cc361809101bf 0x54a070c99d146a 0x2bc09a83e50736 0x255423d8007048a) (w 0x32340bc802109e6 0x25401480871122 0x2be0128965133a 0x2552071c52302ad)) (q (w 0x2bc0ed80e301be 0x15d44ce8a350d86 0xf9c04380e11162 0x2594014869f0062) (w 0x199c2e14031804a 0xc6018899a81bf 0x28d42b986c301b1 0x3662a784f5133a))) (q (q (w 0x274c070ca9b1121 0x15cc18880e592aa 0x944b2899d01b2 0x2672075c69f0052) (w 0x3b601289650ae6 0x36444880a112a9 0x259434f802900de 0x1ef406140a1804a)) (q (w 0x2624061c3c50c02 0x12144d88051045a 0x84c0d9884b02c6 0xd9c5778305009e) (w 0x3644488955022e 0x15434f802900de 0x259421880ed0142 0x64a076c943004a)))) (q (q (q (w 0xd3c04f83551396 0xb8401687af0602 0x45c03580751256 0x22444aa884b03b6) (w 0x267403780d90146 0x250c34f80291252 0x22c401289650862 0x212a016c0a101da)) (q (w 0x364048808301d6 0x1a7c014802512ca 0x392035c02d07ce 0x25944ce80d9191a) (w 0xf9c34f8029004a 0x1ae016806b1162 0x1a403e8cf51255 0x1e22034c1d5139e))) (q (q (w 0x315411d8b07093e 0xd641ab8a5709ae 0x22fc45b8815103a 0x15d42aa8021112e) (w 0x38436185a9047a 0x25fc4c789290bf6 0x255403488b1000e 0x28d401484f309ea)) (q (w 0x1be0128965133a 0x1164328826b0f5d 0xd641ab84d7189e 0x8444b88bf102a) (w 0xa403488b10aea 0x3844c4802512ca 0x25544ce8a3500de 0xb403584f309ea))))) (q (q (q (q (w 0xc401289650052 0xf2c0a6402d9336 0x1ae00a814c8063 0x58407386830159) (w 0x53400a80810952 0x15544aa8891022e 0xa40ea85410a9e 0x212c040803080fb)) (q (w 0x15cc102831112aa 0xab4028899d1122 0xd9c1828225043e 0x2594218802903aa) (w 0x2fa018c99b004a 0x4740cf8a210126 0x135c66182170706 0x17e438589bd1376))) (q (q (w 0x1f0c3e085530f1a 0x131c0938a8b0f9a 0x12140e28c5907ea 0x53402a80811096) (w 0x323444881db022e 0x1a7c4c789290d86 0xa400489550aea 0x25944c483c513b6)) (q (w 0xab401d899d004a 0x10c44cd80311162 0xb401289651286 0x3a437840318052) (w 0x24403e814d09ea 0xa4012896503aa 0x2bc0ed80b88077 0x7ac01d88b10182)))) (q (q (q (w 0x266c1568095051e 0xa401883e7010e 0xf143008a8a8063 0x262424280c28077) (w 0x13c109822d1096 0x2bbc14f830500a2 0x45c0a6805506ce 0x9bc15a404f83b6)) (q (w 0x205439b86d50472 0x84c04687bd0176 0x180402a83050e12 0x9ac00d81cc80ab) (w 0xd542d98ab9040e 0x1d1c00c81ed00aa 0x191c3c6873b0dde 0x15cc30089fb0c8a))) (q (q (w 0x212a00cc6c30d3e 0xd5404f8ab90086 0xb141a7837d0326 0x4cc00c89890f5e) (w 0x53402788b10262 0x22440ed81171536 0x154c2a7855512aa 0x263c49485410a8a)) (q (w 0x26742b98a35026e 0xc44a184311336 0x944b28029005a 0x6e30087bc8033) (w 0x1fb4135832104b5 0x19343d7849f0f12 0x84c00d8989037e 0x162c1aa8481060a)))))) (q (q (q (q (q (w 0x2ae4627811d1a4a 0x205440e84d70f92 0x1a7c36180190dae 0x267451a85731336) (w 0x10c44a1898f1252 0x66018802512ca 0x6e2a7855501c9 0x11fc2418789037d)) (q (w 0x168c0cd84db00de 0x212c1bd88b1098e 0x148c3658a9b00d2 0x2ae440e87c91252) (w 0x135c08e8a35189e 0xf9c00d86d7102a 0x15cc34f86c30052 0x10e0128965133a))) (q (q (w 0xebc570819903e9 0x10c4aa84f501de 0x26ec26b87a11572 0x6c36b88151036) (w 0x15cc4cd869f0d86 0x25944c78929133a 0xc40168029004a 0x212a00cc01907ce)) (q (w 0x255462c811700c6 0x22c441480090f92 0xe41aa83671572 0x266c19f889103b6) (w 0x6419a8029055a 0x26742b984311286 0x250a00dc02512ca 0x8da016c431009e)))) (q (q (q (w 0xa22018c2cf013e 0x10e2b9811903c2 0x135c05f819f1571 0x1f343e080430e16) (w 0x19424281c518b2 0xb445880311096 0x6340c98159011e 0x15142a98955022e)) (q (w 0x263c49485410a9e 0x1b0c2b984311286 0x9044e7404383b6 0xb4182837d0a4a) (w 0x76c4b2836702fa 0x4641b48288805b 0x67c05f404f8ae6 0x1f3402780710e16))) (q (q (w 0x71462c803b189a 0xc44258065090a 0x6340c98159011e 0x22c40048955022e) (w 0x15cc2188943005a 0x224402181db0d86 0x266c19c833d067e 0xcd44ce8a350036)) (q (w 0x944b280290032 0xb3c01a89b0805b 0x76c1b3830506fa 0x31341b48070806b) (w 0x19424281c50076 0x262201dc6c30ae6 0x16c430581cd1a82 0x18c4145865d041e))))) (q (q (q (q (w 0x2a143e480c70da6 0x20944138829137a 0x16cc03a84771572 0xdf46ac80d306aa) (w 0x212c1678031091a 0x255400784530076 0xb401a88b10012 0xcf444881db0086)) (q (w 0x1a7c361833f0672 0x28d42b9801b1336 0xcd40148929133a 0x259421889430032) (w 0x1f9c0aa4009804a 0x35a007c52319ea 0x20c24982cf0062 0x13d407781c51096))) (q (q (w 0xd4458800f12aa 0x25944c78929133a 0x76c0048335004a 0x644cd833f1122) (w 0x42c00b40098052 0x73c577806a801f 0x80c0074017822e 0x148c043809502a6)) (q (w 0x6e04d81548033 0x292004c00912e5 0xca012c07f00e6 0x15c431d40298a02) (w 0x1c433402d8ad6 0x344af403190be 0x252201dc00912da 0x10e004894b001a)))) (q (q (q (w 0x90c0bd836b0635 0x89c11582ad049a 0x22ac2b98254809f 0x20cc4b74055914e) (w 0x13c4b440658c46 0x1ae1aa823480d3 0x21a2037c30d0011 0x1d60378863009e)) (q (w 0xbfc026846f0ba1 0x8ac113821901ba 0x1bc43484d9055a 0x21c2026c07507ce) (w 0x3440ba407580de 0x15ec1ac8a6f02d6 0xbec429815d0562 0x21ac036889710a2))) (q (q (w 0x26f403782ad10e6 0x1f2440184d7100a 0x17f434c86bf101a 0x2194004804d0d62) (w 0x9dc0c8407d80de 0x1d410c807d09e6 0x218c02685d307ce 0x8f203ec06f0012)) (q (w 0x13cc011407f8b52 0x294c01786bf10c2 0x172c31881011036 0x874100828f004e) (w 0x4a4052807f10ce 0x1b0c19e821904da 0x17f434c82ad00ea 0x218c439804d0d62))))))) (q (q (q (q (q (q (w 0x1f4135806f0012 0x140c2f888648047 0x1a64011814f1006 0x1bc004804d0bfa) (w 0x1b62011c06f10e6 0x12042a983f30872 0x241858022804f 0xbe2bd8cc68047)) (q (w 0x144012821f0161 0x192a026c36715de 0x348a028cb11019e 0x2a0432540758aa6) (w 0xb8457b8ce9004a 0x217c04a851d1726 0x9203ec02300de 0x7ac5c9828f05c2))) (q (q (w 0x218404581bd0de2 0x254428855500fa 0x1bc004802310be 0x1bc43282fd055a) (w 0x25c31882ea804b 0x21a45b1865d0b52 0x1f5c627804f0c86 0x205440d847b09ae)) (q (w 0x225c2aa80210382 0x1abc435806d0d32 0x214c2bd82ad012a 0x244398865004a) (w 0x8c42f80070062 0xfdc028402180de 0x301c028c0a5021e 0x12940108851019a)))) (q (q (q (w 0x1bc011885f0a3a 0x864042882c8043 0x2ad464681c510a2 0x15ec01080cb0116) (w 0x25434c802510a6 0x21cc361802310be 0x8603788650012 0x147406680c100a1)) (q (w 0x2144431802310be 0x2142012c06f067e 0x218c010833f0626 0x18c403b405180de) (w 0x15ec03d821913fe 0x94430808b00a2 0xcd419f8851055a 0x218c43988650042))) (q (q (w 0x1bc438806f0012 0x9610c837c8043 0x2192028c2270dd1 0x6245b1407780de) (w 0x1ee004806f0432 0x1b5c43481451029 0x21440128335013a 0x8142b986c30376)) (q (w 0x32c43980ef0932 0x1a6403d800710c2 0x1dc27f886b00da 0xab4011885f012a) (w 0x24037802110e2 0x2540288872800f 0x1acc34c86bf1006 0x24003807709fe))))) (q (q (q (q (w 0x8c037885f0042 0x17c0268852804b 0x29b406388510a8a 0x1b42b986c3112e) (w 0x21c4156885f012a 0x8c00088610062 0x200c26b8805137a 0x1c35f880d0f92)) (q (w 0x1dc27f86b30d32 0x9443480210012 0x127c11d404d80de 0x31c17283390e02) (w 0x21cc2b986c3009a 0x9443485a903e2 0x26f452b84d70f92 0x200c4068031136a))) (q (q (w 0x435f8861100a 0x1b40118699000e 0x1bc43886b310d6 0x84004807709fe) (w 0xbb4003c0090616 0x1c176896c8043 0x1c00d81508047 0x9604082908037)) (q (w 0x76c0ef8575014d 0x2427f800704b2 0x1360ed80e28063 0x1e74028c2a90dad) (w 0x26f4028405f902a 0x153c004869913da 0x16e02d800680a3 0x2eb462c8063109d)))) (q (q (q (w 0xc08b8017116a 0xb44c1406f800e 0x9c403821d1346 0x7c2aa833f004a) (w 0x1c09b806d112a 0x295c4dd8805137a 0x1afc40687871006 0x251c1e280090d32)) (q (w 0x1ba00fc021131a 0xac4a3801f03b6 0x20343e480030962 0x841a386990d7e) (w 0x33b4004800718be 0x644cf80210012 0x14a00fc969000e 0x6fc10f83c11616))) (q (q (w 0xdf42a08545132a 0x1e444582ad081a 0x1f2444b80c70062 0x20144068299137a) (w 0x12c35f81ab06aa 0x1c09b806d0d32 0x15cc00484ff0d86 0x211a012c021127a)) (q (w 0x894188800f00c6 0x5c5bf81d51116 0xc12013c0070042 0xd54016c03903ae) (w 0x31643e084d7170e 0x1c0108081108e 0x5342b9800909fe 0x3234302807903b6)))))) (q (q (q (q (q (w 0x9415680271156 0x1c0108137127a 0x962b9800909fe 0x26f444b802d1101) (w 0x12c35f8355100a 0x232427f8699055a 0x9e0048007004a 0xc4400780631079)) (q (w 0x2dfc0ea8881044a 0x2a2007c007002e 0x1c9c4de81a30156 0x20ac41285530a8a) (w 0x16cc5c3807104d6 0x5640e2802d06aa 0x12a417080e7107a 0x4dc03680150102))) (q (q (w 0x9c5bb82ad127e 0x323444081170042 0x13fc2b9800f1142 0x1c00480251192) (w 0x220408b81db029a 0x232400788a1191a 0x2427f8007004a 0xd1c00180190ae6)) (q (w 0x1c00f80090042 0x17c400c8944801f 0xc27f86bf1006 0x1c007898b04a6) (w 0x2401083470d32 0x86c016400f803e 0x3164158884106aa 0x221400b88a5175a)))) (q (q (q (w 0x20344de87c9112e 0xe842fe86bf100a 0x241a38699126e 0x256c010895f003e) (w 0x25a00bc00f000e 0x6ec452855514f2 0x13400d89cf110a 0x5c1f38523010e)) (q (w 0x1c09b806d12b6 0x3c4af8961003e 0x3e00789670042 0x17a00bc0b312b1) (w 0xcfc3784019828a 0x7ac3be88950037 0x87c078828f051a 0x2cd406a824d055a))) (q (q (w 0x15c00180870bea 0x256400b84f90002 0x1c0048021001e 0x32c43f78260802f) (w 0x34941d1804507de 0x1eac3e18825135a 0x13fc2b9800100a2 0x253c5a380b50212)) (q (w 0x2401083470046 0x7e00b86c3001e 0x26f444b802d1105 0x12c35f8355100a) (w 0xab40078021068e 0x2400384ff0d32 0x3c46ae4023802e 0x87c01185f7129a))))) (q (q (q (q (w 0x24d40438095049a 0x1c46482ad001e 0x8e00f80170012 0x1264000854f0031) (w 0x1a6427f85730046 0x7c00b86c30012 0x3c0d880070006 0x16c1528884802f)) (q (w 0x252449b85250bfa 0x5c4d2802112be 0xd200cc009001e 0x29b44528885066a) (w 0x4dc0368197054a 0x44003800312d2 0x3f400d40038012 0x87c0f5828d110a))) (q (q (w 0xab4126828f01e2 0xc2fa85f712ba 0x26940088019010e 0x3c4a48009000e) (w 0x6c4010801712be 0x9d46444003801e 0x254033828f0a6e 0x54c0aa89cf055a)) (q (w 0x2c21b400f810e 0x3e060800e8017 0x8400781a904cd 0xda008c003000e) (w 0x4464a8015016e 0xc0038021001e 0x7ac487896a8023 0x8941268247043a)))) (q (q (q (w 0x76c0a680e9095e 0x13ec3474017855a 0x33c01f8c630b5e 0x52412582e1095a) (w 0x59c00b85b3002a 0x25d415283c7110e 0x1484021800d1272 0x201426c80070a3e)) (q (w 0x1a6400884f30d7e 0x240108003187a 0x1c290800e8023 0x147c005400f8006) (w 0xec00682a68017 0x1c004800f0016 0x4400184d90042 0x14001c0090616))) (q (q (w 0x1e00183a6800b 0x200c26b845d00a5 0x48c2a08545037e 0x20cc0638851034a) (w 0x15cc025815b02e2 0x26f4349886b0d86 0x1f2440184d7100a 0x312004c003101a)) (q (w 0xc127400b85ba 0x2e001800a801b 0x1cd40df85fd01fd 0x5c403280750a8a) (w 0x20cc06385a10082 0x26f428186930ae6 0x1f2440184d7100a 0x36a007c6c3101a)))))))) (q (q (q (q (q (w 0xc09c8555069a 0xc1a482b28023 0x5e00182f8802b 0xbda00cc0030645) (w 0xc179401b8006 0x860018122803f 0x492011c0030221 0xc1a140258006)) (q (w 0xb6001850c804f 0xb6a018c00305b1 0xc29f40358006 0xe600180c8806f) (w 0x165201dc0030b21 0xc250403f8006 0x10e00183fe8083 0x172022c0030c6d))) (q (q (w 0xc01e404b8006 0x1360018654807b 0x9c2028c0030b1d 0xc35440538006) (w 0x16e001812e80af 0x11a02ec0030205 0xc04440478006 0x18e001810c80bf)) (q (w 0xd32032c0030751 0xc08f40678006 0x1d600181fc80df 0x26203bc00303ed) (w 0xc0a540798006 0xe00182a280f7 0x6a037c06f0149 0x57c3ae407d80ce)))) (q (q (q (w 0x1b242c0854b0936 0xce285803280ff 0x138a040c3550031 0x292041c35f0cbe) (w 0x21601680510082 0x5a020c0410419 0x5e016802500ea 0x1c01a80410029)) (q (w 0x10603a801e802b 0x1ce03982210179 0xc403c807b0109 0x2260028861010f) (w 0x9605280250081 0x9a2020c08712ad 0x6c01a807700e6 0x3403a80a50042))) (q (q (w 0x6e0168067009a 0x1dc03a81290149 0x180c023403580f2 0xd40088053009b) (w 0x25444a6857b00f2 0x1944514011800e 0x22402080870022 0xb4010807c8023)) (q (w 0x9602880248083 0x4600880871295 0x14601882190601 0x44029c005061e) (w 0x1f0c2da86f88023 0x65a039c5a11386 0xbfc113805b16c6 0xc4032821910a6))))) (q (q (q (w 0x16e003800500da 0x7c031c06300dd 0x1be0338079006a 0x1c45480451165) (w 0xe4c1a0819480ef 0x1b0c36986d706b2 0x26f44618c2b1776 0x1f0c444898113da)) (q (w 0x70c2bd82cd0ac6 0x11c037813d00ee 0x16c34b84b10d5e 0x440328033000e) (w 0x221c02b80468067 0xd400f897500c6 0xcc4b5807900f6 0x14c00380110d5e))) (w 0x23 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,66527433515093),(1,15301640216),(2,153),(3,229),(4,2311185877560244449931100130526722029945744990633684647960),(5,134154714120339),(6,14295531677),(7,62642445476905407679184363877778653216),(8,1040505),(9,7010555472814518886440),(10,9002857887516088049705),(11,117109934825512),(12,190),(13,117111478525992),(14,13872496543862459400265),(15,12617810068),(16,14295474325),(17,14295408787),(18,117110605922344),(19,1423171021246398492),(20,5973401625),(21,11073994836),(22,2007253),(23,14093884489946422960159),(24,179),(26,1351720),(27,16376103076),(28,1548462),(29,983070),(30,3910984495092619116572),(31,1026939476592099475),(32,14295646365),(33,118211795820677),(34,37783396506503287298236489),(35,991304),(36,7969961830872345886852),(37,1998996),(38,8121032805),(39,15503908904),(40,1245208),(42,8377026393748302729038500997693470),(44,4095654600562530680862),(46,1753212),(47,1745053),(48,106390158162085375241347101),(49,10537312390),(51,1548445),(52,127002049429544),(53,63474511053438583110928897083093385247),(54,548888),(56,2576175540340474259280834415018016),(57,1393962651979157206299023956523401826900639764),(58,11074052136),(60,1105960),(61,1548328),(63,15385156564659925671965),(64,63),(65,2576106208444534865831480120311828),(66,117110606282886),(67,1744936),(82,9798992004),(96,13489987624),(111,20771540433842114880613154476613959702),(121,702645112807268373),(130,4353868498393769435161),(138,3579091736499086163988),(211,14228095063),(243,240188780772721991279255486486),(266,11879702568),(274,11208286248),(275,15503515688),(285,34897343597550057887119129673395410492580658888748),(298,1022608292601811323062724517928),(310,12751790120),(342,1450024),(409,9039760383413524357277),(535,292183169080179185646930468886),(558,14093884498194371043399),(611,2576175539736011340464121482543136),(619,3383679),(808,4095636594410358423596),(878,116554742833177),(885,103365905481887),(915,3547423),(924,3547433),(946,11695713173775615361090),(1121,314471832406347149468475039769),(1124,38388007003775089955758153),(1132,8412616104406569263134),(1239,3833689889643356141197864492261408),(1240,1523889),(1243,12618009843414641926169),(1245,3383639),(1250,309521885785522518650746675232),(1270,3416405),(1279,314474552895283167754157989920),(1323,3383655),(1388,106390084249006641569308697),(1397,106390084249006641368006681),(1452,15503605895),(1471,1360031),(1484,102762974748767778006278212),(1486,2251609936497299083896645445173292),(1545,604183655912936430039030988932),(1551,2576175539736011340464119670374431),(1566,15436030071),(1574,2576168112700718175857000131002400),(1576,109957673066521),(1590,5829873742162616893465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755307 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0xc402480230095 0x1b74628802d0086 0x21bc4b2897309e6 0x2622011c0050022) (w 0x135c19d823b009e 0x1cc448807f14ae 0x1f0c3e08c1f0c6a 0x153c4ff80e900c6)) (q (w 0x255400f89c515d6 0xd40e1857b00f6 0x24a401d8079010e 0x1b0c002886f131e) (w 0x25cc4cd897f0d36 0x19243b2401f800e 0x9e01e8027005e 0xc74041813b0341))) (q (q (w 0xce2bd81c306ae 0x16d42db81410471 0x2e640418293052e 0xf40138359005e) (w 0x1c9c4f684d70066 0x1f343e187c10e72 0x27fc5758c1f0c6a 0x5dc02f89550a9e)) (q (w 0x271434d898f1252 0x1443781c30af6 0x9e00386c312fe 0x2d6400c806b1311) (w 0x230a00cc0311252 0x6404289550102 0xcd41a0833b09ae 0x15540308c1f0f82)))) (q (q (q (w 0x15ec4e280271122 0x7c01d80310386 0x266c361869b0046 0x21bc4b2897312fe) (w 0x6600380050022 0x13fc35b800f0039 0x6426c805c801f 0xc641a08b9c803f)) (q (w 0x27140388c4d03ce 0x71c2aa842f01be 0x1a6c36185730d6e 0x9e3468c128047) (w 0x232430180090039 0x21bc00184ff008e 0xb400286b700da 0xf9c0234009800e))) (q (q (w 0x15544d78024805f 0x224434d80c1038e 0x2400d802f12fe 0x1d4013401b800e) (w 0xb400680210082 0x21f4007400d800e 0x26da007c0071112 0x135c02a865108ba)) (q (w 0xa6418c83411376 0x1c42638c4d0f82 0x1adc007855515b2 0x1a4c01486c30ae6) (w 0x3e02380191192 0x2dfc00781c318d9 0xc400b80a5044a 0x2941aa826c801f))))) (q (q (q (q (w 0x71c2aa801700e2 0x3400788910062 0xa400d8527007e 0x15cc35b84d90012) (w 0x1c00f8019000a 0x6400f8009061e 0xc641a08058801b 0x131c6268071025a)) (q (w 0x22440e385550046 0x263c4bf869b00be 0x24014800d1252 0x15cc35b801f0d86) (w 0x62004c0070032 0x2006c009034e 0x21bc0018861009a 0x452001c007000a))) (q (q (w 0xd9c46c400f838e 0x89c000810505fe 0x1c0188979129a 0x253c12a88028037) (w 0x1adc00d8045003a 0x11c18788c90ae6 0x3cc007401b805e 0xccc00a400f9122)) (q (w 0x1bac15689b1058a 0xd9c007806703a2 0x6c4aa81051162 0x2400680030052) (w 0x1400c85730d6e 0x1600280508007 0xe001801112e5 0x89410a83650025)))) (q (q (w 0xdc00580a50072 0x2564015802d002e 0x267a004c0030062 0x40348c3d008a) (w 0x260c4ce80470c06 0x25dc00380030012 0xc3c4ce40018006 0x18001000a)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h28 h75 h81 h91 h96 h120 h123 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u120 (R u96 Z3299 96) 120) 128)
  have u126 := (R u128 (R u120 (R u96 Z3305 96) 120) 128)
  have u124 := (R u128 (R u120 (R u96 Z3308 96) 120) 128)
  have u112 := (R u128 (R u120 (R u96 Z3310 96) 120) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755307 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R u1 Z6 1),(R u1 Z6 1)⟩,Z925,Z1848,Z2657⟩,⟨⟨Z184,Z3949,Z184,Z184⟩,(R u85 Z1108 85),Z2022,(R u121 Z2933 121)⟩,⟨⟨Z480,Z4044,Z480,Z480⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2230,Z3341⟩,⟨⟨Z694,(R Z4146 u126 126),Z694,Z694⟩,(R u37 (R u1 Z1666 1) 37),Z2398,Z3653⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3880,(R u65 Z62 65),(R u65 Z62 65)⟩,Z968,(R u101 Z1892 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z288,Z3969,Z288,Z288⟩,(R u85 Z1166 85),(R u57 Z2080 57),(R u57 Z2954 57)⟩,⟨⟨Z503,Z4090,Z503,Z503⟩,(R u21 Z1461 21),Z2258,Z3433⟩,⟨Z747,Z1734,(R Z2458 u64 64),Z3710⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3908,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1021,(R u101 Z1932 101),(R Z2804 u126 126)⟩,⟨⟨Z376,Z3995,Z376,Z376⟩,Z1220,Z2145,Z3105⟩,⟨⟨(R u28 Z579 28),Z4109,(R u28 Z579 28),(R u28 Z579 28)⟩,Z1520,Z2329,Z3524⟩,⟨Z781,Z1770,Z2573,Z3758⟩⟩,⟨⟨⟨Z156,Z3929,Z156,Z156⟩,(R u85 Z1064 85),(R u37 Z1971 37),(R u57 Z2915 57)⟩,⟨⟨(R u65 Z437 65),(R Z4025 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 (R u91 Z1277 91) 121),Z2193,(R Z3233 u64 64)⟩,⟨⟨Z645,Z4127,Z645,Z645⟩,(R u96 (R u91 Z1580 91) 96),(R (R Z2376 u112 112) u126 126),Z3599⟩,⟨(R Z825 u112 112),Z1813,Z2616,Z3787⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3861,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z929,Z1859,Z2667⟩,⟨⟨Z188,Z3953,Z188,Z188⟩,(R u85 Z1112 85),(R Z2035 u56 56),(R u121 Z2942 121)⟩,⟨⟨Z488,(R Z4049 u127 127),Z488,Z488⟩,(R u28 Z1408 28),Z2234,Z3390⟩,⟨⟨Z718,(R Z4151 u124 124),Z718,Z718⟩,(R u101 (R u65 Z1692 65) 101),Z2408,Z3661⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R u65 Z66 65),(R u65 Z66 65)⟩,Z972,(R u101 Z1898 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z308,Z3973,Z308,Z308⟩,(R u85 Z1171 85),(R u121 Z2100 121),(R u121 Z2981 121)⟩,⟨⟨Z516,(R Z4097 u124 124),Z516,Z516⟩,(R u85 Z1482 85),(R (R Z2275 u112 112) u124 124),Z3470⟩,⟨Z759,Z1751,(R u57 Z2490 57),Z3716⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3913,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1036 u92 92),(R u101 Z1937 101),Z2826⟩,⟨⟨Z386,Z4003,Z386,Z386⟩,(R u96 Z1225 96),Z2160,(R u57 Z3117 57)⟩,⟨⟨Z606,Z4114,Z606,Z606⟩,Z1532,Z2335,Z3546⟩,⟨Z792,Z1782,Z2589,Z3762⟩⟩,⟨⟨⟨Z162,Z3933,Z162,Z162⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1986 101),(R u57 Z2920 57)⟩,⟨⟨Z459,Z4029,Z459,Z459⟩,(R u28 Z1300 28),(R Z2217 u123 123),Z3317⟩,⟨⟨Z651,(R Z4132 u127 127),Z651,Z651⟩,(R u96 Z1587 96),Z2382,Z3611⟩,⟨(R u21 (R u1 Z849 1) 21),Z1819,Z2639,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z934 u81 81),Z1868,(R u120 Z2679 120)⟩,⟨⟨Z258,(R Z3958 u124 124),Z258,Z258⟩,(R u21 Z1131 21),(R u120 Z2053 120),Z2946⟩,⟨⟨Z495,Z4082,Z495,Z495⟩,(R (R u28 (R Z1415 u27 27) 28) u32 32),Z2238,Z3415⟩,⟨⟨Z722,(R Z4157 u124 124),Z722,Z722⟩,Z1712,(R (R Z2431 u112 112) u127 127),Z3668⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3897,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u91 Z982 91),(R u37 Z1907 37),Z2753⟩,⟨⟨Z332,(R Z3978 u124 124),Z332,Z332⟩,Z1194,Z2117,(R u57 Z3001 57)⟩,⟨⟨Z525,(R Z4101 u127 127),Z525,Z525⟩,(R u85 Z1493 85),(R u101 Z2307 101),Z3501⟩,⟨(R Z772 u75 75),Z1755,Z2541,Z3722⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3918,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1041 u92 92),(R u101 Z1941 101),(R u120 Z2838 120)⟩,⟨⟨Z402,(R Z4013 u126 126),Z402,Z402⟩,Z1235,Z2166,Z3166⟩,⟨⟨(R (R Z614 u75 75) u92 92),Z4118,(R (R Z614 u75 75) u92 92),(R (R Z614 u75 75) u92 92)⟩,Z1543,Z2342,Z3566⟩,⟨(R u96 Z806 96),Z1796,Z2593,Z3773⟩⟩,⟨⟨⟨Z176,(R Z3938 u126 126),Z176,Z176⟩,(R u21 Z1081 21),(R u101 Z1997 101),(R u57 Z2924 57)⟩,⟨⟨Z471,Z4036,Z471,Z471⟩,Z1334,(R (R Z2222 u75 75) u123 123),Z3322⟩,⟨⟨(R Z668 u69 69),(R Z4136 u112 112),(R Z668 u69 69),(R Z668 u69 69)⟩,(R u128 (R u96 Z1636 96) 128),Z2387,Z3632⟩,⟨Z901,Z1830,(R Z2645 u123 123),Z3823⟩⟩⟩,⟨⟨⟨⟨Z35,Z3875,Z35,Z35⟩,Z946,(R u37 (R Z1888 u5 5) 37),(R u120 Z2686 120)⟩,⟨⟨(R Z270 u5 5),Z3963,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1144 21),(R u57 Z2067 57),(R u57 Z2950 57)⟩,⟨⟨Z499,(R Z4086 u112 112),Z499,Z499⟩,(R u21 Z1449 21),Z2242,Z3422⟩,⟨⟨Z730,(R Z4161 u127 127),Z730,Z730⟩,Z1727,Z2439,Z3696⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3904,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1012,(R u37 Z1911 37),(R Z2776 u56 56)⟩,⟨⟨(R Z352 u69 69),Z3983,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u96 Z1216 96),Z2140,(R u57 Z3013 57)⟩,⟨⟨Z566,(R Z4105 u112 112),Z566,Z566⟩,Z1507,(R u101 Z2316 101),Z3515⟩,⟨(R Z776 u75 75),Z1761,Z2562,Z3739⟩⟩,⟨⟨⟨Z148,Z3923,Z148,Z148⟩,(R u21 Z1050 21),(R u37 Z1961 37),(R u120 Z2901 120)⟩,⟨⟨Z406,Z4021,Z406,Z406⟩,(R u121 (R u91 Z1265 91) 121),Z2170,(R Z3182 u64 64)⟩,⟨⟨Z618,(R Z4123 u127 127),Z618,Z618⟩,Z1573,Z2348,Z3586⟩,⟨Z814,Z1801,Z2604,Z3780⟩⟩,⟨⟨⟨Z180,Z3943,Z180,Z180⟩,(R u85 Z1103 85),Z2009,(R u57 Z2928 57)⟩,⟨⟨Z475,Z4040,Z475,Z475⟩,(R Z1338 u92 92),Z2226,Z3331⟩,⟨⟨Z674,Z4141,Z674,Z674⟩,(R u96 Z1646 96),Z2391,Z3644⟩,⟨Z921,Z1843,Z2650,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3858,(R u1 Z9 1),(R u1 Z9 1)⟩,Z926,Z1849,Z2661⟩,⟨⟨Z185,Z3950,Z185,Z185⟩,(R u85 Z1109 85),Z2026,(R u121 Z2934 121)⟩,⟨⟨Z481,Z4045,Z481,Z481⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2231,Z3355⟩,⟨⟨Z697,(R Z4147 u127 127),Z697,Z697⟩,(R u37 (R u1 Z1672 1) 37),Z2399,Z3654⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,(R u65 Z63 65),(R u65 Z63 65)⟩,Z969,(R u101 Z1894 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z290,Z3970,Z290,Z290⟩,(R u85 Z1167 85),Z2086,(R u57 Z2955 57)⟩,⟨⟨Z504,Z4092,Z504,Z504⟩,Z1470,Z2264,Z3439⟩,⟨Z748,Z1735,(R Z2459 u64 64),Z3712⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3909 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1025,(R u101 Z1933 101),Z2806⟩,⟨⟨Z377,Z3997,Z377,Z377⟩,(R u96 Z1222 96),Z2154,(R u57 Z3106 57)⟩,⟨⟨Z587,(R Z4111 u124 124),Z587,Z587⟩,(R Z1521 u32 32),Z2330,Z3525⟩,⟨Z784,Z1771,Z2577,Z3759⟩⟩,⟨⟨⟨Z159,Z3930,Z159,Z159⟩,(R u85 Z1066 85),(R u37 Z1974 37),(R u57 Z2916 57)⟩,⟨⟨(R u65 Z440 65),Z4026,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1288,Z2194,(R Z3234 u64 64)⟩,⟨⟨Z647,Z4128,Z647,Z647⟩,(R u96 Z1582 96),(R (R Z2378 u112 112) u126 126),Z3603⟩,⟨(R u21 (R u1 Z836 1) 21),Z1814,Z2618,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3862,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z930 u81 81),Z1865,(R u120 Z2674 120)⟩,⟨⟨Z189,Z3954,Z189,Z189⟩,Z1128,(R u120 Z2043 120),(R u121 Z2943 121)⟩,⟨⟨Z489,Z4079,Z489,Z489⟩,(R u28 Z1409 28),Z2235,Z3399⟩,⟨⟨Z719,(R Z4152 u126 126),Z719,Z719⟩,(R u101 (R u65 Z1698 65) 101),Z2421,Z3663⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u91 Z979 91),(R u101 Z1901 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z309,Z3974,Z309,Z309⟩,Z1180,(R u121 Z2102 121),(R u121 Z2982 121)⟩,⟨⟨Z517,(R Z4098 u124 124),Z517,Z517⟩,(R u85 Z1487 85),Z2276,Z3471⟩,⟨Z760,Z1752,Z2511,Z3718⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3915 u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1037 u92 92),(R u101 Z1938 101),(R Z2827 u56 56)⟩,⟨⟨Z397,Z4005,Z397,Z397⟩,(R u120 (R u96 Z1226 96) 120),Z2163,(R u57 Z3118 57)⟩,⟨⟨Z609,(R Z4115 u112 112),Z609,Z609⟩,(R u96 Z1537 96),Z2336,Z3560⟩,⟨Z795,Z1785,Z2590,Z3763⟩⟩,⟨⟨⟨Z172,Z3934,Z172,Z172⟩,Z1076,(R u101 Z1988 101),(R u57 Z2921 57)⟩,⟨⟨Z463,(R Z4031 u124 124),Z463,Z463⟩,(R u28 Z1302 28),(R (R Z2219 u75 75) u123 123),Z3318⟩,⟨⟨Z656,(R Z4133 u112 112),Z656,Z656⟩,(R u91 Z1596 91),Z2383,Z3612⟩,⟨Z883,Z1821,(R Z2641 u123 123),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,Z936,Z1869,(R u120 Z2680 120)⟩,⟨⟨Z259,(R Z3959 u126 126),Z259,Z259⟩,(R u21 Z1133 21),(R u120 Z2056 120),(R u57 Z2947 57)⟩,⟨⟨Z496,Z4083,Z496,Z496⟩,(R (R u28 (R Z1416 u27 27) 28) u32 32),Z2239,Z3417⟩,⟨⟨Z723,(R Z4158 u126 126),Z723,Z723⟩,Z1723,(R (R Z2432 u112 112) u127 127),Z3670⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3898,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z985 u81 81),(R u37 Z1908 37),Z2770⟩,⟨⟨Z334,(R Z3979 u126 126),Z334,Z334⟩,(R (R Z1204 u32 32) u56 56),Z2135,(R u57 Z3002 57)⟩,⟨⟨Z530,(R Z4102 u127 127),Z530,Z530⟩,Z1496,(R u101 Z2310 101),Z3505⟩,⟨(R Z773 u75 75),Z1757,Z2547,Z3733⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3919,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1044 21),Z1958,(R u120 Z2839 120)⟩,⟨⟨Z403,(R Z4015 u127 127),Z403,Z403⟩,(R u57 Z1242 57),Z2167,(R Z3179 u64 64)⟩,⟨⟨(R (R Z615 u75 75) u92 92),Z4119,(R (R Z615 u75 75) u92 92),(R (R Z615 u75 75) u92 92)⟩,(R Z1551 u126 126),Z2343,Z3569⟩,⟨Z808,Z1797,Z2594,Z3774⟩⟩,⟨⟨⟨Z177,(R Z3939 u127 127),Z177,Z177⟩,(R u21 Z1083 21),(R u101 Z1998 101),(R u57 Z2925 57)⟩,⟨⟨Z472,Z4037,Z472,Z472⟩,(R Z1335 u92 92),Z2223,Z3325⟩,⟨⟨(R Z669 u69 69),(R (R Z4138 u112 112) u124 124),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u96 Z1640 96),Z2388,Z3635⟩,⟨Z903,Z1839,(R Z2646 u123 123),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3876,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z957 u27 27),(R u101 Z1889 101),Z2689⟩,⟨⟨Z284,Z3964,Z284,Z284⟩,Z1154,(R u57 Z2070 57),(R u57 Z2951 57)⟩,⟨⟨Z500,Z4087,Z500,Z500⟩,(R u21 Z1452 21),Z2243,Z3424⟩,⟨⟨Z736,(R (R Z4165 u124 124) u126 126),Z736,Z736⟩,Z1728,Z2444,Z3703⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3905,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1016,(R u37 Z1912 37),(R Z2777 u56 56)⟩,⟨⟨Z353,Z3989,Z353,Z353⟩,(R u120 (R u96 Z1217 96) 120),Z2141,(R u28 Z3061 28)⟩,⟨⟨(R u28 Z568 28),Z4106,(R u28 Z568 28),(R u28 Z568 28)⟩,Z1510,(R u101 Z2317 101),Z3517⟩,⟨Z777,Z1762,Z2563,Z3746⟩⟩,⟨⟨⟨Z150,Z3926,Z150,Z150⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1962 37),(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨(R u1 Z408 1),Z4022,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1268 121),Z2174,Z3183⟩,⟨⟨Z619,(R Z4124 u112 112),Z619,Z619⟩,(R (R Z1574 u27 27) u32 32),Z2353,Z3587⟩,⟨(R u96 Z815 96),Z1808,Z2606,Z3782⟩⟩,⟨⟨⟨Z181,Z3944,Z181,Z181⟩,(R u85 Z1104 85),Z2011,(R u57 Z2929 57)⟩,⟨⟨Z477,(R Z4041 u112 112),Z477,Z477⟩,Z1339,Z2227,Z3333⟩,⟨⟨Z683,Z4142,Z683,Z683⟩,(R u128 (R u96 Z1648 96) 128),Z2392,Z3645⟩,⟨Z922,Z1844,Z2651,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3859,(R u1 Z10 1),(R u1 Z10 1)⟩,Z927,Z1851,Z2662⟩,⟨⟨Z186,Z3951,Z186,Z186⟩,(R u85 Z1110 85),Z2029,(R u121 Z2939 121)⟩,⟨⟨Z484,(R Z4047 u124 124),Z484,Z484⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2232,Z3372⟩,⟨⟨Z698,Z4148,Z698,Z698⟩,(R u37 (R u1 Z1677 1) 37),Z2401,Z3656⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3882,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u91 Z970 91),(R u101 Z1895 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z296 u69 69),Z3971,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1169 85),(R u121 Z2093 121),(R u57 Z2956 57)⟩,⟨⟨Z505,Z4093,Z505,Z505⟩,(R u85 Z1475 85),(R (R Z2270 u112 112) u124 124),Z3458⟩,⟨Z749,Z1749,(R Z2460 u64 64),Z3713⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3910,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1027,(R u101 Z1934 101),Z2823⟩,⟨⟨Z378,(R Z3999 u112 112),Z378,Z378⟩,(R u120 (R u96 Z1223 96) 120),Z2157,(R u57 Z3111 57)⟩,⟨⟨Z602,(R Z4112 u126 126),Z602,Z602⟩,(R u96 Z1527 96),Z2332,Z3543⟩,⟨Z786,Z1773,Z2583,Z3760⟩⟩,⟨⟨⟨Z160,(R Z3931 u112 112),Z160,Z160⟩,(R u85 Z1068 85),Z1983,(R u57 Z2917 57)⟩,⟨⟨(R u65 Z441 65),Z4027,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u28 Z1289 28),Z2195,(R Z3235 u64 64)⟩,⟨⟨Z648,(R Z4130 u124 124),Z648,Z648⟩,(R u96 (R u91 Z1584 91) 96),(R (R Z2379 u112 112) u126 126),Z3604⟩,⟨(R u21 (R u1 Z842 1) 21),Z1817,Z2620,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z932 u81 81),Z1866,Z2676⟩,⟨⟨Z190,Z3955,Z190,Z190⟩,Z1129,(R u120 Z2047 120),(R u121 Z2944 121)⟩,⟨⟨Z491,Z4080,Z491,Z491⟩,(R u28 Z1410 28),Z2236,Z3401⟩,⟨⟨Z720,(R Z4153 u127 127),Z720,Z720⟩,(R u101 (R u65 Z1703 65) 101),Z2426,Z3665⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3895,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u91 Z980 91),(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z326 u5 5),Z3975,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1182,(R u121 Z2106 121),(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z519,(R Z4099 u126 126),Z519,Z519⟩,(R u85 Z1488 85),Z2299,Z3475⟩,⟨Z765,Z1753,(R u121 Z2516 121),Z3719⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3916 u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1039 u92 92),(R u101 Z1939 101),(R Z2829 u56 56)⟩,⟨⟨Z400,Z4006,Z400,Z400⟩,(R u120 Z1227 120),Z2164,(R u121 Z3150 121)⟩,⟨⟨(R (R Z612 u75 75) u92 92),Z4116,(R (R Z612 u75 75) u92 92),(R (R Z612 u75 75) u92 92)⟩,(R u96 Z1538 96),Z2340,Z3561⟩,⟨(R Z798 u32 32),Z1787,Z2591,Z3764⟩⟩,⟨⟨⟨Z174,Z3935,Z174,Z174⟩,(R u21 Z1078 21),(R u101 Z1995 101),(R u57 Z2922 57)⟩,⟨⟨Z466,(R Z4032 u126 126),Z466,Z466⟩,Z1305,(R (R Z2220 u75 75) u123 123),Z3319⟩,⟨⟨Z657,(R Z4134 u112 112),Z657,Z657⟩,(R u96 Z1634 96),Z2385,Z3613⟩,⟨Z897,Z1822,(R Z2642 u123 123),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,Z942,Z1870,Z2683⟩,⟨⟨Z261,(R Z3960 u127 127),Z261,Z261⟩,(R u21 Z1140 21),(R Z2059 u112 112),(R u57 Z2948 57)⟩,⟨⟨Z497,Z4084,Z497,Z497⟩,(R (R u28 (R Z1419 u27 27) 28) u32 32),Z2240,Z3418⟩,⟨⟨Z724,(R Z4159 u126 126),Z724,Z724⟩,Z1724,(R (R Z2433 u112 112) u127 127),Z3680⟩⟩,⟨⟨⟨Z88,Z3900,Z88,Z88⟩,Z989,(R u37 Z1909 37),Z2771⟩,⟨⟨Z335,(R Z3980 u127 127),Z335,Z335⟩,(R (R Z1206 u32 32) u56 56),Z2138,(R u57 Z3010 57)⟩,⟨⟨(R Z533 u27 27),Z4103,(R Z533 u27 27),(R Z533 u27 27)⟩,Z1500,(R u101 Z2311 101),Z3506⟩,⟨Z774,Z1758,Z2553,Z3735⟩⟩,⟨⟨⟨Z141,Z3920,Z141,Z141⟩,(R u21 Z1045 21),(R u37 Z1959 37),(R Z2858 u127 127)⟩,⟨⟨Z404,Z4017,Z404,Z404⟩,(R u57 Z1245 57),Z2168,(R Z3180 u64 64)⟩,⟨⟨(R (R Z616 u75 75) u92 92),(R Z4121 u124 124),(R (R Z616 u75 75) u92 92),(R (R Z616 u75 75) u92 92)⟩,Z1553,Z2345,Z3570⟩,⟨(R u96 Z809 96),Z1799,Z2600,Z3776⟩⟩,⟨⟨⟨Z178,Z3940,Z178,Z178⟩,(R u21 Z1084 21),(R u101 Z1999 101),(R u57 Z2926 57)⟩,⟨⟨Z473,Z4038,Z473,Z473⟩,(R Z1336 u92 92),Z2224,Z3327⟩,⟨⟨(R Z670 u69 69),(R (R Z4139 u112 112) u126 126),(R Z670 u69 69),(R Z670 u69 69)⟩,(R u128 (R u96 Z1641 96) 128),Z2389,Z3641⟩,⟨Z908,Z1840,Z2647,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3878,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z962 u27 27),(R u101 Z1890 101),(R u120 Z2692 120)⟩,⟨⟨Z285,Z3967,Z285,Z285⟩,(R u85 Z1156 85),(R u57 Z2074 57),(R u57 Z2952 57)⟩,⟨⟨Z501,Z4088,Z501,Z501⟩,(R u21 Z1455 21),Z2251,Z3430⟩,⟨⟨Z738,(R (R Z4166 u124 124) u127 127),Z738,Z738⟩,Z1729,(R Z2456 u64 64),Z3707⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3906,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1018,(R u37 Z1913 37),(R u120 Z2791 120)⟩,⟨⟨Z374,Z3990,Z374,Z374⟩,(R u120 Z1218 120),Z2142,(R u28 Z3072 28)⟩,⟨⟨Z570,Z4107,Z570,Z570⟩,Z1518,(R u101 Z2322 101),Z3519⟩,⟨Z778,Z1763,Z2565,Z3752⟩⟩,⟨⟨⟨Z151,Z3927,Z151,Z151⟩,(R u85 Z1060 85),(R u37 Z1969 37),(R u120 Z2908 120)⟩,⟨⟨(R u1 Z414 1),Z4023,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u121 Z1271 121),Z2191,(R Z3184 u64 64)⟩,⟨⟨Z621,Z4125,Z621,Z621⟩,(R (R Z1576 u27 27) u32 32),Z2362,Z3589⟩,⟨(R u96 Z817 96),Z1809,Z2613,Z3784⟩⟩,⟨⟨⟨Z182,Z3947,Z182,Z182⟩,(R u85 Z1105 85),Z2016,(R u121 Z2931 121)⟩,⟨⟨Z478,Z4042,Z478,Z478⟩,(R Z1340 u92 92),Z2228,Z3337⟩,⟨⟨Z688,Z4143,Z688,Z688⟩,(R u96 (R Z1653 u92 92) 96),Z2394,Z3651⟩,⟨Z923,Z1846,Z2655,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3860,(R u1 Z15 1),(R u1 Z15 1)⟩,Z928,Z1853,Z2663⟩,⟨⟨Z187,(R Z3952 u112 112),Z187,Z187⟩,(R u85 Z1111 85),(R Z2034 u56 56),(R u121 Z2941 121)⟩,⟨⟨Z486,(R Z4048 u126 126),Z486,Z486⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2233,Z3373⟩,⟨⟨Z714,Z4149,Z714,Z714⟩,(R u37 (R u1 Z1678 1) 37),Z2402,Z3658⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3883,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u91 Z971 91),(R u101 Z1896 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z298 u69 69),(R Z3972 u112 112),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1170 85),(R u121 Z2096 121),(R u121 Z2980 121)⟩,⟨⟨Z510,Z4094,Z510,Z510⟩,(R u85 Z1481 85),(R (R Z2274 u112 112) u124 124),Z3467⟩,⟨Z754,Z1750,(R Z2461 u64 64),Z3715⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3911,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1031,(R u101 Z1936 101),Z2824⟩,⟨⟨Z383,Z4001,Z383,Z383⟩,(R u120 Z1224 120),Z2158,(R u57 Z3112 57)⟩,⟨⟨Z604,(R Z4113 u127 127),Z604,Z604⟩,(R u96 Z1529 96),Z2333,Z3545⟩,⟨Z790,Z1774,Z2588,Z3761⟩⟩,⟨⟨⟨Z161,Z3932,Z161,Z161⟩,(R u85 Z1073 85),(R u101 Z1985 101),(R u57 Z2919 57)⟩,⟨⟨(R Z455 u75 75),Z4028,(R Z455 u75 75),(R Z455 u75 75)⟩,Z1294,Z2201,(R Z3236 u64 64)⟩,⟨⟨Z650,(R Z4131 u126 126),Z650,Z650⟩,(R u96 (R u91 Z1585 91) 96),(R (R Z2381 u112 112) u126 126),Z3608⟩,⟨(R u21 (R u1 Z847 1) 21),Z1818,Z2630,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3864,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z933 u81 81),Z1867,Z2677⟩,⟨⟨Z247,Z3956,Z247,Z247⟩,(R u21 Z1130 21),(R u120 Z2049 120),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z492,Z4081,Z492,Z492⟩,(R u28 Z1414 28),Z2237,Z3412⟩,⟨⟨Z721,(R Z4156 u124 124),Z721,Z721⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2429 u112 112) u127 127),Z3666⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3896,(R u65 Z69 65),(R u65 Z69 65)⟩,Z981,(R u37 Z1906 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z331,Z3976,Z331,Z331⟩,Z1188,(R u121 Z2109 121),(R u57 Z3000 57)⟩,⟨⟨Z521,(R Z4100 u126 126),Z521,Z521⟩,(R u85 Z1490 85),(R u101 Z2304 101),Z3496⟩,⟨(R Z771 u75 75),Z1754,(R Z2537 u81 81),Z3721⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3917 u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1040 u92 92),(R u101 Z1940 101),(R Z2830 u56 56)⟩,⟨⟨Z401,(R Z4011 u124 124),Z401,Z401⟩,(R u120 (R u96 Z1228 96) 120),Z2165,(R (R Z3155 u126 126) u127 127)⟩,⟨⟨(R Z613 u75 75),Z4117,(R Z613 u75 75),(R Z613 u75 75)⟩,(R u96 Z1540 96),Z2341,Z3564⟩,⟨Z804,Z1788,Z2592,Z3769⟩⟩,⟨⟨⟨Z175,(R Z3937 u124 124),Z175,Z175⟩,(R u21 Z1080 21),(R u101 Z1996 101),(R u57 Z2923 57)⟩,⟨⟨Z469,(R Z4033 u127 127),Z469,Z469⟩,Z1313,(R (R Z2221 u75 75) u123 123),Z3321⟩,⟨⟨(R Z665 u69 69),(R Z4135 u112 112),(R Z665 u69 69),(R Z665 u69 69)⟩,(R u96 Z1635 96),Z2386,Z3620⟩,⟨Z898,Z1824,(R Z2644 u123 123),Z3821⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3874,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z943,(R u37 Z1873 37),(R u120 Z2685 120)⟩,⟨⟨Z262,Z3961,Z262,Z262⟩,(R u21 Z1142 21),Z2064,(R u57 Z2949 57)⟩,⟨⟨Z498,(R Z4085 u112 112),Z498,Z498⟩,Z1447,Z2241,Z3420⟩,⟨⟨Z727,(R Z4160 u127 127),Z727,Z727⟩,Z1726,Z2437,Z3689⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3901,(R u1 Z90 1),(R u1 Z90 1)⟩,Z992,(R u37 Z1910 37),Z2773⟩,⟨⟨(R Z349 u69 69),Z3981,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u96 Z1213 96),Z2139,(R u57 Z3011 57)⟩,⟨⟨Z565,Z4104,Z565,Z565⟩,Z1506,(R u101 Z2313 101),Z3508⟩,⟨(R Z775 u75 75),Z1760,Z2560,Z3737⟩⟩,⟨⟨⟨Z147,Z3922,Z147,Z147⟩,(R u21 Z1046 21),(R u37 Z1960 37),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨Z405,Z4020,Z405,Z405⟩,(R Z1256 u27 27),Z2169,(R Z3181 u64 64)⟩,⟨⟨(R Z617 u92 92),(R Z4122 u126 126),(R Z617 u92 92),(R Z617 u92 92)⟩,Z1569,Z2346,Z3582⟩,⟨(R u96 Z811 96),Z1800,Z2601,Z3778⟩⟩,⟨⟨⟨Z179,Z3941,Z179,Z179⟩,(R u21 Z1085 21),(R u101 Z2000 101),(R u57 Z2927 57)⟩,⟨⟨Z474,Z4039,Z474,Z474⟩,(R Z1337 u92 92),Z2225,Z3328⟩,⟨⟨Z671,(R (R Z4140 u112 112) u127 127),Z671,Z671⟩,(R u128 (R u96 Z1642 96) 128),Z2390,Z3642⟩,⟨Z920,Z1842,Z2649,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u91 Z967 91),(R u101 Z1891 101),Z2700⟩,⟨⟨Z287,Z3968,Z287,Z287⟩,(R u85 Z1157 85),(R u57 Z2076 57),(R u57 Z2953 57)⟩,⟨⟨Z502,Z4089,Z502,Z502⟩,(R u21 Z1458 21),Z2253,Z3432⟩,⟨⟨Z741,(R (R Z4167 u126 126) u127 127),Z741,Z741⟩,Z1732,Z2457,Z3708⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3907,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1019,(R u37 Z1915 37),(R u120 Z2792 120)⟩,⟨⟨Z375,Z3993,Z375,Z375⟩,(R u96 Z1219 96),Z2143,(R Z3073 u64 64)⟩,⟨⟨(R u28 Z571 28),Z4108,(R u28 Z571 28),(R u28 Z571 28)⟩,Z1519,Z2325,Z3521⟩,⟨Z779,Z1765,Z2567,Z3756⟩⟩,⟨⟨⟨Z152,Z3928,Z152,Z152⟩,(R u85 Z1062 85),(R u37 Z1970 37),(R u57 Z2914 57)⟩,⟨⟨Z429,Z4024,Z429,Z429⟩,(R u121 (R u91 Z1274 91) 121),Z2192,(R Z3232 u64 64)⟩,⟨⟨Z622,Z4126,Z622,Z622⟩,(R (R Z1578 u27 27) u32 32),Z2373,Z3598⟩,⟨(R u96 Z820 96),Z1811,Z2615,Z3786⟩⟩,⟨⟨⟨Z183,Z3948,Z183,Z183⟩,(R u85 Z1107 85),Z2020,(R u121 Z2932 121)⟩,⟨⟨Z479,Z4043,Z479,Z479⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2229,Z3339⟩,⟨⟨Z693,(R Z4145 u124 124),Z693,Z693⟩,Z1659,Z2395,Z3652⟩,⟨Z924,Z1847,Z2656,Z3840⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
