import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2687887 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15436333086) (lf 155653) (lf 155653)) (lf 55528088969221) (lf 99135754527527676485861384) (lf 13577312605488510795824)) (node (node (lf 92918464454789) (lf 131953475846196) (lf 92918464454789) (lf 92918464454789)) (lf 4228243495) (lf 62128917192721) (lf 3326211)) (node (node (lf 99516071190675) (lf 15034138720) (lf 99516071190675) (lf 99516071190675)) (lf 16711606453) (lf 16980336797) (lf 3506497)) (node (lf 12684861581) (lf 4362592303) (lf 1071983720075411622) (lf 83572547584016))) (node (node (node (lf 4630618117) (lf 13422362659) (lf 4630618117) (lf 4630618117)) (lf 127005875314855) (lf 1695939) (lf 1728691)) (node (node (lf 112711552868493) (lf 16912924796) (lf 112711552868493) (lf 112711552868493)) (lf 62126769446959) (lf 132505178546321) (lf 3522833)) (node (node (lf 17044108140551) (lf 15301697636) (lf 17044108140551) (lf 17044108140551)) (lf 1116998272785121432) (lf 6510338127) (lf 3342667)) (node (lf 8191210140077751713934) (lf 565315) (lf 132506789388489) (lf 92369177608216))) (node (node (node (lf 2617434119) (lf 16107462768) (lf 2617434119) (lf 2617434119)) (lf 11879653543) (lf 13758931085) (lf 17249050875)) (node (node (lf 6493974569610265067656) (lf 1753283) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132504104607917) (lf 1531272257522401300) (lf 3522845)) (node (node (lf 6715326495144419672198) (lf 16644964464) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 68723839311931) (lf 1585320401457315920) (lf 3539297)) (node (lf 35736342700049) (lf 117111747322053) (lf 68727060930661) (lf 138548666662936))) (node (node (node (lf 40133852209159) (lf 15771959336) (lf 40133852209159) (lf 40133852209159)) (lf 3288703013) (lf 16040845519) (lf 141303956119745)) (node (node (lf 1220629) (lf 125357748158536) (lf 1220629) (lf 1220629)) (lf 169328347742228) (lf 1794139) (lf 3309867)) (node (lf 102815008792731) (lf 139100906021021) (lf 1603338648727093284) (lf 3506545)) (node (lf 123705863938193) (lf 127007486189767) (lf 9298226494919463764140) (lf 131951865233436)))) (node (node (node (node (lf 1335429) (lf 16644292638) (lf 1335429) (lf 1335429)) (lf 125905424130181) (lf 936859236700815496) (lf 141303419363537)) (node (node (lf 110511187435657) (lf 1491011) (lf 110511187435657) (lf 110511187435657)) (lf 11879702671) (lf 132505178595529) (lf 3482023)) (node (node (lf 117110136283283) (lf 1925334) (lf 117110136283283) (lf 117110136283283)) (lf 12282306713) (lf 16980385997) (lf 3227973)) (node (lf 34636831121431) (lf 106115691372703) (lf 57731139051561) (lf 105562780467216))) (node (node (node (lf 13221568645) (lf 1753123) (lf 13221568645) (lf 13221568645)) (lf 127005875298439) (lf 1679437) (lf 16980599003)) (node (node (lf 87420906365063) (lf 14362869824) (lf 87420906365063) (lf 87420906365063)) (lf 35737416605713) (lf 14430150867) (lf 3277079)) (node (node (lf 87421443301511) (lf 138553766936676) (lf 87421443301511) (lf 87421443301511)) (lf 4228341787) (lf 123710025195735) (lf 3424597)) (node (lf 35736342749213) (lf 1728707) (lf 136905372803273) (lf 10201096216))) (node (node (node (lf 10134560903) (lf 16912769148) (lf 10134560903) (lf 10134560903)) (lf 8560081976655523119240) (lf 6376005711) (lf 16980484285)) (node (node (lf 7674638256168252850312) (lf 1884227) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8855301943827497320616) (lf 117112082825364) (lf 3211559)) (node (lf 10330573011789929414664) (lf 68723839311925) (lf 1585320401054597152) (lf 3506533)) (node (lf 88521357631641) (lf 117111478853765) (lf 68727060930605) (lf 92369446043676))) (node (node (node (lf 40133852209157) (lf 12215287860) (lf 40133852209157) (lf 40133852209157)) (lf 11879686309) (lf 1712209) (lf 1157563659344150720)) (node (node (lf 29139004465171) (lf 131954818023496) (lf 29139004465171) (lf 29139004465171)) (lf 12685058213) (lf 2056411) (lf 3391797)) (node (lf 102815008776339) (lf 139101174472861) (lf 1062977070778040484) (lf 3187075)) (node (lf 7084274890716363292816) (lf 127007083520135) (lf 13503521126143666798638) (lf 10940039198)))) (node (node (node (node (lf 1597575) (lf 12080021539) (lf 1597575) (lf 1597575)) (lf 125906229436549) (lf 1044949476249731208) (lf 8892402629997261095088)) (node (node (lf 7379454317793297612932) (lf 1753270) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 16040452263) (lf 132505178595473) (lf 3293449)) (node (node (lf 117110136316053) (lf 125359358771296) (lf 117110136316053) (lf 117110136316053)) (lf 16711590057) (lf 14295867549) (lf 3424585)) (node (lf 86441664369572614550798350) (lf 864796144299327662) (lf 128108608659657) (lf 125353990062096))) (node (node (node (lf 13221666949) (lf 15301640227) (lf 13221666949) (lf 13221666949)) (lf 57727649128485) (lf 7315497029) (lf 2072701)) (node (node (lf 783713206245908614) (lf 12885778496) (lf 783713206245908614) (lf 783713206245908614)) (lf 62125695639569) (lf 14430134419) (lf 3424537)) (node (node (lf 118209782161559) (lf 2031846) (lf 118209782161559) (lf 118209782161559)) (lf 12819325107) (lf 123710025097375) (lf 3359067)) (node (lf 53328528793625) (lf 55530505183301) (lf 9150666052579047833768) (lf 14362542104))) (node (node (node (lf 11208351879) (lf 13087604776) (lf 11208351879) (lf 11208351879)) (lf 1433773) (lf 5302181903) (lf 141304224751857)) (node (node (lf 10134659219) (lf 16107724912) (lf 10134659219) (lf 10134659219)) (lf 12550856883) (lf 122060220809366) (lf 3424553)) (node (lf 10805780631) (lf 33538661785629) (lf 1153045214564843680) (lf 3309933)) (node (lf 88521357598865) (lf 125907840311429) (lf 110016824881924623630434348) (lf 13087506460))) (node (node (node (lf 40134926082057) (lf 109963242962996) (lf 40134926082057) (lf 40134926082057)) (lf 15906218149) (lf 53331750412305) (lf 3187075)) (node (node (lf 46731190542357) (lf 123159530176596) (lf 46731190542357) (lf 46731190542357)) (lf 12282388647) (lf 14967070875) (lf 3522869)) (node (lf 33537051025429) (lf 139100905906333) (lf 131407277777095) (lf 3441021)) (node (lf 1351843) (lf 7896134315035445444742) (lf 131407143362735) (lf 105563719991326)))) (node (node (node (node (lf 872488965) (lf 12885426211) (lf 872488965) (lf 872488965)) (lf 1368103) (lf 1695949) (lf 2056419)) (node (node (lf 86321394720901) (lf 1491051) (lf 86321394720901) (lf 86321394720901)) (lf 35737416622121) (lf 123709085556881) (lf 3211535)) (node (node (lf 117110136283269) (lf 131956428636256) (lf 117110136283269) (lf 117110136283269)) (lf 16711491737) (lf 1135030266031079580) (lf 3162443)) (node (lf 7010483411371519295630) (lf 1441187619047702560) (lf 136904835915977) (lf 85772107743256))) (node (node (node (lf 1543577607) (lf 1925155) (lf 1543577607) (lf 1543577607)) (lf 10920940888539839889416) (lf 15906513101) (lf 208915598770236)) (node (node (lf 44533509398537) (lf 138551351017536) (lf 44533509398537) (lf 44533509398537)) (lf 106114751783057) (lf 48933972254741) (lf 3293467)) (node (node (lf 100615985488007) (lf 2031723) (lf 100615985488007) (lf 100615985488007)) (lf 9224227824150620029082) (lf 1008928926708908190) (lf 3440993)) (node (lf 35736342732825) (lf 55531042086981) (lf 1958123) (lf 10201423896))) (node (node (node (lf 13356032135) (lf 123156577386536) (lf 13356032135) (lf 13356032135)) (lf 1532079) (lf 16040730831) (lf 141304224686273)) (node (node (lf 14161207443) (lf 16913031292) (lf 14161207443) (lf 14161207443)) (lf 1482805) (lf 53332287332425) (lf 3162411)) (node (lf 32437673631771) (lf 106115557187741) (lf 59930430971941) (lf 3408241)) (node (lf 123708011454623) (lf 8412670172895966150788) (lf 139104127590605) (lf 123155772080156))) (node (node (node (lf 110510650499207) (lf 125356405981236) (lf 110510650499207) (lf 110510650499207)) (lf 1433647) (lf 53331750395921) (lf 3252619)) (node (node (lf 29139004465157) (lf 15772319828) (lf 29139004465157) (lf 29139004465157)) (lf 855784546461073558) (lf 16980386011) (lf 3375425)) (node (lf 10478020867438799912972) (lf 1564735) (lf 1071984270166999238) (lf 3359103)) (node (lf 1351717) (lf 99135754527527676485877828) (lf 1974385) (lf 116558836432926))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10604077086) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88255274378863047984037892) (lf 114912455614661) (lf 13577312605488242360368)) (node (node (lf 110510650499205) (lf 16644472884) (lf 110510650499205) (lf 110510650499205)) (lf 7449468967) (lf 101553901283135817486237712) (lf 3350935)) (node (node (lf 117108257235091) (lf 15302574180) (lf 117108257235091) (lf 117108257235091)) (lf 12953510057) (lf 15101239501) (lf 3522881)) (node (lf 6936696433977169445004) (lf 4362592287) (lf 1908841) (lf 92368640737296))) (node (node (node (lf 9463472261) (lf 13423108168) (lf 9463472261) (lf 9463472261)) (lf 127004935774343) (lf 1794255) (lf 137454121795762)) (node (node (lf 17043571204103) (lf 13087801408) (lf 17043571204103) (lf 17043571204103)) (lf 35737416605737) (lf 132506252353681) (lf 3277077)) (node (node (lf 1252017190627065862) (lf 15772450916) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 1531963) (lf 6510338079) (lf 3178833)) (node (lf 1318945) (lf 581699) (lf 132506789388457) (lf 98966247473176))) (node (node (node (lf 4764917767) (lf 2031651) (lf 4764917767) (lf 4764917767)) (lf 11342766217) (lf 1941709) (lf 16980599021)) (node (node (lf 7674566190327676371080) (lf 15033983072) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030833297) (lf 186922681532436) (lf 3359007)) (node (node (lf 1253401) (lf 138554572243056) (lf 1253401) (lf 1253401)) (lf 68723570860085) (lf 1585320401457315872) (lf 3391845)) (node (lf 53328528744465) (lf 125907840344261) (lf 62129722662989) (lf 86871887822876))) (node (node (node (lf 40134925950983) (lf 131952670539816) (lf 40134925950983) (lf 40134925950983)) (lf 4094042157) (lf 14966972559) (lf 141303419248833)) (node (node (lf 15944596496403) (lf 15436677192) (lf 15944596496403) (lf 15944596496403)) (lf 1387141674136010772) (lf 190221820583962) (lf 3326251)) (node (lf 120407194837147) (lf 139101174472885) (lf 13134568226422339960868) (lf 3539313)) (node (lf 123708011454621) (lf 113812943986823) (lf 1957999) (lf 16644276252)))) (node (node (node (node (lf 1597573) (lf 138549069316126) (lf 1597573) (lf 1597573)) (lf 99517413499013) (lf 8560226109437932765320) (lf 141303419347153)) (node (node (lf 110512261177481) (lf 1597622) (lf 110512261177481) (lf 110512261177481)) (lf 16040468655) (lf 114912858284177) (lf 3514795)) (node (node (lf 86321931657349) (lf 16107880560) (lf 86321931657349) (lf 86321931657349)) (lf 16711606441) (lf 15101173917) (lf 3211591)) (node (lf 52229017165847) (lf 106115691307167) (lf 62129453998121) (lf 109960827043856))) (node (node (node (lf 11074117765) (lf 1753251) (lf 11074117765) (lf 11074117765)) (lf 6715398561535624495238) (lf 5436448837) (lf 16980598971)) (node (node (lf 96217938927759) (lf 123158187999296) (lf 96217938927759) (lf 96217938927759)) (lf 62126769446957) (lf 14698586323) (lf 3293463)) (node (node (lf 100615985504407) (lf 1884267) (lf 100615985504407) (lf 100615985504407)) (lf 1414164371881811994) (lf 123710025195679) (lf 3473749)) (node (lf 53328528793629) (lf 1859779) (lf 136905372803241) (lf 13087473688))) (node (node (node (lf 11208302727) (lf 98967321215016) (lf 11208302727) (lf 11208302727)) (lf 385069) (lf 7449747535) (lf 1153060609606910140)) (node (node (lf 7674638256168252833928) (lf 1884355) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12282405043) (lf 122609976631495) (lf 3227943)) (node (lf 10330573015638421454856) (lf 35738221912093) (lf 17248821471) (lf 3539301)) (node (lf 88521357631633) (lf 125907571875973) (lf 68726792429645) (lf 98966515908636))) (node (node (node (lf 22541666230281) (lf 105565196386356) (lf 22541666230281) (lf 22541666230281)) (lf 15906250925) (lf 53331750412361) (lf 1157563658807279808)) (node (node (lf 46732801122323) (lf 16644636744) (lf 46732801122323) (lf 46732801122323)) (lf 12685058197) (lf 1794203) (lf 3424565)) (node (lf 981886983952629915) (lf 103915996946589) (lf 1044961022799544484) (lf 3219847)) (node (lf 1335331) (lf 127008023109831) (lf 132507192058063) (lf 92369580261406)))) (node (node (node (node (lf 1335443) (lf 12080930868) (lf 1335443) (lf 1335443)) (lf 6641602578041397330052) (lf 647245) (lf 9445818464107209818288)) (node (node (lf 15944059559941) (lf 15033876576) (lf 15944059559941) (lf 15944059559941)) (lf 16040583343) (lf 123709085556937) (lf 3178765)) (node (node (lf 99516339626117) (lf 15436873824) (lf 99516339626117) (lf 99516339626117)) (lf 16711590041) (lf 16980287645) (lf 3457353)) (node (lf 86441664369572614550765582) (lf 1581121) (lf 128108608659625) (lf 15436218384))) (node (node (node (lf 13221798021) (lf 15302156388) (lf 13221798021) (lf 13221798021)) (lf 57727649128457) (lf 5167947789) (lf 25502392428)) (node (node (lf 927837191354310790) (lf 15772155968) (lf 927837191354310790) (lf 927837191354310790)) (lf 62126769446929) (lf 14698569875) (lf 3473689)) (node (node (lf 100615985488019) (lf 16913318012) (lf 100615985488019) (lf 100615985488019)) (lf 16845889723) (lf 122610245099679) (lf 3318163)) (node (lf 35736342749201) (lf 55531042054213) (lf 893035) (lf 123155503644696))) (node (node (node (lf 13355835527) (lf 109962437656616) (lf 13355835527) (lf 13355835527)) (lf 1532077) (lf 7449731087) (lf 141304224751841)) (node (node (lf 12013707411) (lf 2031683) (lf 12013707411) (lf 12013707411)) (lf 12282388627) (lf 118211594469526) (lf 3457321)) (node (lf 10268893321) (lf 68723570810925) (lf 15504023779) (lf 3211631)) (node (lf 123705863954585) (lf 125908377182341) (lf 139104396091621) (lf 109961632350236))) (node (node (node (lf 79791760533807327459983364) (lf 116560312827956) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 15906349229) (lf 53331750395977) (lf 3195139)) (node (node (lf 29138736029701) (lf 125358553464916) (lf 29138736029701) (lf 29138736029701)) (lf 12282388631) (lf 14698569883) (lf 3391803)) (node (lf 85835946946058649289785356) (lf 7084401006900703232156) (lf 128108608413863) (lf 3473789)) (node (lf 1368227) (lf 8486430125394151096454) (lf 1080995317913796814) (lf 10603749406)))) (node (node (node (node (lf 2483101701) (lf 12886237248) (lf 2483101701) (lf 2483101701)) (lf 25841275035655) (lf 1679555) (lf 2056403)) (node (node (lf 112709673787525) (lf 1925302) (lf 112709673787525) (lf 112709673787525)) (lf 26941189333009) (lf 132505178579089) (lf 3244303)) (node (node (lf 6641530511650192507012) (lf 16644833376) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 864791196094234776) (lf 1826911) (lf 3195211)) (node (lf 8191210140627843104918) (lf 1441187619047604256) (lf 136904835915945) (lf 86871619387416))) (node (node (node (lf 2617319431) (lf 1335403) (lf 2617319431) (lf 2617319431)) (lf 10920940892388331929608) (lf 14027432077) (lf 208915598770236)) (node (node (lf 82208726765350394861289480) (lf 13422362691) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 132504104607919) (lf 186922882998340) (lf 3391773)) (node (node (lf 118208171532423) (lf 2031851) (lf 118208171532423) (lf 118208171532423)) (lf 1548349) (lf 1008928926440472734) (lf 3473761)) (node (lf 53328528777241) (lf 97926090784102505085681668) (lf 1925347) (lf 15771828248))) (node (node (node (lf 1122313) (lf 125355600674856) (lf 1122313) (lf 1122313)) (lf 1925295) (lf 14966972615) (lf 141304224555201)) (node (node (lf 12013756563) (lf 116561655005256) (lf 12013756563) (lf 12013756563)) (lf 33538661720085) (lf 53332287332377) (lf 3195179)) (node (lf 50029859676187) (lf 139101174472891) (lf 59930162274341) (lf 3441009)) (node (lf 88521223381137) (lf 1630279) (lf 139104127590573) (lf 125354795368476))) (node (node (node (lf 110511187370119) (lf 15436513332) (lf 110511187370119) (lf 110511187370119)) (lf 3288719399) (lf 62128917192777) (lf 3260675)) (node (node (lf 46732801187861) (lf 131955623329876) (lf 46732801187861) (lf 46732801187861)) (lf 12953510069) (lf 15101288605) (lf 3408193)) (node (lf 88521223397525) (lf 35738356244511) (lf 1071984270166999206) (lf 3383707)) (node (lf 29140078370853) (lf 99135164195684672269221896) (lf 62129856716849) (lf 14362591262))))) (node (node (node (node (node (lf 1106053) (lf 15771877406) (lf 1106053) (lf 1106053)) (lf 125905692598437) (lf 114912455614601) (lf 13577312604388730732592)) (node (node (lf 110511187370117) (lf 138550545711156) (lf 110511187370117) (lf 110511187370117)) (lf 7449468943) (lf 101553901350691461298487312) (lf 3416479)) (node (node (lf 99516339626131) (lf 1884374) (lf 99516339626131) (lf 99516339626131)) (lf 12953510041) (lf 16980386005) (lf 3547567)) (node (lf 1302559) (lf 4228243487) (lf 62129454227529) (lf 98965710602256))) (node (node (node (lf 10000343173) (lf 14227767331) (lf 10000343173) (lf 10000343173)) (lf 127005875364007) (lf 1794243) (lf 17249018089)) (node (node (lf 25840603766799) (lf 109964048269376) (lf 25840603766799) (lf 25840603766799)) (lf 26941055115281) (lf 8855446076609906966728) (lf 3211543)) (node (node (lf 87421443301523) (lf 131956697071716) (lf 87421443301523) (lf 87421443301523)) (lf 4228358203) (lf 6376087583) (lf 3375445)) (node (lf 18144022470681) (lf 1614019) (lf 136904835899593) (lf 12215058456))) (node (node (node (lf 4765048839) (lf 2031779) (lf 4765048839) (lf 4765048839)) (lf 11879653541) (lf 15906480269) (lf 139105067180221)) (node (node (lf 7674638247921714299016) (lf 15301640259) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030800529) (lf 1531272257522401300) (lf 3522847)) (node (node (lf 10330320810210796666888) (lf 16913465468) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 35738221977645) (lf 1585320401457250336) (lf 3424613)) (node (lf 53330676293657) (lf 112713432342661) (lf 62129722662957) (lf 10469269532))) (node (node (node (lf 13745036271621) (lf 16644374568) (lf 13745036271621) (lf 13745036271621)) (lf 7315267629) (lf 16040714383) (lf 1157563659344281824)) (node (node (lf 29138736029715) (lf 13422649416) (lf 29138736029715) (lf 29138736029715)) (lf 1387141674136010772) (lf 1827035) (lf 3178801)) (node (lf 102814874558611) (lf 106115557073053) (lf 130307766132901) (lf 3252619)) (node (lf 123705863905425) (lf 127008023060679) (lf 7584211023) (lf 138548935098396)))) (node (node (node (node (lf 1204359) (lf 11274616867) (lf 1204359) (lf 1204359)) (lf 125906229502117) (lf 1044945627757707400) (lf 141303419347121)) (node (node (lf 110512261243017) (lf 13423263816) (lf 110512261243017) (lf 110512261243017)) (lf 12819226791) (lf 132506252353743) (lf 3547567)) (node (node (lf 117108525703317) (lf 2031830) (lf 117108525703317) (lf 117108525703317)) (lf 16711606425) (lf 16980385949) (lf 3342663)) (node (lf 17044242358287) (lf 105015911309471) (lf 132506789404901) (lf 14362476560))) (node (node (node (lf 13221601413) (lf 15033172003) (lf 13221601413) (lf 13221601413)) (lf 8486285992611741450374) (lf 7315529805) (lf 16846119099)) (node (node (lf 113810124972175) (lf 125357211287616) (lf 113810124972175) (lf 113810124972175)) (lf 35737416572945) (lf 14295916691) (lf 3375385)) (node (node (lf 118208171548823) (lf 1925350) (lf 118208171548823) (lf 118208171548823)) (lf 12819341499) (lf 123710025162959) (lf 3490133)) (node (lf 18144022437905) (lf 1613893) (lf 132506789159081) (lf 109961363914776))) (node (node (node (lf 13355786375) (lf 12215189544) (lf 13355786375) (lf 13355786375)) (lf 876591) (lf 5436465167) (lf 7449862207)) (node (node (lf 1543675923) (lf 1597547) (lf 1543675923) (lf 1543675923)) (lf 12550840499) (lf 122609976533143) (lf 3309863)) (node (lf 10330573015638421438472) (lf 68723839311917) (lf 141302345490641) (lf 3178861)) (node (lf 106113677910173) (lf 125908377247941) (lf 68726792429613) (lf 12215091228))) (node (node (node (lf 40133852274697) (lf 12080144436) (lf 40133852274697) (lf 40133852274697)) (lf 12684992677) (lf 62127843434569) (lf 1157561459784024256)) (node (node (lf 15944596496389) (lf 138551887888456) (lf 15944596496389) (lf 15944596496389)) (lf 12148056213) (lf 14967070931) (lf 3473717)) (node (lf 981886983818403986) (lf 139100905971885) (lf 1062975421309026468) (lf 3391869)) (node (lf 303139) (lf 118211393151111) (lf 132507192058031) (lf 98966650126366)))) (node (node (node (node (lf 1597587) (lf 1490979) (lf 1597587) (lf 1597587)) (lf 8412526040113757855906) (lf 745551) (lf 9445818464106941382832)) (node (node (lf 42333143965709) (lf 15302312036) (lf 42333143965709) (lf 42333143965709)) (lf 16040452239) (lf 132505178579145) (lf 3293453)) (node (node (lf 117108525670533) (lf 15033262176) (lf 117108525670533) (lf 117108525670533)) (lf 16711688361) (lf 16980222109) (lf 3490121)) (node (lf 122606352326799) (lf 35738356260913) (lf 136905372803303) (lf 16644177936))) (node (node (node (lf 7231862348606289805445) (lf 1884195) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10920688686960707141640) (lf 14027432133) (lf 208915598770236)) (node (node (lf 1187857) (lf 131954281152576) (lf 1187857) (lf 1187857)) (lf 91882494582086001678942224) (lf 8043744303020015894674) (lf 3490073)) (node (node (lf 118208171532435) (lf 16107044971) (lf 118208171532435) (lf 118208171532435)) (lf 12550824091) (lf 122609976598687) (lf 3375457)) (node (lf 53330676293663) (lf 46734143692805) (lf 909419) (lf 125354526933016))) (node (node (node (lf 11208417415) (lf 116559507521576) (lf 11208417415) (lf 11208417415)) (lf 1925293) (lf 14027448519) (lf 141304224751809)) (node (node (lf 10403111059) (lf 2031811) (lf 10403111059) (lf 10403111059)) (lf 12550824083) (lf 122060220711062) (lf 3506473)) (node (lf 720660063086346376) (lf 68723570810909) (lf 8634112179769926238370) (lf 3285391)) (node (lf 106113677910161) (lf 7822338331541218279556) (lf 132507057823949) (lf 116558702215196))) (node (node (node (lf 79791760605864921497911300) (lf 14362771508) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 15906218125) (lf 62127843418185) (lf 3219847)) (node (node (lf 46730922074117) (lf 15436775508) (lf 46730922074117) (lf 46730922074117)) (lf 12819292327) (lf 16846119067) (lf 3277117)) (node (lf 10477894764999764770828) (lf 9298023808194401632412) (lf 127008828350631) (lf 3506557)) (node (lf 1466531) (lf 8486466157489704943750) (lf 1080995317913600174) (lf 13087522846)))) (node (node (node (node (lf 4630585349) (lf 1597475) (lf 4630585349) (lf 4630585349)) (lf 1324083581831888902) (lf 1794253) (lf 1859795)) (node (node (lf 95118293082253) (lf 16107618416) (lf 95118293082253) (lf 95118293082253)) (lf 62125695688745) (lf 132506252353737) (lf 3440913)) (node (node (lf 1237015) (lf 138553498501216) (lf 1237015) (lf 1237015)) (lf 1116992775226982552) (lf 6510338139) (lf 3244363)) (node (lf 8191210140627843104910) (lf 1441187618913386528) (lf 128108608430249) (lf 10200834072))) (node (node (node (lf 4764803079) (lf 1925283) (lf 4764803079) (lf 4764803079)) (lf 10920940892388331913224) (lf 1679557) (lf 208915598770236)) (node (node (lf 82209907429036952849072136) (lf 13423370312) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 132503030849681) (lf 1531272257522401300) (lf 3440925)) (node (node (lf 118209782210711) (lf 16912449643) (lf 118209782210711) (lf 118209782210711)) (lf 35738222026805) (lf 1843297) (lf 3490145)) (node (lf 35736342732817) (lf 97926681079912863791333380) (lf 2056427) (lf 131951596797976))) (node (node (node (lf 13745036271623) (lf 15436415016) (lf 13745036271623) (lf 13745036271623)) (lf 1925307) (lf 16040714439) (lf 141303956250849)) (node (node (lf 14161240211) (lf 14362935368) (lf 14161240211) (lf 14161240211)) (lf 169328817643556) (lf 48933972287513) (lf 3244331)) (node (lf 10404224882845128286226) (lf 103916399665309) (lf 1603340847951945796) (lf 3457393)) (node (lf 123705863938201) (lf 1468216364241534982) (lf 130307497500845) (lf 15436316700))) (node (node (node (lf 110512261111943) (lf 12080472116) (lf 110512261111943) (lf 110512261111943)) (lf 4228259887) (lf 53331750363153) (lf 3293443)) (node (node (lf 46732801122309) (lf 16644735060) (lf 46732801122309) (lf 46732801122309)) (lf 12282405033) (lf 16980336853) (lf 3440961)) (node (lf 103914386186381) (lf 4362592315) (lf 1044962122311188646) (lf 3408255)) (node (lf 55528357437477) (lf 99135754527523827993837576) (lf 13577312605488510992464) (lf 123155906297886))))) (node (node (node (node (node (lf 1204357) (lf 131951999451166) (lf 1204357) (lf 1204357)) (lf 125906229469349) (lf 1044949476249747652) (lf 141303419363565)) (node (node (lf 110512261111941) (lf 12886392896) (lf 110512261111941) (lf 110512261111941)) (lf 11879702695) (lf 123709085573321) (lf 3449251)) (node (node (lf 117108525670547) (lf 1753195) (lf 117108525670547) (lf 117108525670547)) (lf 16711688375) (lf 15101239453) (lf 3178821)) (node (lf 18144022454295) (lf 106115691405471) (lf 62129454227497) (lf 12214992912))) (node (node (node (lf 11074084997) (lf 14228414548) (lf 11074084997) (lf 11074084997)) (lf 127005338427527) (lf 1053962173398220994) (lf 17181909224)) (node (node (lf 9961593105863934074886) (lf 116561118134336) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 62125695672361) (lf 8855446076609906966672) (lf 3227927)) (node (node (lf 118207768879251) (lf 16644866148) (lf 118207768879251) (lf 118207768879251)) (lf 4094124059) (lf 6375989279) (lf 3391829)) (node (lf 18144022470673) (lf 1630403) (lf 128108474212521) (lf 105563317338136))) (node (node (node (lf 9597689991) (lf 16912449571) (lf 9597689991) (lf 9597689991)) (lf 11342749833) (lf 1695823) (lf 17249050861)) (node (node (lf 7674638256168252850316) (lf 15302418532) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132504104607889) (lf 14295802005) (lf 3227941)) (node (lf 10330573015638421454868) (lf 35738221977629) (lf 12986944728738332016672) (lf 3457381)) (node (lf 53330676293649) (lf 125908377215173) (lf 68727060930637) (lf 10940022812))) (node (node (node (lf 22541666164741) (lf 138549740404776) (lf 22541666164741) (lf 22541666164741)) (lf 4094009357) (lf 8781650092566125265038) (lf 1157563659344281792)) (node (node (lf 46730922074131) (lf 15772221512) (lf 46730922074131) (lf 46730922074131)) (lf 12148170917) (lf 1794259) (lf 3211569)) (node (lf 120407060603027) (lf 139101174472877) (lf 1062977070778040516) (lf 3449251)) (node (lf 123708011454609) (lf 118210990497927) (lf 7584210991) (lf 10603487262)))) (node (node (node (node (lf 1335431) (lf 11275624488) (lf 1335431) (lf 1335431)) (lf 125905692565637) (lf 1044949476249747592) (lf 9445818464107210014928)) (node (node (lf 6198790635083801870468) (lf 14228570196) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11745419407) (lf 123709085573265) (lf 3178761)) (node (node (lf 117108257235077) (lf 16913186940) (lf 117108257235077) (lf 117108257235077)) (lf 16711688373) (lf 16980287693) (lf 3408201)) (node (lf 86441664369572614550798358) (lf 105015642808479) (lf 136904835916005) (lf 123154966773776))) (node (node (node (lf 11074183301) (lf 15033720928) (lf 11074183301) (lf 11074183301)) (lf 1384489) (lf 5436448781) (lf 1135045110511911098)) (node (node (lf 96217938911367) (lf 15436611648) (lf 96217938911367) (lf 96217938911367)) (lf 62126769446953) (lf 14698602707) (lf 3408153)) (node (node (lf 118207768879239) (lf 16108011632) (lf 118207768879239) (lf 118207768879239)) (lf 12685107355) (lf 123710025162911) (lf 3539285)) (node (lf 35736342749209) (lf 46734412161093) (lf 9150666052579048063144) (lf 116558433779736))) (node (node (node (lf 10134610055) (lf 105564391079976) (lf 10134610055) (lf 10134610055)) (lf 10994736881380318609442) (lf 7449731143) (lf 210014103650366)) (node (node (lf 1812127763) (lf 16107044931) (lf 1812127763) (lf 1812127763)) (lf 12148170899) (lf 122060220809414) (lf 3408169)) (node (lf 10268893333) (lf 68723839311901) (lf 17248821457) (lf 3244397)) (node (lf 123705863954589) (lf 117111747289221) (lf 110016382146554406048989228) (lf 105563585773596))) (node (node (node (lf 40134926016521) (lf 13087703092) (lf 40134926016521) (lf 40134926016521)) (lf 11611185293) (lf 62128917192783) (lf 3162371)) (node (node (lf 29139004497941) (lf 14363033684) (lf 29139004497941) (lf 29139004497941)) (lf 846776247694688404) (lf 16846151899) (lf 3506485)) (node (lf 1286173) (lf 139100905971869) (lf 1062977070777794724) (lf 3416479)) (node (lf 319523) (lf 127008023044231) (lf 132507191861423) (lf 12215107614)))) (node (node (node (node (lf 873787397950718084) (lf 1491107) (lf 873787397950718084) (lf 873787397950718084)) (lf 8412490009117514285188) (lf 12175328519692063703106) (lf 9445818463007429755056)) (node (node (lf 9887797121270329483268) (lf 1884342) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1450033) (lf 114912724066449) (lf 3326221)) (node (node (lf 117110136348821) (lf 15772418144) (lf 117110136348821) (lf 117110136348821)) (lf 16711688345) (lf 1135030266031145164) (lf 3539273)) (node (lf 122606218076303) (lf 1441187619047702576) (lf 132506789404873) (lf 138548129792016))) (node (node (node (lf 1105927) (lf 1884323) (lf 1105927) (lf 1105927)) (lf 10920940892388331929636) (lf 1712333) (lf 25502392380)) (node (node (lf 44533509398541) (lf 16644571200) (lf 44533509398541) (lf 44533509398541)) (lf 91882494649641645491191824) (lf 1744981) (lf 3522841)) (node (node (lf 118209782145171) (lf 16108052592) (lf 118209782145171) (lf 118209782145171)) (lf 16845856923) (lf 1008928926708973774) (lf 3408225)) (node (lf 18143888220177) (lf 55530236715013) (lf 1941739) (lf 15436283928))) (node (node (node (lf 13355901063) (lf 14362673192) (lf 13355901063) (lf 13355901063)) (lf 1433763) (lf 14966989007) (lf 141304224686305)) (node (node (lf 12013723795) (lf 16912449603) (lf 12013723795) (lf 12013723795)) (lf 6863008549520194945170) (lf 999917328870719638) (lf 3522857)) (node (lf 17044376608787) (lf 95509714816837451367415836) (lf 1876069) (lf 3342703)) (node (lf 123705863954577) (lf 8412634141899923931268) (lf 132507057823917) (lf 14362574876))) (node (node (node (lf 92918464454791) (lf 123157382692916) (lf 92918464454791) (lf 92918464454791)) (lf 8707709976289488437388) (lf 62128917192781) (lf 3227907)) (node (node (lf 46732801155093) (lf 14227955796) (lf 46732801155093) (lf 46732801155093)) (lf 12282290327) (lf 15101288661) (lf 3350935)) (node (lf 10478020867438799962132) (lf 9298010295745849426076) (lf 131407143297191) (lf 3539325)) (node (lf 1859747) (lf 1646665) (lf 1076488969238724782) (lf 109961766567966)))) (node (node (node (node (lf 2483134469) (lf 1597603) (lf 2483134469) (lf 2483134469)) (lf 127005338443943) (lf 1925325) (lf 1859763)) (node (node (lf 112710479126669) (lf 2031798) (lf 112710479126669) (lf 112710479126669)) (lf 35737416622097) (lf 123709085524113) (lf 3457297)) (node (node (lf 17044108140563) (lf 15436906596) (lf 17044108140563) (lf 17044108140563)) (lf 1116998272919339160) (lf 53332690034719) (lf 3293515)) (node (lf 8191210140627843072142) (lf 9445602264933595480224) (lf 136905372803301) (lf 10939990040))) (node (node (node (lf 1543626759) (lf 16107044899) (lf 1543626759) (lf 1543626759)) (lf 11342766245) (lf 15906480325) (lf 141304224768237)) (node (node (lf 97317584773257) (lf 14228676692) (lf 97317584773257) (lf 97317584773257)) (lf 106114751766673) (lf 186922882998292) (lf 3490077)) (node (node (lf 118209782145159) (lf 16913358972) (lf 118209782145159) (lf 118209782145159)) (lf 35738222026781) (lf 53332689952801) (lf 3514795)) (node (lf 53330676293661) (lf 97926681115943859833552900) (lf 1941613) (lf 16644243480))) (node (node (node (lf 22541666164743) (lf 11275165736) (lf 22541666164743) (lf 22541666164743)) (lf 1053944579064430754) (lf 13893165199) (lf 141303956250817)) (node (node (lf 7748434236364146507923) (lf 123158724870216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 169328817643540) (lf 53332287234073) (lf 3260715)) (node (lf 87421711769747) (lf 139100906021045) (lf 1603340847951945764) (lf 3482023)) (node (lf 106113677893777) (lf 118211393167559) (lf 9298240007368015970476) (lf 10469859356))) (node (node (node (lf 84122371432581) (lf 15772057652) (lf 84122371432581) (lf 84122371432581)) (lf 7449485359) (lf 62127843385361) (lf 3318163)) (node (node (lf 83418980840616371454885892) (lf 138552693194836) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12282405017) (lf 14698586269) (lf 3473729)) (node (lf 12684894365) (lf 35738356146207) (lf 1071984270166769830) (lf 3539327)) (node (lf 55528894308389) (lf 99135754527527676485877768) (lf 13577312605488510992432) (lf 125354929586206))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x251e35887670e71 0x9bc0c149498a86 0x1dc4319494b84da 0x253e3a2894d8d0e) (w 0xb7a3a1c76f0e85 0x1dbc3b6495181ee 0x18cc4aac73712a7 0x1dec3bc49578a86)) (q (w 0x57c082818292b3 0x494094801692b7 0x14b41ef84d492bb 0x25861e484c892bf) (w 0x259630d89638232 0x5b24b3c0ef05bd 0x21e24b4c2d305a2 0x25ae44088850ba6))) (q (q (w 0x25b632a86531155 0x25be1c3838b04bd 0x1af24b8c76f0d75 0x1bea4b9c6eb0ece) (w 0x1dec39a49758ede 0x1baa4bbc5470ef2 0x1dbc39349798ece 0xb8a4bec73712f7)) (q (w 0x15f24b9c17912e6 0xf942be497f8442 0x260e39f873c9303 0x261e2a389858e02) (w 0x134a4c4c9750dd1 0x1d9c394498b87ca 0x263e29784d0931b 0x1c9c34287370a91)))) (q (q (q (w 0x264e1f384d49323 0x6624cac77b0df1 0xde41cd49978392 0x19fe33f86aa9333) (w 0x1c7a355c68b0d7d 0x93c20b86e10e66 0x266e08480168d7f 0x1b8e12786830dc5)) (q (w 0x267634287270981 0x109a353c7650d4d 0xe6a4cfc4ff0a22 0x151c39e868b0e02) (w 0x103421a840e9343 0x26963b786e89347 0x235642288d5002d 0x269e1848319113d))) (q (q (w 0x26a6396873f0ddd 0x1de24d5c3e709a5 0x26241ce4779932a 0x13164c884c4932b) (w 0x1352396c73f0e59 0x140421349ad8a5e 0x1b86370824e935f 0x26c6272843d084d)) (q (w 0x26ce0978127002d 0x1fd63f487f5002d 0x26d6096812f024e 0x20ac460895d0ff5) (w 0xf8446e495d936a 0x96416b49b587d6 0x7cc18a830f0456 0x134417b888c936f))))) (q (q (q (q (w 0x25e43b849b98952 0x18dc4dec2df1377 0x3bc4e0c355137f 0x27163b387709387) (w 0xb944e3c9bb0c6d 0xc2c42981ff1393 0x266a4e5c355111a 0x272c438899b8232)) (q (w 0x159c26488e101c2 0x143c221843d11da 0x267c3e984e5084e 0x272e0f988e70952) (w 0x7fc157899505c9 0x236c4e589b8932b 0x15cc02c83a707e2 0x88444849b98aea))) (q (q (w 0x273631b890e9397 0x19544e649cf8ca2 0x273c48589951152 0xb9437586870ee2) (w 0x272e4e5885703fe 0xd1c48786551151 0x110c21349cd86aa 0x84c01784c90956)) (q (w 0x159c2b5823f04e2 0x27344e58903078e 0x24240f9887501de 0xbba4e5c1bb0c4e) (w 0x10dc1ba8411004e 0x109c00b83c10a1e 0xdd631084ab095a 0xb3c4e7c4e90c45)))) (q (q (q (w 0xf241e08017084e 0xdd64cd83750992 0xc04115825104b2 0x5bc4e5830f0622) (w 0x1f5a4e8c90903e6 0x23bc4e8c9d1133e 0x26d44dc83e51212 0x1641d384df09b6)) (q (w 0x19aa4e9c5750ae6 0x5a4eac5e10c22 0x5524ebc10f0206 0xc3444849d98112) (w 0xf944e989db8f62 0xf3c274851893bb 0x188c4efc4c9133e 0x53c09389b305ae))) (q (q (w 0x26c64d884c893c3 0x13bc31749d793ae 0x21ca4f1c25b04b2 0x23ca4f2c87109b2) (w 0xf3c4ea49e78ad2 0x5c08c84c907a6 0x275625483a7026a 0x27a625489d709a1)) (q (w 0x12a40a789df1365 0x1e8c18087a4829f 0xc3418988689367 0x27824d9c9b313bf) (w 0x226c11589e904b2 0x27ae25481f3061a 0x7fc30885d50f69 0x1514172829708d2)))))) (q (q (q (q (q (w 0x1bec39b86eb073a 0x1db43b886850d0e 0x18dc070866b084e 0x6fc28d89b109de) (w 0xbc43cc84d10c46 0x1e944cf834905ee 0x12a44f587bb0f82 0xb641c9822f0a7a)) (q (w 0xc3444749eb9366 0xc3444649ed8f5e 0x27ac4f684d90f5a 0x188a4f7c059074e) (w 0x49c16b89f18c82 0x223a4f9c4a913d2 0x27cc4fac88d09b2 0xc4c115825904b6))) (q (q (w 0x27de11781f3061a 0x12a43d282f113e1 0x27dc3d684d90f5e 0x27be02c83a713de) (w 0x27de3d684d90f5d 0x1dc434386eb05b9 0xb724fcc6370dd7 0x1d142af49fb83fe)) (q (w 0x229a4fec7710d0e 0x27dc18b88a509b2 0xb5c0a7862293ff 0x49c115825913e6) (w 0x22cc4f4830d0626 0x53e25481f30f4e 0x1e92500c9b109a1 0x27fc0a78317060e)))) (q (q (q (w 0x14f41d3822f13de 0x27744ed83eb00b2 0x15cc2bb857513a6 0x276e11087a4829f) (w 0xc6442649dd8f42 0x53c4e989dd061a 0x214c26c8854829f 0x25d64ba876c93a7)) (q (w 0x53c31349ef8732 0x1dbc367414f8ae6 0x1bf2501c6e913ff 0x15aa502c6d10ece) (w 0x18b43114a07878e 0x9644cf83749413 0xc44180822b04a2 0x1ec21bac1f3061e))) (q (q (w 0x34c5004a0b87ca 0xbc418d89b701ae 0x8bc2748623136f 0xfac25489dd084e) (w 0x15d402c83a70f62 0x12a44db4a018f76 0x1e9c28789ea936f 0x106431387a5060e)) (q (w 0x283612c862e93d7 0x10641f889eb13b9 0x15dc02c83a71402 0x27762b98a0b0aea) (w 0x27ae0f98a0d0455 0x267a500c1b50f35 0xb644d94a0d874e 0xe0c1cd49dd93ba))))) (q (q (q (q (w 0x1c42508c1b5141f 0x285639c8a138ece 0x19da50bc54707fe 0xc36e8a198eca) (w 0x28762b387b49437 0x159c2b582710bbd 0x28861b6825e943f 0x2882511c7670da1)) (q (w 0x286438e4a2186be 0x18da50cc4170006 0x18da512c6850eda 0x28a62a48a2792aa) (w 0x2872515c3d3143d 0x28761d683b30b7e 0x28b6393876f0e1d 0x15244bec97d0975))) (q (q (w 0x1ce42a44a2f8766 0xffc518c7110d0e 0xfe450e86049467 0x276c3d0858b055e) (w 0x1a1c34487110eba 0x15cc1ed87390e76 0x1ef423d87a70aea 0x28d62ec8566943b)) (q (w 0x1e9251bc5d90ad1 0xdc412f4a39844a 0x14544d7436186c2 0x6fc50e8548935f) (w 0x28763de847b0f4e 0xe9c50e89af0f31 0x27743d787bb029e 0x194432a87b107d6)))) (q (q (q (w 0x28ee0ff8560943b 0x37a340c6830d01 0x1c9c25d4683859e 0xd244d94a3d8d0a) (w 0x29061688622947f 0x109c12f84af0c5a 0x1ed42b385d50bae 0x12ec3dd83ad0766)) (q (w 0x18dc3b886870e52 0x7cc1d3822b147e 0x53c2ba857300b2 0x27743d787b107d6) (w 0x1f0432f87a713b6 0x19aa4eeca39143a 0x28e4115853d060e 0x276c02c81f313ba))) (q (q (w 0xbc418d49db943a 0x7fc11b49dd85ce 0x188a51cc587143b 0x282c3d64a4389e6) (w 0x18a431149db93b6 0x291607d84be9417 0x189a523c9550a91 0x276e4ed8a498ae6)) (q (w 0x1dc434387290975 0x7fc2c485609497 0x293e1d98a4a949b 0x294645683b31149) (w 0x294e44a85c11139 0xe624f7c9ef0c6d 0x295616f89899312 0x150a52bc47b0a91))))))) (q (q (q (q (q (q (w 0x9041154a59944e 0x25d431a4241850e 0x297639f871494b7 0x29861ff8a5f8daa) (w 0xabc2c5847b0476 0x2996110888e94c7 0x53435bc68d0d6d 0x2996532885494cf)) (q (w 0x8e2534c11d0295 0x12ea530c58914c2 0x3c43e54a6b8766 0x29be188886894db) (w 0x18cc25e898d0ee1 0x15a42b585bf075a 0x19e433b800294e3 0x8e44ff87268cef))) (q (q (w 0x19e61d98589097a 0xb824ffc3071139 0x25240a64a738dd2 0x18bc27a80de9293) (w 0xbb41088623002e 0xb9e12d825905ce 0x249453ac07114c5 0xff253bc85b115a)) (q (w 0x28f43874a798b12 0x162453ec3fd14f7 0x5840cd4a7f80e2 0x2a0e180884c9503) (w 0x2242542c3e510e9 0x1ac0a54a8787ca 0x2a2e21a83d49513 0x16fc2b486110422)))) (q (q (q (w 0x1abc5344a8d8c66 0x1db4257868505ce 0x16fc2ea8633084e 0x96c31885670ad6) (w 0xeb45258a8c85cf 0x2134446807105ce 0x12dc0f9822b0636 0x2a2a173c1c50726)) (q (w 0x29a62b486110066 0x109c504c4af1411 0x16dc2eb85d504be 0x29a653485669517) (w 0xb9c11282f11516 0x84a173c4b703e6 0xc041348a8d8066 0x183411585690ace))) (q (q (w 0x19ac0f982e7050e 0xb9e29e86310726 0x21e4306c07114f1 0x18dc1a4884b10e2) (w 0x1a14343870f0ee2 0x29e625d87270e52 0x2a3e43883b310f1 0x3dc548c349137d)) (q (w 0xf6c5478a789527 0x16fc3084a799526 0x2a562a4863308d2 0x1a1434387370ee2) (w 0x71425d87270e52 0x2a6608e8146952f 0x2a6e44a83b31119 0xc041158287152e))))) (q (q (q (q (w 0x7cc1d382e714f2 0x15d42bb857300b2 0x276c1f583e5029e 0x14f431883930cd6) (w 0x88453742e79492 0xb9e4ed8a9305ce 0x2a52537c4310c65 0x1a14345876d0e7a)) (q (w 0x216a53cc6fb0e02 0x2a6c11088530766 0x1b5e34686d6952b 0x220210fc21f04bd) (w 0x21e443585c10cbe 0x1a1439384be952f 0x11ec2c583fe953b 0x12fa550c071153f))) (q (q (w 0x58412f4aa381ee 0x1a3634686f0954b 0x197c3948a531299 0x93a394c887097e) (w 0x1c3c1fc494d9436 0x1db42c2847b0d0a 0x2a3c32f86331102 0x286e438886b152e)) (q (w 0x292450d80f70e51 0x294e4ed83db029e 0x229403881ff0cf1 0x294c1108307109e) (w 0x8641ed8a1b01ee 0x286e52489db029e 0x22b407b83070e51 0xf940a78a1b10f2)))) (q (q (q (w 0x1ca652489db05ce 0xcc2b38443143d 0x8ac128825b0426 0x18c40f9865f060e) (w 0xa5c5344a1b847e 0xbc40388a8b046a 0x229418d884f044a 0x1a143678a1b0cd6)) (q (w 0x29c40fc823f14e6 0x18c410c81f301ee 0xc1c4344a1b896e 0x1ca450d886b14a7) (w 0x15cc02c853d074e 0x276c0a785750aee 0xb9c1f583e51492 0x286e180822a8e53))) (q (q (w 0x1074311862f04b2 0x5c1ea84b1059e 0xe9c2b385690066 0x31254bc05903e6) (w 0x8ac3c4828f050e 0xa40168301061e 0xfec1ea846908fa 0xf6c1d383ad087e)) (q (w 0x8bc25b805903e6 0x1db4342870f00e2 0x221a553c5bf0c66 0x18bc20e8a1f0cbe) (w 0x18c40f9822b04b2 0x12c416786230602 0x7cc2b58211002e 0x2294553884e9553)))))) (q (q (q (q (q (w 0x8ac12885df0cbe 0xc44554843f0602 0x1640f983a70b6e 0x276c0a785750ae6) (w 0xb9c524863107ca 0x107c54b4aa78e52 0x15a4019820707aa 0xe9c3948aa70ace)) (q (w 0xf9425b85750ae6 0x3dc53942078c62 0x2a5e1d6856a883f 0x1c9c20f84bd03f2) (w 0x2a4c4254aa781ee 0x1b741274aa9909e 0x2aae2c489248dbb 0x2ab60388a9f07fa))) (q (q (w 0x19aa38ec71d082d 0x2abe318853d061e 0x22b41ed8a7f109d 0x2ac632f88a514a2) (w 0x2ace1b5835d04bd 0x1ca455783111561 0x29241f2814f05ce 0x1f3a103c9db040e)) (q (w 0x1d72173c8b31566 0x1d7639d87298ebe 0xfe2557c5490c0a 0xecc2c28549142a) (w 0x2ad642d8ab188f6 0x2ade1d9858507f1 0x2ae6374876f0d5d 0x1c3a4eec23f13b9)))) (q (q (q (w 0x2af62b18abb8e86 0x238451cc2af1471 0x2afe42988e910e2 0x2b0638b86d70471) (w 0x2a7a556caad0b12 0x22d4038858b1582 0x29ca560c8a5109e 0x5343578ac38d0a)) (q (w 0x27742ba89f0958b 0x214a563ca490caa 0x3c43e94ab5956a 0x239c39389af097e) (w 0x161c11b86cf0ede 0x2ad453a82af11c2 0x2b260e283db074e 0x26bc33c80f10fc1))) (q (q (w 0x218c49b892500e2 0xcc2b38ac911d2 0xe9c56384b1002e 0x15d42b9805903e6) (w 0x194411f8ac107d6 0xf940fc8a490caa 0xf6c10c814f13b6 0x2b1e3a186ce8cf3)) (q (w 0xecc2c482390ac6 0x23a4431892500e2 0x161455e8ab69597 0x223453b847b0766) (w 0x176410a83011596 0x9c431184af084e 0x19e42db85bf0c7e 0xf6c1d3823f13ba))))) (q (q (q (q (w 0x53c2ba821903e6 0x7e44ed83eb07ca 0x85652486510caa 0x2ab233cc0270121) (w 0x27760388a770766 0x189a556c0f705c1 0x2b2e44e8abd8ca2 0x22b2566c5730442)) (q (w 0x11ec55b83fb152e 0x1d7c3894a97914a 0x2a5c568c6b3159f 0x3dc5364a97829a) (w 0xcd419881a094db 0xb5a198c62b0c46 0x191c2b440db81b6 0x2b56568814c95a7))) (q (q (w 0x3dc55b8ad1028d 0x2234434889508f6 0x4745698887038a 0x130256bc3db09a2) (w 0x225454a8ab7145a 0x11ec21380f7146e 0x12bc446889b10d2 0x15cc1ed83a715ae)) (q (w 0x8bc1f583e50aea 0x28542a34a2d8442 0x225423d81c5156e 0xf941ed888d110e) (w 0xc445168ad30a36 0x88410a814f0aea 0x276c5668573062a 0x2132516c5730c4e)))) (q (q (q (w 0x267254ac88714ea 0x15242b58737075a 0x29d43e480f1156a 0xe6a4cec47b038a) (w 0xe9c4d74ab58dfa 0x15d41f2899d07d6 0x53c53a88610ae6 0x2a524cec3db0432)) (q (w 0x32a54ac3db0432 0xf54014802d094a 0x1e2453b856b146e 0x68c0e181ff052e) (w 0x3dc54b8ac10476 0x17e425b853d074e 0x1c5434586d50b16 0xf6c4278071153e))) (q (q (w 0x1c54180886a8e2b 0x15cc10c899d152a 0xfac1f2814f0aea 0x1c56516821513b6) (w 0x26760388ad5153d 0x15cc38a86550c4d 0x5344a385488e2b 0x2a5e183888c952b)) (q (w 0x1b3a54fc5db0ad1 0x2afc560c1ff1586 0x21c454f80f711c2 0x2234112825f0602) (w 0x17e410c81f30662 0xcc642988a511ce 0xc0443881ff1591 0x16410c81f30456)))))))) (q (q (q (q (q (q (q (w 0xbba561c8e110a6 0x5b418d836f02f6 0x28dc5618259044a 0x188425884af084e) (w 0xe9c0cf81a10662 0x239c10a83eb0aea 0x276c5168a97114a 0x1c541f28573029e)) (q (w 0x1bec3b78aa682f7 0xd1c4ca839d11c2 0x21c407b89af0fa6 0x5ec147822b0602) (w 0x15d402c81f3074e 0xabc0e288e707d6 0x53c4ed8a97114a 0xf9438a88530ae6))) (q (q (w 0x4f4446417b945a 0xa3417a822a8663 0x1f4a561c05903e6 0x3dc4ca8347135e) (w 0xc0451b887111c2 0x5ec299888d084e 0x15d41d383311586 0x714473821507d6)) (q (w 0x15cc4ed8a97114a 0x28b41f2871510a6 0x15ac1d684c082f7 0xcc64388abf01ee) (w 0xcc455fc3011119 0x1a1434387270da2 0xe0c1cd86fb0dfa 0x714157817b0fee)))) (q (q (q (w 0x1c544298a97114a 0x15d42b982190bf2 0x8544ed83e5029e 0x2af4474417b945a) (w 0x2772198c3e50ae6 0x28dc38aca7703fe 0x24dc4318881084e 0x189c32a86510602)) (q (w 0x1c9e1ed83a7095e 0x188c31f85690e29 0xc0417888631102 0x86431386550ca2) (w 0x15cc10c83db0e4e 0x18fe1f5814f0aea 0x1c560e281bb0f9d 0xcc431f85731595))) (q (q (w 0x276c10a8a2d02f6 0x8564bd86ae82f7 0xcc6338866f0005 0x3dc31fc1ff1589) (w 0x7e454585688cdf 0xe9c3068a731252 0x159a393c0f707b6 0xeb41d989291516)) (q (w 0x1a1434487130e4e 0x3dc0a686af0d66 0xe9c18082f1110a 0x894433807103e6) (w 0x15cc0e288a10442 0x23b41f5814f0aea 0x22e2389c94307ca 0x22843898727860e))))) (q (q (q (q (w 0x219c53a87268e27 0x23b438988a10442 0xf6c1f2820702f6 0x5ee4ed814f0432) (w 0x1acc103c75f0da5 0x7fc2b589288e27 0x5ec48749dd83f2 0x12fc10a8146945b)) (q (w 0x2b0e10a84be94ef 0x22a2556c1ed1559 0x276c0bd8a93060e 0x2242562c17b1122) (w 0x2b1443a830102f6 0x22b2516c17b145a 0x2b160fc81ff0ad6 0x28b432a817b1151))) (q (q (w 0x29cc0ff89029593 0x1f5a539c0f7154e 0x1bec1ce89cd135e 0x29d44da8a730d0a) (w 0xe9c1108857055e 0x15d42b9821907b6 0x242c48481c5029e 0x1ac24d7c8910ca2)) (q (w 0x29ce37e89cd8ece 0x21d2553c39b028e 0x5ec56489af0602 0x5ec44889db145a) (w 0x9060f9824082f7 0x107e0ff8685083d 0x5ee2b9817b0c4d 0x26be45483071121)))) (q (q (q (w 0x2982516c17b111d 0xf944774a6183fe 0x88442a8a7511b6 0x53c10c83db145a) (w 0x1954453865111f6 0x28b64ed817b1492 0x2b2616b825d084d 0x27c421e80d709fa)) (q (w 0x2b243114acb8992 0x344320850f09fa 0xfac25484d11596 0x19062ba81f3074e) (w 0x2372564c51b1122 0x215c53a89b513a2 0xe9c45489091216 0x15cc02c821907b6))) (q (q (w 0x1342565c14f0aea 0xbdc5658acd8952 0x29d446e4ad38442 0x2b56454890b10ae) (w 0x195428d8ad31591 0x132c4f84ac98ca2 0x8641ed8ad315aa 0x194432a814f0aea)) (q (w 0x8844ed8a49145a 0xf9456549f185e2 0x194432a822113e2 0x27c64ed8a49145a) (w 0xf941f0889b13a1 0x15d42b98059074e 0x48c067817293a3 0x10a434986a5012e)))))) (q (q (q (q (q (w 0x1b6c21386710cea 0x1fbc12785330db2 0xe0c1be83810556 0xe7400d803900da) (w 0xb940a3814d0732 0x1aec37486b10e02 0x1cf434286870d16 0x11ec2a387370e72)) (q (w 0xfac320834701de 0x226c434888d113a 0xe9c44888151132 0x194456487cd0e2a) (w 0x1954443814f0caa 0x27c451689d10a26 0xdd20b9c9db1492 0x15cc02c83a707c2))) (q (q (w 0x13f421343758aea 0xfc425484c9087a 0xfac56a4641874e 0xf6c320c3750c82) (w 0x194432a814f0432 0xe9c0f980591336 0x276c5248a2d02e6 0x96c50d4671845e)) (q (w 0x1640f9822f0ce2 0x2184320467182e6 0x266c0a7821907b6 0xc441d381f300b2) (w 0x194451681730ce2 0x5ce4ed8a490caa 0x15aa320c3111505 0x11a44ea467187a6)))) (q (q (q (w 0xb3c39c81410a92 0x13a435886230d0e 0x47438a84270296 0x13441878071087a) (w 0x267c4d889b90992 0x14f41f586270952 0x53c2ba85770ae6 0x266c0b9817b13b6)) (q (w 0x19041d381f300b2 0xdd4112828704a2 0xdd6112889104b6 0x52a320ca730295) (w 0xdd450d467580e2 0xdd602c81f30622 0xdd4345c301111d 0x7e44f3437582f6))) (q (q (w 0x229c183888e8d27 0x1a9646d83db14ea 0x29a42348a6111e5 0x236c1ed83a70c22) (w 0x7fc2c482388d63 0x23cc1788a8a8d77 0x1db434286cf0d76 0x8640f985bf0c6a)) (q (w 0x197c453834900e2 0x1a4c11a473d844a 0x1bf434386d10d76 0x1cf43588297073a) (w 0x229c0e28349111e 0x1c435288fb0cbe 0x15dc2b98219074e 0x21cc4ed814f0aea))))) (q (q (q (q (w 0x5cc47f8a4906ea 0x23bc1f288db07d6 0x1a4e0bd8a6502f6 0x1a96459899f0f9d) (w 0x26dc31184e913d5 0xe9c44d8887062a 0x1342358c4a900b2 0x51c2a1811d0a36)) (q (w 0x1db434286af0e6e 0x267c3e680ef0c6e 0x12a4450889b0692 0xfac1d386b1038a) (w 0x5cc4ed814f0aea 0x1ac6448869306ea 0x1cf634286e905bd 0x1ac24cdcad10295))) (q (q (w 0xb0c063499f860e 0x27464cf88a8936f 0xd540a68a250d5d 0x1a94038871501de) (w 0xf941f588a5141a 0x267c459884f13a2 0x1a4c4ed814f074e 0x5cc39386b10442)) (q (w 0x5cc48746a58d62 0x27741e68928933f 0x1ba436982e50d76 0x1acc21386850d12) (w 0x188c0a684e90d5e 0x1f94178834701de 0x12a44768a0d00e2 0x219c4cf83e507d6)))) (q (q (q (w 0x15cc10c83a7127e 0x1a4c0b9814f0aea 0x1a940e286b10442 0x146c52c468993b6) (w 0x12a417b86d389a2 0x7143588693029e 0x1a94344834913b6 0x116c2778536933f)) (q (w 0x27560fc82dc93a3 0x1aec0fc856b1205 0x1a1c37486d105ba 0xe6437d86fd0d0a) (w 0x215c3fd80710706 0x15d42b98219136a 0x1a161108349038a 0x3bc0a6807111b9))) (q (q (w 0x52c08e819e8d0f 0x1e343eb80710396 0xab4343868511ba 0xfac22f845b029e) (w 0x1ac44ed81c507c2 0x18d43b6876f0d5e 0x15cc14b86110b7e 0x14f40b983930cd6)) (q (w 0x1a241a4857708aa 0xe641ce837910ae 0x276c1f581c50692 0x1c435d46858d12) (w 0x159c42b88dd1206 0x1db436886350b7e 0x1bec37e876f0ece 0x15d42b982190d0a))))))) (q (q (q (q (q (q (w 0xd244ed83e107d6 0x8c416e46858d12 0x215c4da807107fa 0x18f43bb87050de2) (w 0xa5c33586110b7e 0xf6c37d870f073a 0x53c29e85770ae6 0xe4c1f5845502e6)) (q (w 0x1a241a489db038a 0xd245128685075a 0xb4c31141738d12 0x57c06f4231895a) (w 0x5cc43a4685820e 0x21d20b9c3eb06ea 0xfac1ba81730d4a 0x884358887482e7))) (q (q (w 0x29241f5837502e6 0x1a1e533874082e7 0x26c4344c54301c2 0x212c26880710a36) (w 0xfc4254830b05ee 0x21a443f8059074e 0x21fc50687cb0376 0xe9c1f889b9133e)) (q (w 0x5ec1ba89db029e 0x5ee02c869302e6 0x272a352c6ef05bd 0xf941ba8575074e) (w 0x15cc0bd817313b6 0xf9450687d70d26 0x2424349817b02e6 0x15220b9c17b07ca)))) (q (q (q (w 0x277c0b9417b930a 0x1a4e186817286eb 0x28e2358c4b50c45 0x227423d8ab714be) (w 0x86444386d1911a 0x28dc54685668dd3 0xf542b5476d8bb2 0x188c16b80070426)) (q (w 0x26163b684270c52 0x324060843b0949 0x298c02d806f0f22 0x14f447088ad124a) (w 0x261425784268877 0x1ba421d476d8eda 0x96412d89f30eda 0xa3c1d382d904a2))) (q (q (w 0x16412081f30456 0x194418b821907b6 0x225221dc3190c4e 0x2ac445a46d18da2) (w 0x68c36888a5115a 0xc5c1ed82190876 0x189c4f9876d0ca2 0x8ac128825904b6)) (q (w 0xe9c16c831900b2 0x27cc0a189ed03e6 0x8ac12c825b0c4e 0xe9c16c831900b2) (w 0xfac18c884d03e6 0x5cc0a785750ae6 0x224221dc69306ea 0x185221dc43b0d26))))) (q (q (q (q (w 0x1a4c54346d18ca2 0x374311443b8876 0x10ec45046e982da 0x3ec4df443b8d26) (w 0x38425f476d86aa 0x26164c482dc8f23 0x5b24c4c5c10c65 0x224426884af0962)) (q (w 0xa340cf81a10392 0xc641158259051e 0x1f324cfc05903e6 0x188c06d876d132e) (w 0x1fbc4cf84cb13c6 0x8ac12c828f051a 0x18c402c81f30632 0x15d4349889105b2))) (q (q (w 0x1ba2265c43b02e6 0x13d452146e98c5e 0x36c0e486e98dd2 0xa3c14681a1033e) (w 0x8ac3f7825904b6 0xb6402c81f30632 0x7cc4f4888e81b7 0x13b44eb888e932f)) (q (w 0xe9c0f989970a6e 0x265e22d853d00b2 0x96c4cfc3190455 0x7cc34980db132e) (w 0x18c40b9857500b2 0x278206dc4cb0876 0x96444883eb0952 0x7cc18683190456)))) (q (q (q (w 0x14f42ba8059074e 0xb6421d863102e6 0x18bc35844cb81b6 0x67416b86e902c6) (w 0xa343f7812d024a 0x5441158259051e 0x18c40f9830d0632 0xcd4311428d85b2)) (q (w 0x132c1464335866e 0x5cc2ba8059074e 0x8aa146c0db0876 0x188c16b831904b2) (w 0x14ec276812b024a 0x133422d89d10a6e 0x267a16bc05903e6 0xa3412d88050256))) (q (q (w 0x1640f980db05ae 0xb640b9853d0aea 0x6d453c839881b7 0x19ac44383490706) (w 0x36c18683170482 0x14f42bb857300b2 0x10ec3188173029e 0x53e156839c81b7)) (q (w 0xdd20b9c3550f9d 0x36e2b9862701b6 0x9062b5843f0ad1 0x132212dc0270821) (w 0x6e41ce428d8952 0x5a40d042d7869e 0xb820d0c38d0266 0xcde3bb87050de2)))))) (q (q (q (q (q (w 0x162c11d87130299 0x1c411d437580e2 0x1f32265c58b0877 0x154c2be44cd81e2) (w 0x27143a245378b1e 0x15d629684ce8a77 0x1a4e2578529099d 0x1ac609b84b109a5)) (q (w 0x2352374c3b30981 0xd9412f46f1826e 0x11742fa435986b2 0x265e55d83fc900b) (w 0x1d6a4cfc5530af5 0xd5417149b18ece 0x1d124dcc0fb05c7 0x14bc2a847458ece))) (q (q (w 0x271629685508ecf 0x2944a649cb891a 0x64c0ac81570146 0x18d2051c1a7031e) (w 0xf6c2c040a58b82 0x158c29d863a834f 0x26e637689b88a77 0x1c423a3c75f0e8d)) (q (w 0xeb42b047119362 0x2746047840e9363 0x15f24ebc5d30c95 0x44426449db809a) (w 0x277623f84008223 0x15b2340c6810005 0x1bc20049e184d6 0x27a6055819e93cf)))) (q (q (q (w 0x103a4f5c0a90191 0x1c1438149ed87d2 0x27c623f86048e07 0x119a4f9c2690591) (w 0x165c2074a0d815a 0xf0c2b34a1b893a 0xd6c12f4a2d8baa 0x9641bb435b86ce)) (q (w 0x154c2bc436784a2 0x1b1638286c486ef 0x1f3250dc3e91435 0x85a51bc8a1069e) (w 0x85e0f8802b04de 0x17da317c5bd0c5d 0x16e42f945f78b72 0xfd61d383f48be7))) (q (q (w 0x15521f9c3a707e5 0xe9c1f845558756 0x12d61d484b487e3 0xf521ecc3a507b1) (w 0xe941eb43d5874a 0x8ae0f9822a87af 0x17d2116c1f30459 0x16dc2ef45f58b72)) (q (w 0x17862db85e08bbf 0x2012109c1f10425 0x16cc2e848058b72 0x173e2d985ce8ba3) (w 0xefa10ec1ef0439 0xe841de43bf8742 0xf761d183dc877b 0x17a21ddc3a10775))))) (q (q (q (q (w 0x7b410145e98b6a 0xb9e40d82e68407 0xa521c4df1541 0x19cc001467d8cfa) (w 0xe33d80028ce7 0x93a33dc6d9049d 0x1b7c12746d98db6 0xcae379832a849f)) (q (w 0x105a36dc719082d 0x1c7c20b46df8e36 0x105e39084168de7 0x1b0a271c73109c5) (w 0x1dec27146c38ef6 0xcae3b7832a89c7 0x1ad234fc75f0d3d 0x1c1436046b58e7e))) (q (q (w 0x1a8638286a08d83 0x1b6a33dc7690cf5 0x1dac33946db8ed2 0x1b663b586d88ce7) (w 0x1b1a36fc76b0dbd 0x1d9436546c78eca 0x1c163b287088d97 0x93a001c7550005)) (q (w 0x1ccc348424f8eaa 0x1a5639986948d23 0x19f235cc7330d71 0x1ccc379467d8e66) (w 0x1a5e37b86968de7 0x5a210c421002d 0xe9400b43a98752 0x1bde40e8016874b)))) (q (q (q (w 0x5a384c8cd002d 0xeac00b43a7874e 0x106e20d80168757 0x5a212c425002d) (w 0x231c00b471990a2 0x1c7e45e80168e37 0x5a390c8bf002d 0x236400b47319146)) (q (w 0x1cfe46880168e67 0x5a3aac8c1002d 0x232c00b475f9116 0x1da63d580168ecb) (w 0x5a3b5c8c3002d 0x1f4400b476f90de 0x5600a8426802f 0x109a3bdc81f084d))) (q (q (w 0x44213400b8016 0x109e41e877a8023 0x1bda2aac1f70aa9 0x20ec38441eb83d6) (w 0xeae0fb83aa8def 0x1c6a384c80f0e31 0x208c38f47199066 0x1c7e41387208e37)) (q (w 0x1cca390c81b0e61 0x210439f47319092 0x1cfe41587548e67 0x1d923aac8170ebd) (w 0x1e7c3b4475f906e 0x1da6417876a8ecb 0x5a3b5c8130edd 0x7fc17040178f8e))))))))) (q (q (q (q (q (q (q (q (w 0x1dee0ff85628edf 0x1f923d5c07b1435 0x10423e8c3470692 0x207624e85a1078e) (w 0x235240fc9a513f5 0x24ec0058011002a 0x20f639e86fa9067 0x214607d8347073a)) (q (w 0x18d2437c68d05b9 0x1bae0ff85c10dd6 0x222e15985c113e1 0x228e1a4834f0f95) (w 0x150c45ec4db11f9 0x207c37d48bf8a26 0x137c52b48c1873a 0x134a463c1c51187))) (q (q (w 0x290c47548cb823a 0xe72466c3db07ca 0x1d0c2af48d18676 0x27c607884bc91b3) (w 0x131250dc47b0801 0x85425e4a4981e2 0x29860788a57829a 0x2aba518ca310801)) (q (w 0x5322e1c5c308ee 0xae412f4a639586 0x11dc20b42bf857e 0x186c2694a6588de) (w 0x29d6076814c94d3 0x151a28fc51f0a85 0xe7253cc6030c9a 0x7b411b4a83855e)))) (q (q (q (w 0x18a419c4a8b83de 0x20cc12f815f059e 0x2a405680ab11aa 0x32404c809f013a) (w 0x2a3649d88450196 0x2a86258813501bd 0x2ac6082815f059e 0x23ac041807911a9)) (q (w 0x2ac4234847b151a 0x2ade3b185fe951b 0x29e63a0876314f1 0x1aa609180030d51) (w 0x3d40738abb8082 0x1adc0a6814b0476 0x12fa564c6d71516 0x1522565c4db01e2))) (q (q (w 0xbec44f4ad194ca 0x2b562c3892695a7 0x51a56bc51d0a85 0x1cda56cc0e7023e) (w 0x2b762a18adb953a 0xbba56fc5e30c05 0xb2c570c0e103f2 0x231444484c10ac2)) (q (w 0x1e441774ae38742 0x19342a1479193e6 0x2b4437185c5156e 0x24e4421874115ae) (w 0x2b5c56845c591a6 0x27cc0708ada93e7 0x7e40fe82ef0dc6 0x8642e286d7046e))))) (q (q (q (q (w 0xe04404813d05f2 0x136c1bc838306fa 0x71446989391086 0x171644f82cb121a) (w 0xbe454682870f21 0x17e4117813d0396 0x12043ca82cb09b6 0x1e460e288be850f)) (q (w 0x9ac41980ad018d 0x2740e5864b0a2a 0x27ce1f28930917f 0x97c45f861b09ae) (w 0x1404143838d071e 0x146c2918809027a 0x1e5456587e30f22 0x11a423d848111d6))) (q (q (w 0x1c044bd89830a92 0x19b42e2839b0df6 0x211426d85f90a7a 0x227c45b81c51276) (w 0x93c37a4287921a 0x2b8411e424f86ae 0xd5e51189cd029a 0x23f45698287124d)) (q (w 0xc351428795aa 0x38c0768aba8007 0x1adc0a6814b0476 0x72c3e740e38dae) (w 0xf8c20445c58f12 0x6ec28987e28d47 0x1e4638884008deb 0x138426885351065)))) (q (q (q (w 0x1b8c4048a65027a 0xc941a583810706 0xbec45b839d0736 0x234c49c88430e06) (w 0x133c28d8542864b 0x12a449d8555119a 0x134c09f88d4917f 0x259441983df0d62)) (q (w 0x1d0445f86230c52 0x143c3f183250e2e 0x1bd423d88eb0a26 0xc9644f82cb0952) (w 0x233629a85331065 0x22da546c13d09a2 0x1d0438182fb141e 0x2a32507c5230a8e))) (q (q (w 0x1522546c4a90a1e 0x2a344044ab78e82 0x227c37a8325141e 0x2352192c287121a) (w 0x1ac4269813f12c6 0x23ac44f86f593e6 0x12a419284df141f 0x1c82143c287121a)) (q (w 0xc960058011002a 0x100411e855b0c09 0x235255dc07108f6 0x134c311813f12ca) (w 0x227c16588bf0d62 0x2b2c47e84a913e6 0x249c56a8abb11d6 0x23541758960917f)))))) (q (q (q (q (q (w 0x227c35884d3027e 0x23f447584a913e6 0x260c45f84db09be 0x25ec5118a130e52) (w 0x1bec37e86ff0e02 0x243445b87e3073a 0xcec1b1836f0e2a 0xecc2004287850e)) (q (w 0x20c06542eb80e2 0x1e44f548bf8132 0x27ae23b854892cb 0x2aee02f81210295) (w 0x2b2e0f6855f1061 0x22da568c13d0fe1 0x2b961578adb95a6 0xa1a4c9c13b1325))) (q (q (w 0x17042ae428795ca 0x26ae09d89aa95cf 0x2352574c53509a9 0x2b6a575c8bf12ca) (w 0x26244a24adb838a 0x22dc326839a95db 0x260c2ff854315a6 0x1dcc3ba87030e52)) (q (w 0x136c56d8aed0eee 0x20ca326c9450b82 0x11ec55747738a22 0x4ec46a4aed89be) (w 0x4fc3784aef826a 0x2b6c5768a0e8de3 0x2b5432688fd0952 0x251449385c1121a)))) (q (q (q (w 0xc7a143cae5050e 0x8e218fc2ef0596 0x1adc02f814b0082 0x19ec372464d8dae) (w 0x1b6c39142b7856e 0x133a241c4830db7 0xe8430646e587ca 0x4dc39847238746)) (q (w 0x16cc3194a0f827e 0x98e131863c95cb 0x18da576c3b91479 0xc07f4af18682) (w 0x3fe0fc831e8007 0x2bce03380f50299 0x8e21ddc42b0775 0x47c3394af580e2))) (q (q (w 0x15e257bcabb0296 0xc9c0c84af987ca 0x19dc36e837b0732 0xc9e35481919576) (w 0xe6257dc07107fd 0x3340014afd86fa 0x2bfe01983a48007 0xe62580c0710299)) (q (w 0x532581c34106f6 0x1adc02f864d15c2 0x2b8607384be8c9b 0x98a582c5230a85) (w 0x19c11e426384ca 0x12a44c542018402 0x534020800284cb 0xe545823b0296))))) (q (q (q (q (w 0x2c1e0a687130479 0x53411e80e101fd 0x2bfe0f88afe81ff 0x1352584c13d05f1) (w 0x1b5c07f4b0b8a36 0x3fe11781430d6e 0x2c2a192c8b30649 0x2c3e08e8b0d87b6)) (q (w 0x48a588c37f0735 0x2bc414086dd0d4e 0x2b9454587030736 0x33436b823b0082) (w 0x1a9e35b814b029a 0x2b96264843d0a31 0x2c4e0568491018d 0x12442f583eb08cd))) (q (q (w 0xe9a58ac535015a 0x10b43194b17802a 0x2aec56c8a18885b 0x173a50ccaf30a3e) (w 0x25323a8c6f30ea2 0x2c0c5798abb15b2 0xa8c14c87030d6e 0x10b422486be9633)) (q (w 0x15242a1851f15e2 0xa6458c87410eee 0xd344a6442d8546 0x2bcc55d8ad906fe) (w 0x1adc1cd839d1606 0x11262a187410e06 0x150c581c9470295 0x134c28d811d1633)))) (q (q (q (w 0xd0457e4b1b899e 0xa6415186e095fb 0xd341c086be963b 0x8942bd4b1f8736) (w 0x4439f4b218bda 0x242648480150016 0x151c591ca150801 0x2c9e2f4864e964b)) (q (w 0x2ac4594c1cb15d5 0x2a92596c8091657 0x2bac0cd82c3057a 0x1ac3ca84a10396) (w 0x20243538ab1027a 0x254c486893b108a 0xe6c1bc834d0e6e 0x1c0c1ce834f0fc6))) (q (q (w 0xb0c5524b2f8e82 0x21140e58aeb0336 0x2bf435f4aa59276 0x1cdc3818aed1663) (w 0x292c3194b338e82 0x152424185cb0856 0x210c56688fd1666 0x2cc2525c8d31272)) (q (w 0x28c43a083b10e06 0xec628e85210a92 0x2bf6578897515f9 0x1afc03884730761) (w 0xab414c82a31496 0x2bf446989391086 0xec628e85210a36 0x2cc61cd8a050475))))))) (q (q (q (q (q (q (w 0xd3435f83810436 0x39c07a86370cee 0x1ac5648a630eee 0x86e57e871d0906) (w 0xe6c1a683811495 0x11e457686fb073a 0x2b342a488fd0436 0x24e442188eb165e)) (q (w 0x148428d894111a6 0x202409e83b10a3a 0x86e486889f0a46 0x1adc36b80e30005) (w 0x28c43a083b70766 0x18da001c0710a92 0x1bf44a983570676 0x2c7c1ce40e38df6))) (q (q (w 0xc23980e31497 0x4f41d8821b00e2 0x148428e85231012 0x234c49c884305b2) (w 0x2bf444f82cb121a 0x128457d88ea8007 0x17a4309844b089e 0x1b8c32787570bc6)) (q (w 0xab414c83950f2a 0x250449c8843052e 0x44c0c140e3869a 0x30c054819711aa) (w 0x12840e588cd013e 0x1ac4758795165e 0x1a9c558805b00e2 0x38c1cd83831012)))) (q (q (q (w 0x284c3f186330b7e 0xd34381895312b2 0x1cd439c833b069e 0x150c52c87410e6e) (w 0x227c3348afd0006 0xa1c4a0890d0a7a 0xe45b89270c62 0xc7c37d833b1449)) (q (w 0x2c7401380251496 0x12541e286f30816 0x8a441988d50852 0x12bc2bc857d0bd6) (w 0x4f426b861d0962 0x148428e85231012 0x210c117851b15fa 0xf9445b88d31272))) (q (q (w 0x185c250879481c7 0x23320cbc297055a 0x1284552840b087a 0x8d402d806b0f2a) (w 0x2ac417c8219044a 0xde41c18809027a 0x15643f181970736 0x19a4319834f0b7e)) (q (w 0x1c0c36b89530c6e 0x38c2a187410e6e 0x14f40a1889f0596 0xf942c188b70c62) (w 0x249c2c488eb1262 0xa1c4a0890d0006 0xf9c09f84d28007 0x65e25486f481c7))))) (q (q (q (q (w 0x137c47e88eb113e 0x2434001821b89b6 0xc7e38183988007 0x3fe38188d101fd) (w 0x13f441983eb1261 0xe5625484d70a1e 0xecc26a83db14f9 0x1b821d8c8eb11fa)) (q (w 0xe741be83810696 0xe541d8444f8736 0x146c2918809027a 0x249c2c48003128a) (w 0x243444f88eb00e2 0x1a6422880a6872b 0xedc0218673064e 0x1c0c2c48a311466))) (q (q (w 0x52c0a680cd0d8a 0x1c42a187410d6e 0x1d4c1be8b26864f 0x24c21d8c6df0d7e) (w 0x1aa43268a21044a 0x21141bc838305f2 0x1624469893b1086 0x33408e889f0596)) (q (w 0x1c435b814b029a 0xe640b884e2819b 0x53438180ed019a 0x23f2066c0710d6e) (w 0x3343f1851314d6 0xc9c23584730762 0x256415682990546 0x1cdc39a80ff12f6)))) (q (q (q (w 0x210c1ca85430e82 0x22dc14388d31272 0x249c2c48003128a 0xe62066c8eb00e2) (w 0x97a076c9cd0dfa 0xb0c15e8aa5071a 0x211425081cb15d6 0x3fe09e8ab11276)) (q (w 0x120c067842f02e9 0x1cdc0a385490d52 0x1cbc4bd86b70d82 0x3fc3f180f1097e) (w 0x19c02f806b0f2a 0x243446989391086 0x202444f83f71282 0x1e5415680bc82e3))) (q (q (w 0x1aa43f1803f01fe 0x5345798ae101e2 0x1adc350897b0296 0x210c2a487410e6e) (w 0x202444f890d11a6 0xee453087e2864f 0x24e43ca848301fe 0xe561fb894111a6)) (q (w 0x2ec35a803f0295 0x93c11e82670daa 0x19dc1be838103f2 0x3d41cd839d05de) (w 0x1bf434e80e101ce 0xab416c835714c6 0x17ac28a8832807f 0xf9426b861d0af2)))))) (q (q (q (q (q (w 0x140401f85831262 0x24e442187e306de 0x23f409e82cb11a6 0x53201fc945151a) (w 0x3c422780bb94e6 0x11e438e86f3007e 0x5c41938395055a 0x148c4048a8d11fa)) (q (w 0x210c28d85210a3a 0x250448688d31272 0x193a01fc89f128a 0xe0c56c819108a6) (w 0x1d0436286b70e06 0xa8c14c873512b2 0x24e44218297165a 0x193a0b8c7e311a6))) (q (q (w 0x1de4327426792b2 0x140441943278736 0xe5622383578a2a 0x20221d8c7e3128a) (w 0x32c05381cb0322 0x24e414b82990546 0x234c33b869b0f2a 0x233407f43b79086)) (q (w 0xe6c1c188090a2a 0xbbc1d88217076e 0x39c07887e306de 0x1adc3628add01c2) (w 0x12842a187410e06 0x19c02f806b0f2a 0xfc165894500b6 0x22dc001822f1282)))) (q (q (q (w 0x227c0cb88fd050e 0x3fe493890d019a 0x1d040b886b715e5 0x6420b8c2ad0f2a) (w 0x1adc3628af315b2 0xe0c327877f0e06 0x112c2268b2b1012 0x1e5425081710a8e)) (q (w 0xa5c15682990546 0x1f8c46989391086 0x8640fe823482e3 0xe0408e82f9049e) (w 0xe740a5837906fa 0x1c0c35b86d70736 0x5340788171049f 0xb642a187410d6e))) (q (q (w 0x23f416589391086 0x4f44044171832e 0x64434c80a68763 0x2cac4048abb15ee) (w 0xa6415187950942 0x1f8c1278297055a 0x5345798ae101e2 0x1c0c35b86c512f6)) (q (w 0x5c42a187410e6e 0xfc0cb88fd01fe 0x210c16c889f0596 0xc49388d31272) (w 0x22dc48682871282 0x233426a4003819a 0x86c001403f95de 0x1adc0a54003921a))))) (q (q (q (q (w 0x1acc5678400814f 0xe5698002819b 0x3fe16381d5073d 0x2b720b8c4a90dc9) (w 0xf94207419181e2 0x125441941978b2e 0x2b6c001421b8912 0x93e21684488007)) (q (w 0x10f41eb42878a46 0x4241dcc4c9076f 0x18ac325442d800e 0x111e2e58632885f) (w 0x11260388abf0005 0x502225ca3d0df5 0x10b426884cf00ae 0xa1c450444d8952))) (q (q (w 0x226444488150ca2 0xf7450983fc889f 0x2bdc50c870b0e72 0x1b42228cabb15e6) (w 0x193c1cd85e3052e 0x1ab44e689590dfa 0x11ac234859508a2 0x11462918b2508e6)) (q (w 0x2aec56c8af30ced 0x114622888968ab3 0x2a6c1c182871142 0x50c3f7844d111e) (w 0x162444c8889102a 0x112455f8301112a 0xeb41fe444d8006 0x46456784c90b97)))) (q (q (q (w 0xf6c0a583a70d66 0x1344267811d0276 0x14ea326c4a9085a 0x14ee0fe834d0b9a) (w 0x2b5c0ae84e30e69 0x1b8435f86b90a3a 0x14ec073846b08e6 0x29842c48a571462)) (q (w 0x2b2439784ba82bb 0x162457e815d0532 0x2c58a889682bb 0x226c01b87550a2a) (w 0x85425d40378a02 0xdc35482158296 0x39c07a847d0f0e 0x5744508a571462))) (q (q (w 0x2a6c53087cd1562 0x11340c2864d111e 0x205c44488990b12 0x2afc1808895102a) (w 0x2962226c0030892 0xc04443453b8a46 0x1136001844d0d33 0x296234dc01115fd)) (q (w 0x2c1eb469d946e 0x132408b869c8d43 0x504269469d9142 0x14e41eb845b000a) (w 0x14f434e84e5087a 0x506254842d0a36 0x19443138595112d 0x50644381430282)))))))) (q (q (q (q (q (q (q (w 0x1a741ebc43d0d41 0xf5c264469d9136 0x1d54287801087af 0x14d434e83d70232) (w 0x12a421681410a66 0x50644d88870a36 0x93c450838308a1 0x226444488150a36)) (q (w 0x1aa4053424f8b12 0x39c07a8741006e 0x5744508a570a86 0x2ac4592847d0f0e) (w 0x29843e6824f0fde 0x16240a0888f1536 0x221c40a88891132 0x113428d8301112a))) (q (q (w 0xde2248003157e 0xe62053c34f13dd 0x1474379414194b6 0x26d42bf415d8a42) (w 0x99c39a424f8bd6 0x12a434484c884cf 0x11261ed88ca885b 0xdc226c4df157d)) (q (w 0x260c50c40378006 0x179437e8701139a 0x2afa228c3270736 0x1934403468980e2) (w 0x1acc5678a431082 0x13441ed811d0296 0x2aaa326c4a9099e 0x1c4c0a5469d8b16)))) (q (q (q (w 0x10b456785ca8d4f 0x4740a585230d66 0x193426784d107b6 0x2afc34e868b0952) (w 0xe7419d8ae28c9b 0x1c0c564897b0e86 0xbae17587170e1e 0xc35cc3011139)) (q (w 0xbac18088948da3 0xc36882af08f6 0x11ec4d042eb8d3a 0x1b461c186b9055e) (w 0x193455f82eb0a46 0x1a6400180370d12 0xeb4592464d8006 0x1a2c35c847b085a))) (q (q (w 0x10b63448abf0d3a 0xbae00186d105d5 0x22d4528847b1649 0x2afc34e842d05d6) (w 0xc326851b0d12 0xde001844d006e 0xaee16082bb04bd 0x534175c9470a8d)) (q (w 0x11361f784d2885b 0xde001830f006d 0x1a62326cb230a81 0x29ec2004689838a) (w 0x45c08c80168d17 0xdc1878688802f 0xf9c58b40378006 0x9c42f0468987be))))) (q (q (q (q (w 0x5fc05f861105de 0x5fe18087ee817f 0x85e17782170305 0x2acc0c082bd018d) (w 0xb3c06a80bf042e 0x118423180790eaa 0x133c269840f0a72 0x45c27f85110d12)) (q (w 0x258c3e6889b102e 0x8bc29e84a10952 0x136c14340bf8f0e 0x22844448899102a) (w 0x2fc06ac887111e 0x5fc31283010ca2 0xe9205fc003006e 0x144426480150022))) (q (q (w 0x226c40b811709fe 0x1cca0c0c4a90f9a 0x85e49b80150022 0x19ac143c5130f99) (w 0x170c22845e18a7a 0xe0c26d8587055e 0x22744448899102a 0x148c443888f112a)) (q (w 0xc0405f85e108a3 0x29a05fc00302fe 0x221c45080a78706 0x7f44a645c38ca2) (w 0x8dc0ac815700be 0x47410c818f1662 0xf9410084d30afe 0x1bf444b86c31446)))) (q (q (q (w 0xe6c2f185e70df2 0x148c2c382af064e 0x222444c88150706 0x170c4438895113a) (w 0x189418084a902af 0x194406a418f82fe 0x5fc05f818f08a2 0x2fe0018301006e)) (q (w 0xe7206ac4a912c5 0xd342e4817f94b6 0x8de1f284d4831f 0x170e1ef8535099d) (w 0x134c27883c10d11 0x4d406f84c9159a 0x35425482cf0212 0xb3c4d58754859f))) (q (q (w 0x205c44d84a901aa 0xb3616682ee859f 0xaf457f825f1566 0x44c45f84110586) (w 0x205c44d87550106 0x1e420744f18942 0x128427883e70d33 0xf7c245840e89e3)) (q (w 0x1ae604185150016 0x1b464d183d90819 0x1d541f386df80f2 0x13c433585010d72) (w 0x13c644d81cb1562 0x103423483ad1491 0x298a372c4db081e 0xf9444b46f589b6)))))) (q (q (q (q (q (w 0x1bd402d86e50df3 0x223c27887cd01e2 0xdc29e8787059e 0x2fc00186250602) (w 0x5e0848016817f 0xe9c0fa8a0b084d 0x20c20744f18756 0xa4411546e58942)) (q (w 0x2ad237ac57d0af2 0xb3412f470b939a 0x2ac161803305ce 0x26406180cb0822) (w 0x171425080830226 0x2445987890f9e 0x1f3c28086b8859b 0x103a173c8b30f12))) (q (q (w 0x23a03cc0790942 0x1224269840f0092 0x50c2f0818107be 0x55c06a84a9045e) (w 0x136c22740d58952 0x1fbc06a888f08a2 0x18941808037110e 0x2d605f80b50006)) (q (w 0x35620789a3094d 0x35606a8457081d 0x101a0abc5bb0aa9 0x101a0c0c40f0052) (w 0x12c36843d987b2 0x225c37a857d000a 0xdc1178b1b0c3a 0xdc37c888f09b6)))) (q (q (q (w 0xb3c05f862500d6 0xc01b8301016a 0xe0c2918326816b 0xb3e08484c8817f) (w 0x20c1e284970811 0x16641808896889f 0xdc00180b50c4e 0xf9c09f84d4816b)) (q (w 0x125e25883a888a3 0x2d6001830f0169 0x155637280790e41 0x144c17386df0e41) (w 0x2ac43c485550cd6 0xb34173866a8aab 0x189c2aa83e7074e 0x22ba166cab11036))) (q (q (w 0x1c543f882cd0b32 0x6c40e281bb0a7a 0xdc05a830f0386 0x2ac06340378006) (w 0xc0400140b5857a 0x302001c0371122 0xe0c19340378152 0xb9e22c85f4859b)) (q (w 0x23aa2aac70d07b9 0xf6c26745c589be 0x111e4a984468bc3 0x8e0648023018d) (w 0xfca35cc3490c69 0xe9a2b8c57108ba 0x140c27b80d10016 0x18ba36fc0570992))))) (q (q (q (q (w 0x121c2a846e58666 0x1c4e1f286b08df3 0x1d5e23f87911115 0x276a3bcc72d0985) (w 0x17542b747918096 0x222e4aa85448fe3 0x16414885770459 0x232e05581988aef)) (q (w 0x2aba468c07b0751 0xfca4a6c2b30902 0x15224aac4d108b6 0xef23aec6030eba) (w 0x18f21dec3310e0e 0x36c2bd463d948e 0x154c2b447078af2 0x163c2a985669343))) (q (q (w 0x26d626d85429357 0x14da4edc4a909a5 0xecc4f84a198452 0x163c2a98706948f) (w 0x292e1f284069493 0x291a4eec06d13b9 0x4fc4ed4a4789ba 0xd34131839c94a3)) (q (w 0x298624e855084c7 0x1baa53ec5530c45 0x1adc0a34aa58692 0x2abe1f085789557) (w 0x84a55ac0fb05bd 0xf1c2644abb84e2 0x2b261f2840c957f 0xb7a1ecc18107b1)))) (q (q (q (w 0xe8451d4adb8d1a 0x2b8e24785509477 0x134a575c68d0e95 0x2762577c4d108b6) (w 0x126c30b41d183a2 0x2bde2cc862693b3 0x13224f8c4db13e1 0xab41cd4afb887a)) (q (w 0x2c6e2ca8626962f 0x134258fc58f0c4d 0x1352591c4cf00ae 0x12a45914b2587da) (w 0x115c2578010964f 0x103c4d184d309aa 0x189a025c04b00aa 0xf542b54b2b8cba))) (q (q (w 0x17762ee8212965b 0x264a597c1b10a85 0x6bc1cc49938a5e 0x10be2e9842e9667) (w 0x177a592c12f1649 0x12b455f427584ea 0x2cde0428408966b 0x2ce62ce83e50afd)) (q (w 0x2cee159847f0c05 0x1bf259ec2730bbd 0xabc3014b3f9426 0x2d0e1a482dc9683) (w 0x15f25a2c4b11315 0x16641f286f50096 0x25de4bb864e8097 0x32a5a3c5530095))))))) (q (q (q (q (q (w 0x2d2e24d8b49813e 0x12242d083c7080d 0x6fc1cc4b4d87be 0x1ec22b8408969f) (w 0x13425a8c12f09aa 0x18742b34b53895e 0x15ac55d856696ab 0x2cd25abc61d1577)) (q (w 0x266417c4b358206 0x2d6618688d29333 0x14e25adc4e50a71 0x1b2c10e4b5d883a) (w 0x2d86137821296bf 0x59e259816701bd 0xbba5accb591111 0x5438f4b6386de))) (q (q (w 0x1c7e47c80110016 0x135426883ef092d 0x23e60198212892f 0x1f3a5b2c56704da) (w 0x122c506436f86de 0x28060e28a00941b 0x2d9e07580fd0d01 0x2c00880150ec9)) (q (w 0x42434147658f76 0x124c0084b69895a 0x2c10b4b6b890e 0xd5431b4217926e) (w 0x2dbe09884d496db 0x2dc630c83690c95 0x20525a1c1ed1685 0x297c2004b73861a)))) (q (q (q (w 0x17a63a985e896eb 0x51a3a9c34f14b1 0x11ec51940ed81da 0x2dde2ca88349467) (w 0x20c42e0894f1595 0x7b40f78af4929f 0x2bd618088429597 0x267a5bcc3b30ac1)) (q (w 0x1ac0a6499f844a 0x4400a81ea96f7 0x83454f4b7d8016 0x2e062548abe96ff) (w 0xf525c1c55315f1 0x14d45be4b85887e 0x15225bec8390a66 0x6dc0a64b8788fa))) (q (q (w 0x2bd657a88149713 0x2e2e57a8b431021 0x2ab43cecb730f39 0x2d0a556caf51022) (w 0x19444238349138e 0x189a4e3caf51022 0x20524e3c9c716ee 0xc1c40a4b438616)) (q (w 0x271c5b9c819102b 0x2b2c26f8b74938f 0x253a565c47b00e2 0x20b456588210b4a) (w 0xeb42898507108e 0x38407784c90f8a 0x271c41f8af51022 0xb842c188290952))))) (w 0x2bd440881ed0c4e 0xf8b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1026920227352682521),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,959366236432547868),(17,7674638256168252850309),(27,53198639737299335484866695),(31,9150553446643297149060),(37,616564870247980526487073112232),(60,8892375589155761168519),(81,3189150858733221330172583010611119795462086660),(82,1711436585461653564),(83,562985689696952349),(90,72845455265533977341075596),(93,11843206029682604670984),(95,4058720581117305683999),(102,84930876147055783683063816),(106,594281344819665938696702656648),(109,1121523314164293729),(113,968389382095954055),(118,217897094246462164817825415188),(127,77380144655278989489987729),(136,959382182505652377),(160,4612172442925433061408),(167,11806208974137992675345),(171,15436906723),(174,14942340134597927993410),(179,8080475631340185878675),(184,1040453574143418569),(185,7084252354570109820981),(189,1445708812606111776),(191,4612172442925298745376),(192,1044949476249747589),(199,4612194960922630266912),(200,29319919509904113482833945),(203,8892371093253386739848),(208,8191196642473344655502),(211,1071983720075149383),(232,7416307274094698725521),(245,80273342496803),(256,89464348029139843910148101),(257,10773348923201055662084),(259,3481897),(265,810742502202318980),(266,26599504284276740992450568),(267,1080983771162443888),(269,1117025213370474697),(270,161631296610310),(271,70730683680981960566825122),(277,819750800968704134),(278,1035923583082487942),(280,1126024165952250003),(283,1040453574143320214),(288,1044961022799618212),(295,8892375605649039736904),(301,8560226109437798293637),(305,14020966716623856967712),(306,1040449725718405270),(307,194071185047614),(314,1135039063399170189),(323,139102516592668),(326,118211795779732),(347,2271892338242268744948661323317264),(349,8892384591956164354210),(351,8633945523490613641361),(358,4058707070318423572511),(359,959382182505652371),(363,11806479192864883712025),(369,11363757328497979400212),(371,131957436063918),(373,10367507070271575687200),(399,1950094376940568608),(402,981897982156210240),(403,4058707070319363227680),(405,1878035133500973082),(408,14351864145614343290884),(410,124258908332187),(411,209460522156052),(427,139104865599645),(428,8633945525139679756445),(429,9335106449725394895010),(432,9335106447525364908189),(435,1135011022027219100),(439,9334917296341484306460),(442,2292130184724220264900957787332628),(443,1071984270167023814),(458,139104865198159),(466,887298196832829572),(467,896305396087570564),(468,950348591616016516),(469,124804368744580),(472,1117010917370028062),(475,125357748953220),(476,8412674679794329354372),(477,11953868506667541897220),(478,2028429149014349121198275170451460),(479,11953940565911115702276),(490,954875284611965060),(491,579424855201015800836289790100),(492,70126110207823587592184006),(494,179225630400518),(504,963883583378350214),(505,1035941177416278150),(506,1035945575865442438),(523,15053020595190753755202),(525,923326993851793540),(527,15385039467768931754009),(528,932334193106534532),(530,986377388634980484),(531,119860593524899),(534,240188780625111979652970348552),(535,9445872508951535780027),(541,89464347903039054343880729),(547,229256563826765),(548,118211593429015),(549,176477522534468),(550,1040449725516660871),(551,923348437818286213),(552,999917328266616967),(577,2271892346101135253292025345753104),(587,8523395679379461947524),(602,981902380739747986),(610,29319698135461683722977300),(613,89464679944432381115809817),(614,819740899792855061),(625,227055460114458),(632,626461136084909589234153734276),(655,12986944727089064181791),(667,1121523316177813670),(669,4612122915973781258271),(682,224305607139334),(684,65968618583418611683618753857208967193),(696,1076488417469587590),(698,1013428127752904902),(699,131404995559591),(737,968389382498754719),(738,1117002665260949529),(741,99139185693987378546917384),(743,13429734148748914294828),(744,13429788193594314162220),(750,71637304344289428509073540),(751,1135039063399170220),(752,122060220809287),(756,1765472634030112814),(761,131957436235982),(762,131957436039342),(763,131407076245678),(774,812119194395110487953636663321),(791,138555311210682),(798,37782916796574630708477984),(799,250090486259217874363265220616),(800,11843206029682604687368),(806,257520848090868998546473385992),(823,250090487439863543224477097992),(824,8560320698775009263749),(825,14499438098204019703812),(826,84628054328766330044620822),(827,14647012050793696116740),(828,7379454324941129851014),(829,14352044302795457003554),(830,14942159955973048942596),(831,3318039),(832,15089733908562725355524),(833,7748447747163028619411),(834,64383048328718116948459667),(835,13023797650400015974408),(836,579421832775745762476176982148),(837,31435318319787285114552328),(838,3547445),(840,3318025),(841,123709756727494),(842,3318029),(843,3350797),(844,8560226109437932347527),(845,70730204155725630730969234),(846,1080989261941514281),(847,3481873),(848,70730573144651400432124101),(849,7674777890300112208007),(850,235299515310100),(851,10957762314144546209800),(852,19948530537359028045004804),(853,3514653),(856,118210789040275),(858,3514649),(859,3547417),(860,1711436585125814325),(861,89464237222577360865640456),(863,2150158270771006118241827568320546),(864,3547421),(865,3383583),(866,3547423),(867,3252517),(869,3252519),(872,70126110207819738898301060),(873,532377691032829511636802306080),(875,3547433),(876,14499618255385133416482),(877,12433582936723997425730),(878,14610298719827390726178),(879,4746640984655217755168260771561623),(880,14905446625006743552034),(881,15089914065743839068194),(882,138555311210687),(884,12544240882069075992596),(885,4612194980714644938793),(888,1117010917370028164),(889,14942340130748496445506),(890,70126220951332925597876358),(891,80273342496875),(892,9445746397715132653728),(897,3547457),(898,3252549),(899,9187550532977523703905),(900,756685010740740136),(901,1265547233580154912),(904,3023177),(905,1040449724912951443),(906,864776896871931929),(908,1026900988382969956),(909,900800198816596040),(910,14610298737421724516418),(911,981901280825409620),(912,864771401797632064),(913,99135643847059385534980121),(915,1135044007576961088),(916,3481969),(918,3514709),(920,1134987379439861884),(921,1080944183911415920),(926,229252201357332),(927,117657543164036),(929,3416421),(930,3449189),(931,3481957),(936,2271899778577775274351287710793772),(937,37782510954694209209368605),(938,100065357119620),(939,20771479603946579948140015055391563784),(942,279807698175895009308828893216),(943,126453636186244),(946,981897982155882520),(947,9445746393866908729503),(948,1008886589873487968),(949,810728206269186100),(950,68725181423645),(951,1387164214124421140),(953,1117012568651186333),(956,235850948968468),(957,107598382910851808959569961),(968,1044962122310688903),(974,16710393880),(981,8892371098750474723463),(994,93096733964805593698164761),(1000,1134992872366907445),(1016,8892375604549394137252),(1018,711649014467035166),(1026,131957435981998),(1034,16711688227),(1038,8892362091552025682056),(1039,1878056573977665577),(1049,136354073264332),(1054,176475643224084),(1064,3136239255646682480669),(1079,238048294379556),(1093,1715924790650994720),(1105,810733703222796349),(1118,1117009262330716185),(1119,62871559003799854209179781),(1120,30527775292244086824968224),(1121,12987016787980630360089),(1123,12987016787980630630425),(1125,57430433512784046031290513),(1126,1117015317564457119),(1128,63778253305456582278062212),(1130,136349240836228),(1132,1878060425221546020),(1148,887308094182588581),(1156,119861130412236),(1187,2892057),(1188,29319919509874975954862088),(1189,6383316631413488566420),(1190,279807093712985201993234776081),(1192,1387155418501259289),(1193,3416445),(1194,69521167673658758919274630),(1195,4612172460519766818848),(1196,3383679),(1197,56826191963905616159858828),(1198,84122774044702),(1199,1013428127551529110),(1200,959382182840926341),(1201,959382182841196677),(1202,62871559003799854343397511),(1203,1387141674135953433),(1204,981885336094474395),(1205,8744567407048492089396),(1206,1157564209166024768),(1207,8633945526239057166495),(1208,3416349),(1209,18135842811238431550767116),(1210,3121473),(1211,33249039131139350811099168),(1212,3449141),(1213,3416405),(1214,194069708578884),(1215,8560329705973257527465),(1216,8560329705974398525606),(1217,3514721),(1218,2398355985748044578848),(1219,11843246596168339816480),(1220,208915598811237),(1221,1040449725517078678),(1222,3449173),(1223,1013428127752511638),(1224,1535780805153521696),(1225,1013428127148531847),(1226,279804976653788186213557207060),(1227,107900466719729889510457352),(1228,792336940066679315466660741152),(1229,12138353934861957513224),(1230,2292152472179321693110489315483668),(1231,8781695141208258961583),(1232,1062977070912282788),(1233,1044947826982305928),(1234,3416373),(1235,1384601),(1236,2793781),(1237,1121526065091354820),(1238,1013428126947205270),(1239,16711860288),(1240,1603389776219381796),(1241,16710533144),(1242,12986944728738130296857),(1243,72845455256526777146785932),(1244,15643401971191922327581),(1245,3121461),(1246,209460992057364),(1247,68723503702036),(1248,68723033743380),(1249,68723033743385),(1250,9445746393866909114528),(1251,16712081443),(1252,562982942327210004),(1253,9445818456958974943392),(1254,3449113),(1255,124259512500402),(1256,4706034071859358359526735292186756),(1257,7822320299543811006504),(1258,169335864131637),(1259,9445872513900143747260),(1260,77380144848956864352092305),(1261,118211795796118),(1262,812122821762932697843544301585),(1263,16711360564),(1264,8449626707038779580580),(1265,138555311251631),(1266,7822320306140880773172),(1267,812120101089506725772176728081),(1268,67102393539577835217404049),(1269,12987016787981637361696),(1270,8560329696077853819015),(1271,562985691710455840),(1272,12544222866020157857817),(1273,136353871896775),(1274,954873084379930713),(1275,7822320290747717984280),(1276,68723503702052),(1277,1387164214594281513),(1278,1715930838636208164),(1279,136905305366640),(1280,711652310518341665),(1281,2531625),(1282,2629929),(1283,8560320698775009566884),(1284,1017933926738911410),(1285,1139534965237235890),(1286,71939277553794800009076881),(1287,9298127387684947132540),(1288,1441205211434975263),(1289,3449161),(1290,2892105),(1291,2109610787560398836092710112460808),(1292,9187519006128649724039),(1293,812122821762973238486863740936),(1294,89464348029142593159110694),(1295,623994323983129723818510745796),(1296,9335106447525834768546),(1297,3449129),(1298,27985420348),(1299,23690453052),(1300,4612122915975123664928),(1301,5111761502069798697521240633606277),(1302,8892375604550803497161),(1303,30528956009983188136435744),(1304,257520847869472037016313266184),(1305,279805884528870629689478348808),(1306,9335097462319832735940),(1307,1135007172125007933),(1308,89464680070542517336350758),(1309,13134550210372281212969),(1310,229254080667716),(1311,1121465031054565400),(1312,1126024165750956215),(1313,99136086609449551411879961),(1314,1531272257522278429),(1315,12544240880419002884121),(1316,1121527164602982497),(1317,8560329699926614810820),(1318,13134536684180303421481),(1319,1715926989271638089),(1320,968391031162069127),(1321,136902151143476),(1322,2398355985748044546068),(1323,26599504284276740992434184),(1324,4612122919274195419168),(1325,176480005750844),(1326,3514697),(1327,2695465),(1328,9445818456959444656288),(1329,3247009780535071506440),(1330,123314603042287727034376258),(1331,15975276702193544232968),(1332,138003139313814),(1333,1531279404549447753),(1334,810733700538114069),(1335,208915598516293),(1336,574473397570256365454434672660),(1337,2629913),(1338,84628054144112147782762501),(1339,3247009780535071522836),(1340,8762280754662050493778749854973984),(1341,180875569045572),(1342,1126026915805282482),(1343,250090487439953631162359160857),(1344,67102393593621030745907350),(1345,11806425149670160670752),(1346,1040442028197314612),(1347,127007083520182),(1348,84628054184646193696653329),(1349,1333122667527872547),(1350,9335169512216416673951),(1351,8412616116498780954676),(1352,68723839246356),(1353,562996687028002841),(1354,29319698112917294421278728),(1355,136902621012040),(1356,10330856773201741160468),(1357,1026930678417760325),(1358,229254080667668),(1359,9335097462319832473764),(1360,7932901679850289528979),(1361,1531272257522278425),(1362,4612194980714980483113),(1363,217897094246408121622296969236),(1364,58035080926042198404038681),(1365,15975276702193544249364),(1366,169341501480995),(1367,8781695141208057831625),(1368,968373436358566035),(1369,8633927506343123763357),(1370,1387155418501259293),(1371,1945608371244236832),(1372,2531609),(1373,70126147164355531113824388),(1374,139104932995304),(1375,1031441426750709908),(1376,1337624618223345684),(1377,154487289978900),(1378,574472489769213077312093102117),(1379,2924841),(1380,8560329699926145007752),(1382,122060220833942),(1383,3481929),(1384,7932964743439010234398),(1385,16644579509),(1386,1117018059497611305),(1387,1585320401255989280),(1388,84628054382804577703632915),(1389,238048294379540),(1390,3579091737048841977876),(1391,13577880060690558484528),(1392,1531272257522049043),(1393,9445746397715132317841),(1394,76170591758968490734878868),(1395,13134644792564009181252),(1396,968387732626989206),(1397,2924853),(1398,1878056575856975949),(1399,118211594543254),(1400,208915598417979),(1401,84628054382809525573066757),(1402,1482787),(1403,140754200355017),(1404,8781695141208057897161),(1405,117112082899092),(1406,68723839295520),(1407,108312969494662),(1408,84628054328766330044620820),(1409,13023797650400015990792),(1410,1585320401054203935),(1411,2109588490735310581555671108583432),(1412,7932955736241568268447),(1413,118210788769887),(1414,118207567093831),(1415,118203875909655),(1416,11806208967541325561887),(1417,72845418376549429549342860),(1418,8892371093253319286929),(1419,11806208975237504303121),(1420,29319919509874975954878472),(1421,140754200436967),(1422,122105418783587037975224354),(1423,140754200355045),(1424,8892375605650314944687),(1425,122060220809351),(1426,999917328669024391),(1427,122060220833927),(1428,614081131044552415654418989201),(1429,136905372795105),(1430,574473397570472581674774593668),(1431,12986944728738331615257),(1432,257511175503540295367743766536),(1433,11806208975238779363353),(1434,1031441426146336915),(1435,7674750867053080682629),(1436,8781690628810659405990),(1437,111225344864159680946511889),(1438,1135039063399170237),(1439,2695489),(1440,111225344864159681416273961),(1441,16711491619),(1442,1040449724912681107),(1443,616564870247994037285955223720),(1444,62871706577752443885592712),(1445,72845344589573134576918664),(1446,8892362086054467592393),(1447,11806353092076257116189),(1448,64987400661665223802036359),(1449,122060489285782),(1450,1062977070777917636),(1451,70126147096801536703266948),(1452,1253443),(1453,123160269275294),(1454,1008928925903593630),(1455,218256145440774),(1456,810740302977540228),(1457,9334867750697129189524),(1458,584377824689863841435209760933),(1459,123615801299355078483943430),(1460,959366236768223379),(1461,8634089656273023344775),(1462,208915598319645),(1463,999917328065290393),(1464,9445872506202622533789),(1465,16710631459),(1468,13134550210373489336356),(1469,84628054184646193696636945),(1470,1004420928095117347),(1471,9335097462319832539309),(1472,1031442526463664276),(1473,8781695141208259223753),(1474,1067469673342738564),(1475,12986944725438790107153),(1476,84628054130599149541924872),(1477,169333179818019)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2687887,get4 s2687887 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2687887 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f9c09e8b7d1599 0x714287839b0706 0x1bfc3e28653105a 0xc6c4148a8b040e) (w 0xabc117814315ea 0x2e2c42389c7107e 0x26aa3e2c8151032 0x20d41e387e78c8e)) (q (w 0x162c31388311042 0x211c3e285830b0e 0x20fc40a88191716 0xabc5b947c5938e) (w 0x81c4e3883f1516 0x14da3e2c7c50dda 0x9941f28b4705ee 0x162c4188821106a))) (q (q (w 0x20e411787c50b0e 0x1f164e3883f1052 0x1f14406cb431019 0xf2c0f5479d8f3a) (w 0x2d1c50c86b1081a 0x16c410883507ca 0x8d441885830b16 0x8bc1578a391516)) (q (w 0x20440f6883903de 0x271c41f882915ea 0x1ae20f5c6ed040e 0x7ac40641ed8b82) (w 0x2ab441241eb96e6 0x2d120f5c1eb0f3a 0xcc1ea41ef824e 0x79425185508f3b)))) (q (q (q (w 0x7ae0f588428f8b 0x9d23d4cb590f51 0x1c8c3d44275888a 0x2fe0da80be888b) (w 0x1d5a0c7c2ab031d 0x6ec0c847238b0a 0xc4368419189b6 0x22c3ca46d1881a)) (q (w 0x5434d475790ca 0x203656888868d37 0x1e721dec1eb0779 0x2bac2b0479d887a) (w 0x236439b481185c2 0x18da40ac5c11186 0x13426a4819869a 0x4d424b48218092))) (q (q (w 0x209600980070a5e 0xe5a414c3e50d25 0x2a416c7770e06 0x28a418c499091e) (w 0x7ac19840a383d6 0x19ce0f586728663 0x19da340c1eb0d01 0x7ac33e467783d6)) (q (w 0x1b860f586e08cfb 0x1b72371c1eb0dc5 0x7ac33d46dd83d6 0x1b660f586d88cf7) (w 0x1afa354c1eb0d51 0x7ac58e46bf83d6 0xade0f582b6906b 0x2d9a2acc1eb0ab1))))) (q (q (q (q (w 0x165455e41eb83d6 0x20fe42e88651073 0x1512421c3831665 0x17ee291864f0bf6) (w 0x218c2fd850d10b1 0x1f240d78383107e 0xe6c1a4834710ce 0x1bec39b877d1086)) (q (w 0x2b722fdc1af0706 0x215441fc0f709b6 0xd2431b48478a26 0x1f244238867129f) (w 0x254c29181af01de 0x211c3e449c78bf6 0x6bc1a4834710ce 0x26944e382df0a46))) (q (q (w 0x116c5ad45fb8bf6 0x211e26984a909a2 0x1afa4e3c5911705 0x150a154c4830552) (w 0x6d41cc87011306 0x1ed2545c5230706 0x7fc4c24aad861a 0x269e4d38acb90ca)) (q (w 0x23f4423c4a9108d 0x23ac3df84d90262 0x2b4629e89c70b8a 0x227c56889a7124d) (w 0x17124d3c90d1262 0x8844d387bf1672 0x227c56889271596 0x22824d3c90d1262)))) (q (q (q (w 0x223c3e6851313de 0x29543d280f701de 0x2a2c4d3830b0632 0x6d4291864f0bc6) (w 0x238a565c1850706 0x136c26f88f51702 0x7fc48f830d0f6e 0x2b4642e8897120a)) (q (w 0x9941f282f70afd 0x240c0ff885695d7 0x2bae2cc8aea95eb 0x23822fdc5fb0f41) (w 0x17ec0ff87b509be 0x17ee5248aeb061a 0x7fc47984d911c1 0xbdc4c549d393a6))) (q (q (w 0xf94383857f0c3a 0x29242fd89d30b32 0x21340ff88948bf7 0x2b445248af50bf6) (w 0x2b2c52a898501c2 0x193c2f18a8b134e 0x6d42918383030a 0x17ec18f877e8bf7)) (q (w 0x184218fc1b50706 0x1a3a2fdc27104d2 0x11ec30143318662 0x2c00887688c23) (w 0x105a347c917002a 0x14043b2477f8d02 0x4dc26849858a2a 0x10dc20449a78962)))))) (q (q (q (q (q (w 0x274e1e08afb004a 0x2a2e42a84dd10a5 0x1f52565c4dd11f9 0x7cc10f47d581de) (w 0x265e4cb855c843f 0x5b606e84f302d9 0x15f2568c1311599 0x2ad2111c22307de)) (q (w 0xd1c55a4b1d934a 0xebe1d7877e956b 0x16020d3c219034d 0x7fc11e477f8432) (w 0x16dc2de864a9667 0x2ce607b81488b7b 0x159a2e4c5c90d7d 0x95447cc56911f2))) (q (q (w 0xe6a2dbc5bb0b6e 0x1b8a5a1c383035e 0x1ca5a2c33d068a 0x7141cd40738662) (w 0x2d66038823c8663 0x24b25b3c2db0739 0x16e42dd8b738e0e 0x2dce5b9891696eb)) (q (w 0x189c2dd85b90cc2 0x2df6183889a96ef 0x16ec2dc865316e5 0xc2c44d45b98c4e) (w 0x226a2dbc5b70b77 0x16ec4304b738602 0x2dcc43f83490dd6 0x16e449f8b771166)))) (q (q (q (w 0x2dd448b865d126e 0x2dcc2db45b98c4e 0x1cf22dbc5b91246 0x165449645b981ee) (w 0x24b249bc5b7126e 0x2ec1ce4b758b32 0x293e52786328177 0x239a343c6871185)) (q (w 0x1c044c188c316ea 0xcec3dd81c5073a 0xabc2db86250b7a 0x2df445985bb10c2) (w 0x2dcc1b947bb926e 0x9543dd89170a1a 0x16dc31285bd04ba 0x20b4052425596fa))) (q (q (w 0x2a945b9887e84bb 0x24fc2db858f1246 0x22cc2dd886104aa 0xfca12ac93716fa) (w 0x954496437380a6 0x954186889a84ab 0x16de33d874c84ab 0x12122ddc67d1069)) (q (w 0x4cc34244858db6 0x15222dec4ad05a6 0x19cc373467b88e6 0xad615a806900c2) (w 0x180a342cae10d51 0x1c420046db8bca 0xe041be86e08dcf 0x1eee3468ab48e9b))))) (q (q (q (q (w 0x24ea416c0fd0ced 0xd8c1b7425584aa 0x8f413d821c86c7 0x1ac11e436f8472) (w 0x21fe0b0819890c3 0x226e2cb849d080d 0x1b72459c597080d 0x8a42be48e796be)) (q (w 0x248e364836e922f 0xb9214dc29b0db9 0x1b72496c1fb068a 0xa6a153c2a7053a) (w 0x14343ed429b854a 0x14343e942a59222 0x24ee1a182dc926f 0xdee1bd837f0db9))) (q (q (w 0xdfe48a850d0fbd 0x159a49fc02b16c1 0x176c1094b5f8b1a 0x2d7e2a98b5e8bb7) (w 0x21e443d896b1102 0x97e12a825e92d7 0x28aa4b7c25512dd 0x9541b04a2b84aa)) (q (w 0x2ace12a8ab286c3 0xd6250fc255143d 0x9541ad435984aa 0x288612a8a2086b7) (w 0xafa005c2550015 0x95400842bf84aa 0x5612a80148023 0x1a821ebc25507ad)))) (q (q (q (w 0x95415d46a184aa 0x1b7e12a86de8577 0x12a344c2550d11 0x9545a3404b84aa) (w 0x2d8612a8b6a968f 0x1a6a418c2551061 0x95410f469b84aa 0x956005876a843f)) (q (w 0x239a5b5c2af0c09 0x543aa48e78502 0x543984b738016 0x121c5b0800b16eb) (w 0x443af4b778926 0x9525bec00b002a 0x15a212ac0150022 0x2e0e2d182050bae))) (q (q (w 0x2e2e00580150e11 0x2e3643480f70f49 0x2dd201ac0990069 0x1b8204cc00b0022) (w 0x1e8a5bac33d068a 0x2e3e536879901f6 0x97a2b1c5c10ac5 0x1e921c6c38f071a)) (q (w 0x126404c44cd899a 0x2e2e0088b8a9723 0xeba5b9c01116e5 0x3d434043af876a) (w 0x2a0412f43b581ce 0xaec1cf4a81871a 0x4e409988d49727 0x2e5e402857a972b))))))) (q (q (q (q (q (q (w 0x2e663f180f10f7d 0x1c8a5cdc59b10f5 0x2a7a391c3b300da 0x17b42bd4b9d840a) (w 0x2e7e27d88328bdb 0x123e24784991065 0x20ca24cc1c7170d 0x17bc3094b878a62)) (q (w 0x29ac23d89908bdf 0x49609287548c27 0x1d8a309c1bf0c25 0xc45c249918e06) (w 0x17225c2c56b0ad2 0x142c00a45c78b8e 0x26441cd45c989f6 0x1f2c1b4886a9743))) (q (q (w 0x1c2e385814a9747 0x287a066c0cd0295 0x2b3c1ff4ba587aa 0x2ea628687ca974f) (w 0x15ba5cfc50b173d 0x17b25d5c5d50786 0xfd210fc25f043e 0x2eb6206841108aa)) (q (w 0x49256dcadb0e5d 0x71c4a641258252 0x16de2db85ce8253 0x25360e184810a91) (w 0x70403682b30175 0x2ec61c782f8975f 0x20ca533ca670e5d 0x97a5d9c4f90a12)))) (q (q (q (w 0xbe430f82d10bda 0xc3444b4bb5871a 0x225c57b888c976f 0x1a2e1d6868a9773) (w 0x2a225ddc47d13cd 0x70c5bd4a898386 0x8f436582a6977b 0xe841d7436f86de)) (q (w 0x1cbc346876e875f 0x294e1878a52977f 0x15fa5e0c5a50c4d 0x2bc12f4bc38bd6) (w 0x2f1621e83d4815f 0x1e762b3879d0ad1 0x2f1e2a985d30b1a 0x176e2b385db0ad5))) (q (q (w 0x2f261e582110ad5 0x185a5e5c0550af9 0xaec1e1869b0912 0x18642b485670c52) (w 0xaee2e989d7085e 0x15f2145c28b133d 0x168415d442f972e 0x1a6e55c82e48577)) (q (w 0x28d255cc3e11785 0x17ac5574a358786 0x23e41348568955f 0x275c30c879c9787) (w 0x1e762cf85d30ca2 0x26824ebc38d033d 0x122c06149a18b1a 0x2f3e3ac85fe979b))))) (q (q (q (q (w 0x207c5e8c6fb072d 0xe46129839097a7 0x225a5eac5e3017d 0x10b25ebc5e31492) (w 0x26725ecc1c500e2 0x8945d8499d838a 0x2f6e1ea85da9763 0x2ee03881b90175)) (q (w 0x83c54f4bdd868e 0x2f861508b7497bf 0x265252fca5f1435 0x13cc25a4be38372) (w 0xb44520833901ba 0x496095812481bb 0x2ae2095c5a11755 0x165c55743398b2e))) (q (q (w 0xe861d083bc89e7 0x25aa039c7a900e5 0x137439143bd8c62 0x171e2d985c68e47) (w 0x2c722c2c5851029 0x194c57b481586aa 0x2abe2848b7292d7 0x1e9255cc58b125d)) (q (w 0x53258ec3190616 0x2e1a5d5c1c100da 0x27a4540452b8a56 0x8644cc49e9871a) (w 0x124c243800a9333 0x2f960dc8146970f 0x1e625f3c1630335 0x1c2a5f4c1bf038a)))) (q (q (q (w 0x1f1a385c06b0382 0x8f23e3c79f01e2 0x1fc0aa4a5f94be 0x2f360568bcc97d7) (w 0x2fb643480fb0f99 0xf525f7c5e7064d 0x2682201c403086a 0xeaa5b2c55316ca)) (q (w 0x2fc600880150016 0x2fce425858910f1 0x1b823b7c9a50edd 0xcf41a2874d17de) (w 0x1dbc5e74bef97c2 0x6bc4044bcf8b0e 0x2fde01d821c97eb 0x2fda5fcca39047a))) (q (q (w 0xd1414086d90d92 0x191c2b34281867a 0x172a364c3c70c4e 0x143c5c545cb87b6) (w 0x1dbc3574bf789fa 0x2ff64a3814697f7 0x10b234ac6950dc1 0x249a5ffc07108f6)) (q (w 0x2ac1ad4c018ede 0x300e112825e86b7 0x1d341cc8be10735 0x3016056819e97c3) (w 0x143c4194c078a62 0x2e9c3594c0989fa 0x2e9e5d5806d08fe 0x19c2155c2ab0e99)))))) (q (q (q (q (q (w 0x25fa605c5530412 0xe724bfc3ab074e 0x2dd2155c3990556 0x92e5f082ab0496) (w 0x14da155c1070ed5 0x9841ce4b97972e 0x3002130c34505ca 0x17c42c04be18b22)) (q (w 0x4400a83a49803 0x30361e983cd084e 0x248a607c74d0661 0x86421d46738ce6) (w 0x2d9e5b3823c9247 0x1a74474858711c1 0x30462c586e68d3b 0xe741cc837d1069))) (q (q (w 0x1c0c36b8b669827 0x13f4287825496cf 0xb401480c2982b 0x11be23786f2982f) (w 0xb9260cc0a90185 0x2d5455f4a039406 0x2d562e983c70b42 0x2d9200fc01f0405)) (q (w 0x2a22101c5d30b1a 0x1b44754a898d6e 0xd1c3e64b658f2a 0x16a43134c1b910e) (w 0x1a6e34d814c983b 0x30861a38c1f81de 0x103a4cdc99b07fd 0x34408d4c238912)))) (q (q (q (w 0x6e40ff8c20984b 0x30a621383a8984f 0x67a55ccab911c5 0x11ac20b405380a6) (w 0xa641cd4c2b88e6 0xaf412f42998702 0xd8e1b18ba2985b 0x16c2033c06714e9)) (q (w 0x7e42b6856f0aa6 0x181411e83ad0b7e 0xfdc158806f13ce 0x3cc07286808b63) (w 0x169c1e3840a93cf 0x10e421a85668817 0x13420344a5894a 0x4e417c404d8822))) (q (q (w 0x122424a800a8273 0x29d612384108b4f 0x19e2430c2b110c1 0x19e606580c7008e) (w 0x15b209cc2290271 0x22da5d1c21107a6 0x8f2617c6510cb2 0xabc50d8b6b0ab6)) (q (w 0x1ca4567820708f6 0x6fc1a388c08ab7 0x1c044cc84ca9437 0xabc35986b5040e) (w 0x2dae098898a9333 0x30c61f2859d0af9 0x2042619c3490281 0x20460ff85890766))))) (q (q (q (q (w 0x4400580150ded 0x30de4088920986b 0x24e261cc4a9099d 0x21f261dc899061a) (w 0x144c3ef4c37986e 0x1f7e07b80ef11ee 0xe240cf835b01fd 0x6042d4893886b7)) (q (w 0x11441ef89a70dee 0x30dc42f4c3d891a 0xc2c55e83010b3e 0x141447b80f11272) (w 0x30ec3dc889906fe 0x241c61e88e50a7a 0x4740a44c379132 0x21f41578bdc987b))) (q (q (w 0xc2c18088b110be 0x13740788939060e 0x14f41bf850511ee 0xabc3ef8bce86ff) (w 0x217c49088b110fa 0xc2c5e083070602 0x16d42d989390ca6 0xdfc47245b58f72)) (q (w 0x1ee461b89350b6a 0xdda1bfc8991876 0xc0443e43778bd6 0xfac61c88f71526) (w 0xc1c458893d1256 0x30ec3dc837f1272 0x1a821bfc899120e 0xf241e783d309ee)))) (q (q (q (w 0x30e459386df0dee 0xf3e41d84a9159a 0xecc306830b10bd 0x24aa2daca1309ba) (w 0x16d447286a187ca 0x16cc319877107b6 0xc041a4887c8b6b 0x16d62da893c8fbf)) (q (w 0x1f7c1c181af0281 0x22c20a0c93d0b66 0x5060a087df860e 0x16d426a813d1006) (w 0x4fc24b892a8b6b 0x1bde4d3883b0dee 0x7e441dc4430ad9 0xc0443e80f705ca))) (q (q (w 0x1ae41a487770d1a 0xc04183887d1162 0x2d4c30e8c3507a2 0x504401813d131e) (w 0x23dc2da89210dee 0x24f42d989a7079e 0x241c61d87b91272 0x30d21e7c37f1132)) (q (w 0xf3c2dac4f90a12 0xe0c619437f86fe 0x16d40a043cf835e 0x14b440189390f72) (w 0x241c61d837f0a5e 0xabc05f41419132 0x16d6180893886ff 0x146c40181b11631)))))))) (q (q (q (q (q (q (q (w 0x134c267811d027a 0x7143ef46f78952 0x22c40e28a628fbf 0x1bdc47b80f7060e) (w 0x24e443e885f00e2 0x1bde49c830b09be 0xc2c42f807114c5 0x21f447b80f711ca)) (q (w 0x148c401813d159a 0x248647284df0a36 0x284c52188391269 0x217c2a187391256) (w 0x217e1ed84df0616 0x16cc42f89571279 0x1f7c472892109be 0x1bde49c88e50dee))) (q (q (w 0x148c26a813d1005 0x3dc0a348038a36 0x11845ad485f89b6 0x5c41328aeb027a) (w 0x239441f88f691cb 0x1f7c35088031256 0x16d443e89390dee 0x30ec3dc8141122a)) (q (w 0x15e20a0c899120e 0xd5452c45b58b32 0x12542fb85fa8d43 0xcaa2fbc2510832) (w 0x19744a1432b82b2 0x9441c847b9923a 0x154c35c85bf11f2 0xe5c37d889712a6)))) (q (q (q (w 0x2a9444a82af06f2 0x1eec3bb4391909a 0x15ba3efc7cd0c6e 0x30c1e9802b04ea) (w 0x301c0568153024a 0x1c0c1ce81bd0f0e 0x153c31b8b730eee 0x1f7c44784f70a06)) (q (w 0xabc3e687d103a6 0x228444e8aa5112a 0xe0c4f7402b909a 0x1fbc0e9c1a9024b) (w 0x197444e83910056 0xc5c3e688a11126 0xc4c18686250632 0x1842015c9df0fa2))) (q (q (w 0x10c42e743918b16 0x17042c385fe8863 0x15e402c822a8fbf 0x264430048038af6) (w 0x239617b857a907f 0xbe234ac695012d 0xc1c486405980b2 0x241e1ef84ce91ef)) (q (w 0x1c435d827b0479 0x141447e427b83fe 0x23aa495c3071243 0x23e249ac4b71596) (w 0x241a137c56904de 0x6dc53149078a5a 0x3dc035850d0fc6 0x1e5449582fb1106))))) (q (q (q (q (w 0x3dc40841b7860e 0x123c4e28bb29323 0x13e432d81b703ce 0x24c20dbc8f7060e) (w 0x1ac0a286af17c2 0x79c0c088830f2a 0x4741d482fb0346 0x241c22889a70aa2)) (q (w 0x14b4243895f07be 0x196c2868bb31732 0x21940db8935108a 0x24ac47b83070606) (w 0x123e0c083a8836f 0xf7c4838451134e 0x1efa32dc52d090e 0x300a0dbc307036e))) (q (q (w 0x23de2a9858103e6 0x226a37cc52d0df1 0x85c5be83a50d12 0x226e00880150016) (w 0x16020dbc305036d 0x133a495c4cf0c3a 0x6dc44f49c58c3a 0xe9c1d484ce94c7)) (q (w 0x2d6e2968ae29633 0x135426984ed0a71 0x7600e84bc89db 0x1d0435b80f5029a) (w 0xe925e7c73712f6 0xbe25eec13f026e 0x15e25f0c2cb172a 0x2bea601c5530b1e)))) (q (q (q (w 0xa842414c338c42 0x4dc06f429f853e 0x16c206fc4b105a6 0xd1c18f448388fe) (w 0x30d61aa86ea8b63 0x15aa61bc3471329 0xd2418f4c3b8b1e 0x31061a48396987f)) (q (w 0x1b9a621c1c1029d 0x2a3c438884b17e6 0x7dc2be46e790e6 0x20ac1f28c4583e6) (w 0x312632e8b1a988f 0x1d5255dc59f1575 0x3c0048013061a 0xabc3844c4b908a))) (q (q (w 0x2e5e2c78b96989b 0x26823cfcc4b0f3d 0x17642b649a18ba6 0x313e25784269897) (w 0x1afa416c0eb1059 0x16845034c5188e6 0x2db2629c1f703e2 0x146c2f049bb9376)) (q (w 0x315622a83f28bc3 0x9060fb81f10481 0xe6a5d0cba10c21 0x7141578a43167e) (w 0x1d360ae874c967f 0x16041f58c4f09e1 0x7cc00780090026 0x31345d044f183ee)))))) (q (q (q (q (q (w 0x4c004875e9743 0x2cfc3844c4d801e 0x15ec2c0859b07b6 0x7cc00780090026) (w 0x2e8259fc79f03ee 0x2400985830b36 0x2e863cf81c5001e 0x178c5d088051889)) (q (w 0x95c2fc8c4d167e 0x2c243f44b3f908a 0x7d400983830eaa 0xde40f9800f0012) (w 0x4c004873f0fd3 0x235259fcb3f001e 0x3c0048013060e 0x243aa8b3f1036))) (q (q (w 0x10ba59fc013001e 0x7dc0f988370b32 0x4c2fc88d504ae 0x2cfc411800f0012) (w 0x1f1c5b188129047 0x7c40fa80e101ee 0xabc58347c78286 0x19ac3134b07838a)) (q (w 0x4c1838754967f 0x10ba5b1c00f0012 0x95c0fb81f30bf2 0xecc26e8996885f) (w 0xd3c1778017104e 0x1c840f881f50676 0x1c400780090026 0x204c3f4825d0f3e)))) (q (q (q (w 0x1c8415785c1154a 0x3c004801316c6 0x212428484f0802f 0x160c1ed8571002e) (w 0x166c38485990e36 0x20bc5cb8719085e 0x7cc0fb82571046 0x3c00480130bf2)) (q (w 0x13743e38a76802f 0x1544413811d0346 0xb9c2968c3909aa 0x1e7c32982570bea) (w 0x7d60f981f70b02 0x2a9440983010ea9 0x3c00480130e42 0x5c0fa884916c6))) (q (q (w 0x16642cd871b0e12 0x17e45cb8719085e 0x20bc12b81f703e6 0x3c00480131046) (w 0x24009875f1056 0x10642fa4017801e 0xacc0e0839c83e7 0x95e0e08b7a83eb)) (q (w 0x97609e838905f1 0x24007801711a9 0x4f44f4400f8026 0x1fd429784ce802f) (w 0x3c1d483a7035e 0x13c609689ac885f 0x15c626981310ea9 0xe9c212842f0eca))))) (q (q (q (q (w 0x3c1d4841b0842 0xea41d384d2885f 0x6d43b2895d001e 0x1094217868f038a) (w 0x10be007841b0842 0x160438d869d1245 0x178c51185b51806 0xe6c19386fd0ebe)) (q (w 0xe9c1d585f9055e 0x166c4bf469d801e 0x146c34e87090ebe 0xe9c3fa8383099e) (w 0x10be217800f0752 0xe9c217813d09a5 0x23543aa800f0752 0xea41d38570885f))) (q (q (w 0x106c21787650ae3 0x10be00784250842 0x1a7607380f50cf9 0x15f42bc82910be9) (w 0x1c660388b388e13 0x108421783070649 0x1d54007841b084a 0x1094484842f91aa)) (q (w 0x1c6e007841b0842 0x2c8a3e3c26913c1 0x13d400a47e98a52 0x1fd62a983eb0c46) (w 0x208e5b484ad0669 0x209e422838d17c1 0x2a0a415c10f0991 0x6e431c892392ea)))) (q (q (q (w 0xf841ec4639869e 0x71c0a7495d8b32 0x1a9e353823c829f 0x30821bbc3eb06ed) (w 0xf1c5ab497f8372 0x14cc5a949ad957e 0x11f40bd814e93c3 0x29de1578c4082f7)) (q (w 0x12a4019802f0991 0x139422d8c0c9673 0x2d8e254849709a6 0x2dee2bc8461099d) (w 0x2e8622e846109a9 0x2c361fc8b0d0a81 0x2f8603080410295 0x2a5e5cbcb0de9))) (q (q (w 0x15d2610c51109fe 0x654065457587d6 0x3bc1714195818a 0xb3e25682ce85c7) (w 0x31361a781bd0739 0x30ea627c52916a5 0x136c2ac4c3b8aa6 0x19d626f86748ab3)) (q (w 0xe82415c3c91055 0x2b8402f80710866 0x19c0a68179097a 0x3c435a86ab0e5a) (w 0x3c62d48abc80cf 0x295a0d9c1b3162d 0x20d458843a1971e 0x11cc23586f30d7e))))))) (q (q (q (q (q (q (w 0x2bc413185490a3e 0x1adc4a987010e82 0x173a379c6af0d6a 0x11ec53586331032) (w 0x254c4bd874f08e6 0x98c1bd839a9623 0x2c442a487410e06 0xdee4a98af1106a)) (q (w 0x1cdc2a4851f1855 0x48433e868106f6 0x156456c8af30cea 0x1b821bdc1c50de6) (w 0x146228fc29902ba 0x15222acc4190846 0xc2c434468189b6 0x1a241ef800a8dc3))) (q (q (w 0x15406c848e8d13 0x1c245d08b7b08b2 0xf9452485530a6e 0x106422c895c80ab) (w 0x952247c5b50e12 0x16d62728457086e 0x151c379c9470ce9 0x2c4627b825495b3)) (q (w 0x21a258bcb1f10f5 0x4c44344c2b861a 0x2e6e5cd884a98af 0x95262cc59510f5) (w 0xbdc4344c5b8a02 0x2fc2f18c5d8afe 0x3186370884a98bf 0x18742698c5f055e)))) (q (q (q (w 0x21ec2cc83e5091e 0x21d407888810aae 0x318e4428871096e 0x21e42d2805510f5) (w 0x21d4078881318c6 0x294c435888510e2 0x319630e848e98c7 0x16641f2898b00aa)) (q (w 0x204c434813d10f6 0x21c425b887501e2 0x15663187ed110a 0x194c631caf710f5) (w 0x21c4442805510ee 0x14cc34484d280ab 0x4f4254850f159a 0xc6c409887518cf))) (q (q (w 0x2214438805510e6 0x21dc62f826498d3 0x25ac2cc8a8510ea 0x1544398871110a) (w 0xabc63487ed10f6 0x21c444280f11102 0x294c4ef886b1096 0x126c05a40558dc2)) (q (w 0x4ec09a8b18950b 0xeb41de4b19892e 0x221453389f1148e 0x212c02a807109be) (w 0x2e3c2fc81bb0dc2 0x22021dec7cb0286 0x50c5c783bd0d0e 0x212c02a807109be))))) (q (q (q (q (w 0xef63e581bb0dc2 0x133c08e83db1335 0x285a4f8c4a9159a 0x27c428d8ad90892) (w 0x137c440858b08f6 0x212c254805500e2 0x46a533c8750dc2 0x20e443d4c5f800a)) (q (w 0x21cc3e581bb14ce 0x1e8a1dec885077a 0x299e43a83bd18ae 0x12a45338aef1829) (w 0x21e2533c875110a 0x1d742f18a490c26 0x22042c5847b055e 0x21cc4f2887b1072))) (q (q (w 0xc5c43581bf14ce 0x22143e583bd0f46 0x1b84425805507ee 0x184e5358878877b) (w 0x2924309851310e5 0x1d7439b85e312f6 0x162c1de88850a92 0x220423d86e11096)) (q (w 0x25f4586461380aa 0xfdc547847b0b16 0x299e4bd8a6a92fb 0x292443c897d0e1e) (w 0x1b8442588750bc6 0x1f9c58f497d80aa 0x260c58683ad151e 0x2d043ad87611426)))) (q (q (q (w 0x144c096887312fa 0x7140da87a30fda 0x21d41fb88850c26 0x15423d858b077a) (w 0x1b844258881055e 0xfdc28989e48c27 0x1574563823a8fcf 0x15fc2df82970432)) (q (w 0x18562ca860f0c2a 0x25f62f5851518b5 0xef43f388390c25 0x1b9a309c88500aa) (w 0xf6c387861508d2 0x2dc42df8997147a 0x21e45f98a8f0e0e 0x16543ce897d10e6))) (q (q (w 0xd8c3f383f70a26 0x1e8c03883bd02de 0x184c4358655062e 0x1b844258055110a) (w 0x1b9c5478a7a86c7 0x1f9c1fb851310e6 0x21ac18b87a3077a 0x11ec37088850c26)) (q (w 0x2c7c02a83631102 0x2214309886b0caa 0x4b409e831a86c7 0xd8e1b1887a877b) (w 0x2a3c26e850d0741 0x212c03883f710e6 0x6e45d443a18f46 0x294c43587a30742)))))) (q (q (q (q (q (w 0x2c7c31385050b36 0x21dc4ef865310f6 0x156442805506c6 0x13ec5ad850b04a9) (w 0x18e43e5436383c2 0x1704391878506c6 0x228c52d82d686c7 0xd8c43985070f96)) (q (w 0x21ac4ef87a3055e 0x318402a88790b82 0x2c6c43d4363962e 0xd8e1b188810743) (w 0x241c12a461394a6 0x1c2230ac4a90a06 0x16645a385530cb6 0x6043b546e787ca))) (q (q (w 0xc6c09f81370a9a 0x189c4c584cf0cc2 0x1b84373848f0c3a 0x166441483e50c2a) (w 0x21c44ef85f91026 0x185609e8acc8a9b 0x21a2373c3ef14a1 0xf9443d47e7827a)) (q (w 0x265e513854092fb 0x1d044f8868110e5 0x19d456c86b70a36 0x27962c584df00e2) (w 0x23e24f8c59f0c4d 0x294c4414a278b7e 0x279623d89e494a3 0xcd431184f50c5d)))) (q (q (q (w 0x11c6238854094b7 0x34c26884ef0c45 0x35c31140d381a2 0x34c26484e916c6) (w 0x2d7a069c5530952 0x29ae60680d78baa 0x5c41f285b5080d 0x2b1e5fe854894f7)) (q (w 0x135a586c00701a5 0x18433b4b17827a 0x7340cd4b5f80d2 0x2aac3bb4b63827a) (w 0x2e3c08e81b90c6e 0x2d4c43987cb1146 0x277c3d184f709f6 0xd8c4384aab80aa))) (q (q (w 0x21d45558255090e 0x21ac44184370b6a 0x21ca555c54f14a2 0x121c61c887109ba) (w 0x25f44384b7188aa 0x13dc267887309ba 0x16d45b8825509ce 0x220c4ef87a3086e)) (q (w 0x2aae43b88751556 0x206436c85c70bd1 0x114c1428af10c66 0x254c4ac81930c9e) (w 0x1d0439b87350d8a 0x64e29183830a8a 0x64c142c7e70fd9 0x4b45a94453823a))))) (q (q (q (q (w 0x115461c85168bd3 0x114a22ac4370846 0x154270887d10da 0x115412a84e709a2) (w 0x29444358875086e 0x15431884690b6a 0x114e555853d1106 0x6d43d185e90fd9)) (q (w 0x29444358453038a 0x14f443a845504aa 0x220c02a86311556 0x193a229c4370b6a) (w 0x95222ac5230706 0x139e40986891846 0x143c1e38689080d 0x74609681d08a2f))) (q (q (w 0x16d629181b10a8d 0x154c2c882910af9 0xa462f985f507ca 0x23422f9c07b0811) (w 0x2e845064085810a 0x1b6620c8b5c8d8b 0xdda40cc0551105 0xf41ee43778b1a)) (q (w 0x5a01ec3f90802 0x11ac2a040178396 0xf8c20548d18a42 0x146c50b440b80fa) (w 0x283626984d107b6 0x21c250bcc2b1105 0xd8e528836318c6 0x318c43889e51735)))) (q (q (q (w 0x1e8c0e286271102 0x474528886b142e 0xd8c43b83a1159a 0x151c2ad873a93cb) (w 0x21e426f847b00e2 0x166c58f88711096 0xe84440887b0b32 0x21dc0e289e50a36)) (q (w 0x1e8c313858306c6 0xd8e528886b142e 0xd8c528854b0cd5 0x2c421d0c0550c62) (w 0x133c56686df087a 0x12a440985750742 0x18c41b18a510cd6 0xaaa1d0c87b00aa))) (q (q (w 0x3441d342ab822a 0x1b7e61c8b27159a 0x1adc0a6807118c1 0x21ac0e285430e82) (w 0x21c24f2c4df14a2 0x146c26389e514f6 0x197443b8a170f46 0xe8443d859506c6)) (q (w 0xe0c14244c781c2 0x21c445184df01da 0x2b340b882ab023a 0x15407084c7164e) (w 0xd8c32e8877038a 0x29444358a170f46 0x1fb2076c3a110f6 0x228c434813d0a76))))))))) (q (q (q (q (q (q (q (q (w 0x21c412a84df09fe 0x30e4566817107d6 0x285c3d181c500aa 0x3172142ca5110d6) (w 0x954577845b0bd6 0x3b457d828509ca 0x197443b887b0b2a 0x3b625483630742)) (q (w 0x2cba0b4c1691541 0x3462f42858a46 0x3b607688828557 0xd8e39b897b1489) (w 0x9921d0c2930be9 0xf52263c3c917ba 0x1ba2220c02d0882 0xe1c43f49e592f6))) (q (q (w 0x1dfa1c3c1cb057e 0xabc5a0823b0bc6 0x1ec407787d68eff 0x6fc3a9487f90ea) (w 0x47c09086768ea7 0x29ee1f489168cef 0x2512550c4b3139d 0xe842bd4aab8602)) (q (w 0x1a0a588c0dd05ea 0xa4c17c4b2f85ee 0x2dc6112899f16bb 0x541f88a2d1621) (w 0x15f417c845d065a 0x186c00682cb0aa6 0x12cc06c84b1095a 0x177c279801481b3)))) (q (q (q (w 0x15a421f83d5065b 0x3741af82e90ad6 0x186c12980070aa6 0x37625984b1095a) (w 0x37417a80d90af5 0x28b41f840d98aa6 0x11744028137002a 0x342be857b05f2)) (q (w 0x36431183330c5a 0x37612c85530596 0x15ac2b4843f0659 0x2cbc08482ed170a) (w 0xcd4315862d01ba 0x154c12980d90c46 0x18e44a040d98596 0x1f8c45b87bf10ca))) (q (q (w 0x4040828aab01bb 0x175c17782fb0602 0x2dfc2b485bf04e6 0x884112825f041a) (w 0x36400982cb0aa6 0x15a42eb83a08203 0x2dc417c825f05da 0x36400982cb01a2)) (q (w 0x4042bd857d08ba 0x9cc17741018aa6 0x2432084c20d0ad2 0x97c5b88301026e) (w 0x4c06c81010212 0x2102009c2cb0aa6 0x3660f8800f1342 0x29ec1d241019092))))) (q (q (q (q (w 0x4242b58031170a 0x4c1658553041a 0x886180890c8213 0x9662b586710749) (w 0x2352139c71b0e65 0x964174c2110602 0x211212cc5530026 0x245a12cc2590602)) (q (w 0x17ac2ef42f587de 0xbbc2b4800b06be 0xe940188aff07a2 0xba42b5432d8aa6) (w 0x42412f8a09065a 0x15f42bc8c45044a 0xbd412c80130596 0x177a174c5530442))) (q (q (w 0x188c11285ed0c8a 0x2c50484af04be 0x15a45c283d105de 0x4241d382110ad6) (w 0xbd412c80130596 0xba41f583e50aa6 0x90459640138442 0xf94009800903e2)) (q (w 0x88417a825905d2 0x3c42040098aa6 0xccc2ec862e8027 0xbb406f4109883a) (w 0x16342c789408443 0x12bc50542418012 0x2c1e88c4a84b3 0x256c3f142e98422)))) (q (q (q (w 0x68c0dc88090676 0x1c0c1cd8b43072e 0x24d403883fd0e2e 0x1efc43288eb055e) (w 0xbb61d68441116e 0xabc5a18a0516b1 0x1efc43288eb1012 0x8341c6832d916e)) (q (w 0xde4176856d03f2 0xbec17f82f90bb2 0xba42178137002a 0x160c165855304b2) (w 0x4c2c9858f0b22 0x242b983db0b1a 0xba612083eb07de 0x1a0c31181650c5d))) (q (q (w 0x154c09b84b1020a 0xf4441d41658596 0x154c0b283a70422 0xfbc004858d0026) (w 0x3744a24165883a 0x15b4176c5bf01bb 0x4dc1d3821107a2 0xb2c2a982f905f6)) (q (w 0x163400985930b1e 0x5941f780090ae6 0x163c176433385d2 0x594004858d0b26) (w 0xf442b6416585d2 0x1b9431142ed8422 0x594176842f0962 0x10741f782cb0aa6)))))) (q (q (q (q (q (w 0xbec199824105d2 0xbb615780ba82cb 0xbb2199c6411505 0x22dc3f18b99126a) (w 0xbb63df886511d6 0x154c00584af139d 0xcd60b283eb0596 0x12c43fa82210ad9)) (q (w 0x154c19a842f07aa 0xfbc00485910596 0x372110c1650482 0x44c06e4241820a) (w 0x2cf41778241074e 0xbec11085bf0aca 0x164c2c782cb02ca 0xfbc004858d0026))) (q (q (w 0x163c17f88fd05d2 0x163c48640dd8012 0x374110c00902cb 0x15c09983a681bb) (w 0x844106838d05f2 0x26640a642418596 0x13a4221800a85d3 0x9040b543359746)) (q (w 0xf34084856d0a22 0x208c17c87f509ea 0xcd41d3813716d2 0xfbc1f584a90c46) (w 0x154c2b980dd0442 0x242c680130596 0x1cca084c6b101bb 0x110c59e416b885e)))) (q (q (q (w 0x8445d182ef0c86 0xbe423083a08443 0x4fc11484d70b02 0x46608c82208483) (w 0x90408c810902d5 0xb2c2a984a90c46 0x42606e80090b1a 0x466106836d05dd)) (q (w 0x97c47b822516b9 0x242c680130596 0x424486416b81ba 0x17d2084c0090b1e) (w 0x37a110c62f0846 0xbe206fc4b114b6 0x5aa120c5810742 0x37a19ac35d06d6))) (q (q (w 0x9ca06fc2cb0aa6 0x592082c1050226 0xcb206fc00901be 0x8341398229104e) (w 0x16442c181f90422 0x164c17f858d1282 0x59617d80090b1e 0xbbc19d833505d9)) (q (w 0x164416580df02ca 0x16344a0810911fa 0x242c7859305fe 0x6bc32040df85f6) (w 0x2e7c48d420d9686 0x2acc2f88333038a 0xbdc19d858105da 0x4c165855305de))))) (q (q (q (q (w 0x24d42c6894101ba 0xbec45b810911fa 0x219417f87bf00e2 0x16442c788eb0b26) (w 0xbb606f811d0012 0x8443538b9517e9 0x37c08e82ed03f2 0x16344a082af0b06)) (q (w 0x22dc08488fd126a 0xbfc3df807105f6 0x163c475859310ca 0x15b206fc0090b22) (w 0x17fc06185bf0882 0x178c0f08049009e 0x1f8c2c0891b020a 0x864234847b03f2))) (q (q (w 0x1dfc5ac82d70f2a 0x1ca438084830876 0x1acc35a8207159e 0xabc2a9811d0292) (w 0x1c447e89351282 0x13e07088eb10ca 0x1f1a176c0e11585 0x27420c80c707aa)) (q (w 0x160441385f505ce 0x44c08282290152 0x1e5440487e31762 0x2eac0d181af0372) (w 0x38402782ed029a 0x1efc49a807101be 0x23ac45b894505fe 0xb2c2a988fd10ca)))) (q (q (q (w 0x163c2c685910b06 0x42406e80090b26 0x143448d404f85f6 0x1c417440dd838a) (w 0x6e406e87e281bf 0x219416580e101be 0x16344a088eb0b26 0x24d402782fb116e)) (q (w 0x163c47e82ff0f7e 0x37600485910212 0xbbc31184b102c9 0x4640b5835f0c56) (w 0x2434165855301ba 0x13e004858f009e 0x47409e820d1011 0x243449a8071009e))) (q (q (w 0x22dc17f82af0f7e 0x23f443288eb1282 0x164c2c7858d0b22 0x2617d81090012) (w 0xaaa027cc0d0acd 0xaaa06ecc330a22 0x37e25584c909fe 0x303402785dd1875)) (q (w 0x1322082c58f0aa6 0x23c01287070c3a 0x101c20684a10c12 0xab462641098b2e) (w 0xf0424a84108227 0x5960f38b5a8233 0x15a20b5c0ef1711 0x7dc0f885d30b42))))))) (q (q (q (q (q (q (w 0x20ca007c00f1082 0x6720f3c4f70a06 0x314c009419d82c2 0x7de2c98c0a83e3) (w 0x17a2174c52f0c29 0xb540b442ed8a66 0xcb60eb8c0682d3 0xaea199c4af0fd1)) (q (w 0xfac5bd42bb8cb2 0xd7626e8718866b 0x27a21afc38916c5 0x154c5cb436b8396) (w 0xe5e213889a86db 0x26721d0c41912b9 0xab4385442789be 0x936126829e885f))) (q (q (w 0x2ffa14fc4df17b1 0x137c56c443b89be 0x5ee0e3817a8907 0x156a126c24d0551) (w 0x6d40c942a98b12 0x30c14480b28327 0x3dc44240b38196 0xd2451242898f82)) (q (w 0x35e1e180d68967 0x119a0b3c2d302cd 0x2c13944e9891a 0x17c4173840689eb) (w 0x156e2cc870707c2 0x15aa2b2c35512cd 0x26022b6c5910796 0x2caa2c0c5530b22)))) (q (q (q (w 0x10dc3b345938b3e 0x17a65af86dc8bbb 0x17b60e286f3118d 0x2caa30ac1c917cd) (w 0x10dc2a8461b8b52 0x18ae18588a08aa3 0x219a320cbdd09a5 0x1624599462b8c56)) (q (w 0x191618688a08c87 0x152341c5030131 0x22844c886a78602 0x19143e0862b11da) (w 0x312449946f39252 0x2b04321470b9286 0x288c32186a68e33 0x1c2c1578b430dfa))) (q (q (w 0x1c9c48782e91016 0x228449486f311fe 0x1f0431588ed00e2 0x2449946f38c8a) (w 0x2ea399c8a10de6 0x1dfe3f287d101de 0x51408e8aef0d05 0x141c3f284f701de)) (q (w 0x6bc5a186fd139a 0x243c25482e91016 0x23b40388733110a 0x1c9c15786450f82) (w 0x1a9a341c62b1142 0x3062353c4dd0efe 0x14bc41083ed1722 0x287c0568c1687db))))) (q (q (q (q (w 0x1d9c28586250132 0x2741f687311062 0x13544d380170c3a 0x4f4297898f189e) (w 0x7040d787971016 0x19143e088490346 0x26645086f30e4e 0x4f44c786211611)) (q (w 0x2d0c1cd880b06f2 0x53410c86b50e02 0xc04144809906ea 0xabc2fc80710d4e) (w 0x137431588a10e4e 0x1f04476868311fe 0xfc438440998c8a 0x26604c890e8513))) (q (q (w 0x2644a187b913e1 0x101a04cc53d0de6 0x2ddc30e81810c82 0xf94414865b0e12) (w 0x26445088490b32 0x243c499870b0bf2 0x10640028ba48133 0xfb62a987090dea)) (q (w 0x2de2315c2ad1661 0x2644a246418e8e 0x14bc58c4645923a 0x5344f286ae8d07) (w 0x1cb43ba86328d4f 0x1552374c5c10dd2 0x1c44a443b5876a 0x2bf4435455589be)))) (q (q (q (w 0x17340bf46f394a2 0x21ca0bfc2a3069a 0x3b443a434d81da 0xfa434c45cd90e6) (w 0x1d2439684ba8d33 0x13742e085870aba 0x21c454789df0f46 0x20622aec8190aae)) (q (w 0x1c2e2c3874315ce 0x21d4393c5991495 0x11a42ae870b075a 0x1cce2a688748e17) (w 0x220c2e6855d07ee 0x146c4e2476790f6 0x21d44da870707ca 0x178c3b38877038a))) (q (q (w 0x1c2c39b87590fbe 0x166415788190f46 0x21ec44185cd0aba 0x1a02385c88313be) (w 0x1ccc43b4681838a 0x260c4ef87a30d02 0xfdc38586050ec2 0xabc44185cd0aba)) (q (w 0x21ec40c85c10b0e 0x1574528886a8abb 0x173632e86128abb 0x22042d2855d10f1) (w 0x14dc2e58c3a8c0b 0x8ec5ac821903f2 0x172e0388a131446 0x2f0c13781e10cf1)))))) (q (q (q (q (q (w 0x16fc3c284690ad2 0xabc2ff8b3b0c06 0x212c2c5855d10f2 0x2e3c45180ba8bff) (w 0x294443580550f96 0xb0c61646038f46 0x21d42e688708c27 0xf4461d45cd8c36)) (q (w 0xfac5408255041e 0x2c64601899f189e 0x178c29783bd039e 0x1d6c5a185ff0fda) (w 0x172c2a9831b0dfa 0x162c301887b0b1e 0x21ac409884b055e 0x13742e6888114a2))) (q (q (w 0x21d4076887310e2 0x95637089df0f46 0x95443c855d18c1 0x21ea12ac5cd1102) (w 0x173444083f70a9a 0x1e8a12ac25510ea 0x153643884df142e 0x26ac2298727151d)) (q (w 0x25ec25d83ad10f6 0x255c2a185bf0e6e 0x21dc18687a3038a 0x146c528886b04aa) (w 0x154076887310d2 0x17362ae888088a7 0x114c26d830d0f45 0x95443b80ed10e6)))) (q (q (q (w 0x139c2e6445390d2 0xf2c01483c510f2 0x1354257831b17ba 0x2944409897d099e) (w 0x277c22986e11096 0x294412a8b3e8b9b 0x4aa2ffc0550c62 0x21ea12dc49504b6)) (q (w 0x8343f646039876 0x4741de82ad00d6 0x139c2508b530f0a 0x96c30180270822) (w 0xc6c4d384510ed6 0x136c2e684531096 0x294443585ff069a 0x1e8c12a88770dc2))) (q (q (w 0x474544420d93be 0x1a043c28b530e82 0x11a424a84a10d12 0x212c4098411081a) (w 0xd3426d85cd08a6 0x1b84528886b0bfe 0x277c3d1825510ee 0x1d0428f89b484b7)) (q (w 0x1ad435b84470e02 0x21b443e814b0d5e 0xd340e2817f09b6 0x21dc528886b00aa) (w 0x25f426a434d84aa 0x96c02d834d023a 0x154379820d10f2 0x71437084531096))))) (q (q (q (q (w 0x95443b89df0f46 0x1812106ca5110d6 0x1b84425820d0b52 0x21e42c7887a841b) (w 0x2204370884b0aba 0x13541ed8a7e84b7 0x96e62c825a869b 0x21e454787e70699)) (q (w 0x3b4439837b0fda 0x2944435887d08a6 0x95443b854d10da 0x83443889b300aa) (w 0x147a1a6c6e11096 0x26d433d8af104c6 0x1cb438187370eea 0x21cc0e2872f12f6))) (q (q (w 0x21b4435887d01da 0x15412a88770a9a 0x212c10688711366 0x21ea131ca510dc2) (w 0x83c1c682f901b6 0x12ec1d68b570ad6 0x1354310861d04c6 0xd3418d83bd09a2)) (q (w 0x3b4439837b0fda 0x153412d89b30286 0x212c229820d10e2 0x21b443e88130dc2) (w 0x21ac02a825510ee 0x281a02ac87514a2 0x3b630e8b57004e 0x1d6a106c66b163d)))) (q (q (q (w 0x178c5a082558b96 0x162c157847b1492 0x98e04e89b684b7 0xd361f5852d16dd) (w 0x159c1bdc443143d 0x11460858bea888f 0x2592229c6591725 0x87a273c2c70942)) (q (w 0x15362a9862d1706 0xdca02ac0551105 0x232c1ac437388be 0xd622aec1cb02fa) (w 0x29ac192438b8716 0x1736263840c8ad7 0x11322ffc44d04e5 0xd8c2a44603825e))) (q (q (w 0x18b608a89608c0b 0x2a5a32cc0f7137d 0x19e64ff865f183a 0x2b720d6c1ad0289) (w 0x26ec17146818a46 0xf942f982728dc3 0xf8c20345f383de 0x66c231819887c7)) (q (w 0xbee17d805488c7 0x1bce09f813704e5 0x1c2e2cb83e50301 0x1cce02a8a6d0fa9) (w 0x15de114857713a1 0x4dc5ee83a7080d 0x165c6234137827e 0x1d9e5e285668ec3)))))))) (q (q (q (q (q (q (q (w 0x1e1c0eb854f0195 0x90c3bb870303ea 0xf3c1b686b90fde 0x94458e8b1f0cd6) (w 0x16fc5c18275113a 0xd24102856904d6 0x163c2a98b9d1142 0xc54443831100aa)) (q (w 0x15a41e685de840b 0xf362c785531876 0x34c5b98443009d 0x117444882230e36) (w 0x154c11f85370af6 0x7dc44e88170b1e 0x15a432383cc8447 0x2c7c2c785530446))) (q (q (w 0x191c2ef4223840a 0x154c61d8569087e 0xf361028b1f0b1e 0x1b45ba815d0859) (w 0x10a40628787175e 0x191c2b383d50882 0x136c44684a508f6 0x22444498c31038a)) (q (w 0x2c7c44c88890ca6 0x227418a8887163a 0x88c4478319171a 0x91c104831100aa) (w 0xa5413c845d048a 0x8fc2bd8537100a 0x9162a9858f079a 0x210c3f786831121)))) (q (q (q (w 0xd2417289a50df6 0x82412288a10cd6 0x223c5c683cd03f2 0xc6458f88170446) (w 0x221c1888055163a 0xfbc4484209862a 0x14dc31182d50eaa 0x7dc11f854d0956)) (q (w 0x17ac4478569009e 0x224c3838a930c0e 0x194432e821f1142 0x15444382050412) (w 0x154c1888315163a 0x7de58f88170b1e 0x19e54180670e01 0x8161f78bcb0899))) (q (q (w 0x2dcc60682cf0209 0xcd440b875501a6 0x163c0fb84a9040a 0x2ce433841058aa6) (w 0x4162c78553020a 0x197430387071125 0x200a102c58f0aa6 0x8142ef82510bea)) (q (w 0x2c7c61d8569087e 0x163c00286f507d6 0x82644881f70aa6 0x23e410284430bbd) (w 0x154c1048211041e 0x8160fb8b1f0b1e 0x82662089750d71 0x83e03881af1661))))) (q (q (q (q (w 0x26cc16c8a270411 0xabc3f78383041e 0x227444388250b16 0x89c32e86610eaa) (w 0x15ec44982510432 0x163c2a987071006 0x2234450884d163e 0x8140fb8891168e)) (q (w 0x1d542e4802a8413 0x19ac1f583ef0a7a 0x2d1c58f858f07da 0xc6c4488105040a) (w 0x2d0a015c39303ee 0x13742e587ef0dfa 0xb6438d89b3104a 0xfb4335802b07de))) (q (q (w 0x223c58f858f0726 0x162c2fc8205020a 0x22445a3888d109a 0x954308402b83ee) (w 0xc5c44987a509b6 0x2c7c01588870cc2 0x8242f18105111e 0x2d1c446884d0b16)) (q (w 0x84a015c1f71122 0x136c4028a7104a2 0x224c1f687a5171a 0x221c330830f062e) (w 0x154c2fc802b055e 0x22844268b1f0b1e 0x41444781f7168e 0xae10482051122)))) (q (q (q (w 0xac44e86070ecd 0x2d1c08282050412 0x2c7c2c785531122 0x14543e6402b83ee) (w 0xbb455a8ba116e6 0x26cc3d2868d025a 0x162c308825b0ec6 0x22445a3888d13ea)) (q (w 0x1fbc2a98707096e 0x7dc42682af017e 0x224c328889d17ae 0x2c7c32a88870ca6) (w 0x2242015c58f0056 0xae015888f020a 0xa7a082c83f0739 0xa6428f86bf08d6))) (q (q (w 0xcf44a841f7838a 0x19ec56b81f7040b 0x26943808741125a 0x53435786b50d6e) (w 0x1c40e281f781ee 0xa645ba8c128413 0x243c38983a4841f 0x4042c7855314f6)) (q (w 0x23fc27f804e8203 0x137c4bf82090fca 0x24f446b85eb00e2 0xcc08088ed03f2) (w 0x2c7c30385670ad2 0x1542c785530e0e 0x1f0418588670012 0xc343d74101861a)))))) (q (q (q (q (q (w 0x1541a489f88423 0x154c2b481f90012 0x88e277862e843f 0x40458f8607043d) (w 0x4062c785530e0e 0x215c10fc4df04b5 0xf4c22189aa844f 0x9cc2c785531456)) (q (w 0x83211fc5530462 0x40608083930a7a 0x23e2106c30d0f81 0x72c3eb42458bbe) (w 0x41406087fb068e 0x129c1458295017e 0x1034402855b08d2 0x14f400480550822))) (q (q (w 0x40451a87070bc6 0x2b244d585bf0aa6 0x1ec415781c50b1e 0x24fc0138ac910ae) (w 0x154c2c783cb0ada 0x25fc3eb40c18012 0x314063805b0396 0x1e3424084c4820b)) (q (w 0x7e449f8269020a 0x11940d0825f153e 0x2ec42fa82e708c2 0x136c05f87fb0266) (w 0x23bc15781c501ee 0x178c2a988570f62 0xb4c004805501b2 0x176c13983ad0e26)))) (q (q (q (w 0x40438380090182 0xc2c2a9858f14f6 0x36617b8ba08183 0x1c1c2be81058e12) (w 0x1fda099c58f0aa6 0x27da0d0c85306fe 0x11543f5425589be 0x25643948601055e)) (q (w 0x9542a387350e76 0x146c50081a108f6 0x9641798b5313c2 0x16fc2ec8bdb0016) (w 0xfac402825111f2 0x154c38385e30266 0x2418581010b1e 0x1ec410f88dc8267))) (q (q (w 0x304185813310ae 0x23a410488628183 0x2402a88cf0616 0x364148413389b6) (w 0x1ef447d81330b02 0x1c1c0a080c11216 0xc34015858f0aa6 0x89c46e40c18056)) (q (w 0x191c47c40d98616 0x12a419a85f504a2 0x163c004830b0c4e 0x36448541338aa6) (w 0xc3436481330f62 0x163c2a987070182 0x40441c802b0202 0x80c3ce40c18056))))) (q (q (q (q (w 0x29f206cc0090616 0xbd457f82d30962 0x22a4080c58f0aa6 0xf54129841d0c5e) (w 0x159c2b488f90066 0x163c3838b1f0c0e 0xc1c06c80090aa6 0xbd40698afe81b3)) (q (w 0x159c2b483d3135e 0x3642b58b1f0c0e 0x1c1c185881b0bd6 0xc1c060858f0aa6) (w 0xbdc26940d38056 0x16041f284af01b3 0x34c06b83251152 0x1c1c01583070bd6))) (q (q (w 0x34e060858f0aa6 0x11ec453868b143d 0x2f6a06bc8b5114a 0x213c2c580d717be) (w 0x290a06bc8b5114a 0x11ec2c585fd0e22 0x1c242df88a507b6 0x9442f888f90522)) (q (w 0x213c45a85e30aa6 0xeb4562836e8267 0xd745218c110086 0x1d6c35b86d71426) (w 0x11ec03885fd0ec6 0x17d20d0c4db1162 0x80e2c082f71742 0x97c2df83230341)))) (q (q (q (w 0x213c2c5805511f2 0x6840f980d68343 0x4cc10188a500e2 0x229c26d830b109e) (w 0x154c38385e30012 0xc343d388b50026 0x163c01580d31152 0x4cc2fa40d78182)) (q (w 0x35c254830b066a 0x24454830d0f4e 0x163c2a987070056 0xa22060c0d30182) (w 0x9c41098419000a 0x154c4d58c3b143e 0xc1c06040d38b1e 0x154c1bd40c18056))) (q (q (w 0x1e3a06bc58f1356 0x162c0628133974e 0x237c25280f709ba 0x246445587b311e2) (w 0x267c14a84f910b2 0x12bc520825f0516 0x154c2ec800b0c52 0x154183830d0026)) (q (w 0x9c5648b39127e 0x244d582710426 0xfac1ed858f1876 0x4142bc40c581ae) (w 0x163c2a980c50afa 0x20141288244818b 0x14dc1f5800b04b2 0x163c2a982f305ee))))))) (q (q (q (q (w 0xf4447286f30012 0x3142c785530de6 0x964627866a81af 0x6861e8800a820b) (w 0x13742c581950265 0x23c446f853901ee 0x25b442c89190f66 0x23e4129862f0ca6)) (q (w 0x12c421f86231786 0xf540488403092e 0x303422081a104e6 0x4c58f82f1020a) (w 0x154183830d05ea 0x2be406b80c50012 0x15e41f583db0af6 0x29a2082c5530b1e))) (q (q (w 0x23e40808251100a 0x242c785530ad2 0x1ff40d782cc8267 0x1a3c5a989e10a36) (w 0x246445587b3055e 0x94440241a190b2 0x68432982450e12 0x2c7c5d08133087e)) (q (w 0x31406b81050bc6 0x242c78553061a 0x31601580c1060e 0x215c3d886390fad) (w 0x31c0f088a91216 0x12d40038ba50aee 0x108c232823f0c46 0xb9c1108a1905e2)))) (q (w 0x9ac402836d0bea 0x9d4122825104a6 0xc342a986530132 0x16fc58f80090b1e) (w 0x7887e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1026920227352682521),(3,2776769488004800559194066368476903257392210088),(4,127008962437301),(5,119860593524869),(7,139103590490275),(8,119860593524871),(9,1966243),(10,119860593524883),(11,549710363957796167558068674705),(14,12544182333620290134021),(15,10773348923201055662093),(17,7674638256168252850309),(21,136904701681846),(26,59243416400319521383055493),(27,53198639737299335484866695),(30,812187197062827180696059584580),(31,9150553446643297149060),(37,75264155684704446714396840),(38,1044949476249731207),(39,71335183677961896652873934),(41,67102725648525156399890567),(42,1474612),(44,7342659925882862485639),(51,18777373899325440858049376805816868889),(57,21761550277852453192908804),(60,8892375589155761168519),(66,7785431311701242953865),(76,138555177050236),(81,389300641935207681905832873525591345864708),(82,1711436585461653564),(83,562985689696952349),(87,6862963503626974257287),(89,515045321926098099812703469702),(90,72845455265533977341075596),(93,1785032804014341057049386668990484),(95,495449289687171103),(96,136904701681761),(98,9187559539626888323240),(102,2109588500407897874208609993408520),(105,41875732781497202035043428094369497256),(106,594281344819665938696702656648),(108,968389381894627495),(109,1121523314164293729),(110,7859236312291940171911),(111,8080633278769633886343),(113,968389382095954055),(118,4706086068968265568331064403099785),(120,139104932995273),(127,77380144655278989489987729),(128,619045283798388352694890193061),(132,2865984719296317465459196090040519308830883937),(136,959382182505652377),(137,11806479192864413949969),(140,8892375595753301155976),(146,562985691576008735),(148,34156139369260888915189777),(149,1085493418036633764),(155,574469165665971592675795853444),(156,8523251546600273862791),(160,107),(167,11806353092076122742801),(171,15436906723),(174,14942340134597927993410),(178,9445746393866841890961),(179,8080498149338322731155),(180,968376734893375635),(181,84628054238687739957616648),(182,116010960257179),(184,1040453574143418569),(185,7084252354570109820981),(189,29319698081410241320525841),(191,4612140917726900461600),(192,1044949476249747589),(199,563012080190726176),(200,436900846605934617),(201,2535563673064559203523968666689558),(202,67405289081771194986889352),(203,8892371093253386739848),(206,67102393593621030745907342),(211,1071983720074371111),(214,84625951183758698876117000),(217,11806208975237504294929),(219,139103321989303),(232,7933005262641651941521),(233,562985691576000541),(243,136354543083726),(245,15089819494550180372486),(246,14020088508101866037301),(247,1040449724912705683),(248,125908377215139),(250,11806425149670160539665),(251,1182071539703720489834797261730564286609301512),(256,89464348029139843910148101),(258,11363577191111498047513),(259,3481897),(260,17614238555784828809422213758983675929),(262,1135044007576961048),(263,122113314174702018944639008),(264,1121512867729408024),(265,810742502202318980),(266,26599504284276740992450568),(267,1080983771162443888),(269,1117025213370474697),(270,161631296610310),(272,9298289548613519884462),(273,138555311251642),(277,819750800968704134),(278,1035923583082487942),(280,1126024165952250003),(283,1040453574143320214),(287,5111786265404351385595625896075398),(288,4868350301486460506032603890237590),(290,5111761501465225093726588064071848),(293,122113314206249757130006560),(294,152464114477142015958780081212701322723377),(295,8892375605649039736904),(299,84628054292737532555853841),(302,7932969247040450379935),(303,102266259734690),(304,96725429056282854917668884),(305,72845455256526777952116878),(306,1040449725718405270),(307,194071185047614),(311,71335183677961894102368397),(313,131951194325124),(317,732891939054826197901163962393),(320,32038932580277570557501449),(322,1585320401054195737),(323,139102516592668),(326,118211795779732),(328,8855513641600037798089),(332,1441187618040913952),(333,14610298719827592028177),(338,1139536056761974812),(339,14610330271413866733609),(340,8620303886529794436096299058405384),(341,810733705035423879),(346,152458630924802334858062705820768063848457),(347,277330607695589446404865884176),(349,76473450452703651844030626),(351,869296994543485073),(359,117111143178387),(363,11806479192864883712025),(369,11363757328497979400217),(371,131957436063918),(372,1013428127954034847),(373,10367507070271575687200),(374,120410952949913),(378,8560329705974398378119),(381,12953509940),(399,436884902009806879),(402,981897982156210240),(403,4058707070319363227680),(405,15384863813639971528733),(406,8301967182756440096913),(408,11806353092076257017881),(409,123709756727431),(411,209460522156052),(412,1085494517682479270),(422,8523409190181364228249),(427,139104865599645),(428,869298643609600157),(429,348491185451018102745894496329701396758673),(430,84627943648308485461057558),(431,67103315957858958371430554),(432,1139514621251829917),(433,1589819052678094877),(435,1135011022027219100),(437,549700692145365843257385468049),(438,9187559539626887987366),(439,6003873049170144345216839091027974),(441,126457260597391),(442,2292130184724220264900957787332628),(443,1085494519158989007),(451,477898356109135971996419629198),(453,7121303503895436451997),(454,860288145685758111),(456,111225344864155832655675433),(458,139104865198159),(459,68010121102126211715899504),(464,75264155693709997171663049),(467,896305396087570564),(468,950348591616016516),(469,124804368744580),(471,262470492295739760873408970758),(472,1117010917370028062),(474,25692551678678227757473798),(475,125357748953220),(476,8412674679794329354372),(477,11953868506667541897220),(478,7932964741790884421783),(479,11953940565911115702276),(491,68916815457832183499653268),(492,70126110207823587592184006),(494,179225630400518),(497,8560226112736668975239),(504,963883583378350214),(505,1035941177416278150),(506,1035945575865442438),(517,69218862422775455957721223),(523,15053020595190753755202),(525,923326993851793540),(527,15385039467768931754009),(528,932334193106534532),(530,986377388634980484),(531,279803768023161519357078741012),(535,26598766387497142648487953),(536,13429734148748914237484),(541,279803768797938268057018507284),(546,12101519024299241398313),(547,9298240004618901536964),(548,118211593429015),(549,176477522534468),(550,1040449725516660871),(551,923348437818286213),(552,5903665252851260727429),(553,626470504780333200254396809376),(561,7637807818416556556438),(567,1002765587886708778216215642178),(568,12986944728738332008465),(577,240188780329932554224498057238),(578,2271892347914856037619194541916176),(583,5050914272654343878450337178788038),(587,8523395679379461947524),(588,12986944725438790377489),(601,229256563531829),(610,29319698135461683722977300),(611,69823399142073764716929186),(613,89464679944432381115809817),(614,819740904289640469),(625,227055460114458),(627,72845197092181738700021895),(628,72846562295392469364818062),(630,8265109732204750291094),(632,1013428126947205273),(633,1085494518957596873),(634,8855419053362740609158),(651,5132024103121147955450897218740386),(661,1117016417612955807),(669,4612122915973781258271),(680,1153045214564819104),(682,29319919442325929816432660),(684,138553499181212),(685,616566683636709944032788775009),(686,3914975527847423274356054047203469),(689,107599010140684363212816420),(690,1387177408263856153),(696,7932829618957179732100),(698,1040455223410835663),(699,325348495074046595886453621898342168658052),(706,309519165702428374186741465113),(713,136905372770529),(723,1085487370991116421),(728,436884901539864605),(730,12986944725439259861017),(731,277331515939669825596911108140),(732,1878047777884643353),(733,2150098845719447346883892655210500),(734,959367336615452819),(737,968389382498754719),(738,1117002665260949529),(739,309519165997544756919495245870),(740,123708883837075),(742,4706091021332959406636873138061448),(743,13429734148748914294828),(744,13429788193594314162220),(750,9445746393866707402911),(752,118211593625671),(756,2150116177182228783602249391816713),(758,34155733401262083516080150),(759,77380144848943670346776751),(761,594281042256102087718092349572),(762,131957436039342),(763,72846340956972236735357093),(765,8892402627796626940069),(767,72544072541029182968316036),(769,1040449725516685447),(770,29319698135461682716344349),(774,812119194395110487953636663321),(777,1085469776657268881),(778,67103463518287554891948182),(781,136905372737737),(789,257511175503508768520681955336),(790,959382182841000069),(791,138555311210682),(796,37783101313542316703850521),(798,37782916796574630708477984),(799,250090486259217874363265220616),(800,15680200892545407459364),(801,89464237222577361335427080),(802,16912449632),(806,257520848090868998546473385992),(812,562996686692458521),(813,70125999540869394259697826),(823,250090487439863543224477097992),(825,6003850754157854623380473691291652),(826,84628386370159656816549910),(827,14647012049144898576388),(828,136902150586440),(829,12986944725439058878496),(830,1823994134176776196),(831,3318039),(832,3579064713798253535252),(834,6896237168380590943220781566443524),(835,279803768576577334224231759880),(836,8043748802220925706402),(838,3547445),(839,1008926177124515936),(840,3318025),(841,123709756727494),(842,262466260059102798556430442500),(843,3350797),(844,8560329696077853892743),(845,217895582757038166813528195080),(846,14942245541958624911366),(847,3481873),(848,37782510954694208404062237),(849,7674777890300112208007),(850,235299515310100),(851,250090487439953610268752379912),(852,2435105338364073656324),(853,3514653),(856,118210789040275),(858,3514649),(859,3547417),(860,1711436585125814325),(861,89464237222577360865640456),(863,262470492037476332793191841836),(864,3547421),(865,3383583),(866,549710364843370507276530139281),(867,3252517),(869,3252519),(872,70126110207819738898407560),(873,532377691032829511636802306080),(875,3547433),(876,123160269267102),(877,13577312602188096856112),(878,1783483730447679532),(879,8191322759755786788996),(880,562979092895604761),(881,1842030525603495980),(882,138555311210687),(883,1040449725718257799),(884,37783101282029766649126932),(885,4612194980714644938793),(888,1117010917370028164),(889,1080982120351064196),(891,64987142326173496997847065),(892,9445746393866841956512),(897,3547457),(898,3252549),(899,9187550532977523703905),(901,8892371093253386739845),(906,864776896871931929),(908,30528070408621319537197064),(909,80273342496881),(910,14610298737421724516418),(911,981901280825409620),(912,864771401797632064),(913,309519165702374330993159118865),(915,9187518998432739565764),(916,3481969),(918,3514709),(920,1134987379439861884),(921,954862087518232597),(926,229252201357332),(927,117657543164036),(929,3416421),(930,3449189),(931,3481957),(934,262472608284849956900842233900),(936,2271899778577775274351287710793772),(937,4612122919274195460125),(938,100065357119620),(939,1117003217700716560),(942,279807698175895009308828893216),(943,126453636186244),(944,132506654941347),(946,981897982155882520),(948,1008886589873487968),(950,68725181423645),(951,1878056573507805204),(953,1117012568651186333),(956,235850948968468),(957,107598382910851808959569961),(968,1044962122310688903),(974,76473745654667421163258044),(975,1335320),(980,548888),(981,8892371098750474723463),(988,9482761497890326970464),(989,1950105372258115613),(994,9445818456959444263057),(1007,111225787599531549271654441),(1016,8892375604549394137252),(1026,131957435981998),(1030,968379483134885918),(1032,3726625148993387438100),(1034,1878069769794920477),(1038,8892362091552025682056),(1039,1878056573977665577),(1044,1040455223679312073),(1045,959382182840967301),(1046,14647097636781151133702),(1048,1013429776952729733),(1049,136354073264332),(1050,14905446628855839596585),(1052,139104932995303),(1054,176475643224084),(1057,1441187618913247257),(1059,1008924528326459542),(1064,3136239255646682480669),(1071,84628386424209449414762518),(1072,89464680084040120937947153),(1079,238048294379556),(1087,963869286774013973),(1093,1715924790650994720),(1113,8892371089404626256068),(1118,1117009262330716185),(1119,62871559003799854209179781),(1120,30527775292244086824968224),(1121,12987016787980630360089),(1123,12987016787980630630425),(1126,1117015317564457119),(1128,1585320401054589001),(1130,136349240836228),(1132,1878060425221546020),(1139,3910993502291739598854),(1148,71335183677961894102401192),(1155,1013428127752904905),(1156,119861130412236),(1168,139104865755220),(1169,14056927926662725967904),(1173,8781690632659889864870),(1178,1117002664724045849),(1179,1139534414205222940),(1181,1387177408666705956),(1187,2892057),(1189,6383316631413488566420),(1190,12987016787981636935697),(1191,208915598417973),(1193,3416445),(1194,69521167673658758919274630),(1195,4612172460519766818848),(1196,3383679),(1199,1013428127551529110),(1201,959382182841196677),(1203,1387141674135953433),(1204,981885336094474395),(1205,1139547610426384585),(1207,869299742987010207),(1208,3416349),(1209,18135842811238431550767116),(1210,3121473),(1211,33249039131139350811099168),(1212,3449141),(1213,3416405),(1217,3514721),(1218,1139523965959733272),(1219,11843246596168339816480),(1220,208915598811237),(1221,1040449725517078678),(1222,3449173),(1224,3726625148993387438105),(1225,1013428127148531847),(1226,279804976653788186213557207060),(1227,4612122919274195583036),(1229,2109588500407897883215809248149512),(1233,1044947826982305928),(1234,3416373),(1235,122060220588179),(1236,2793781),(1237,1121526065091354820),(1238,574473397090807682966138028164),(1239,16711860288),(1240,1603389776219381796),(1241,16710533144),(1242,12986944728738130296857),(1244,15643401971191922327581),(1246,209460992057364),(1247,68723503702036),(1248,68723033743380),(1249,68723033743385),(1251,1071983720276877513),(1252,562982942327210004),(1253,9445818456958974943392),(1254,3449113),(1257,7859258844035449143429),(1258,169335864131637),(1259,549700692145365843807275499662),(1260,77380144848956864352092305),(1261,118211795796118),(1262,812122821762932697843544301585),(1264,120410952949910),(1265,138555311251631),(1267,15089733919008555704326),(1269,12987016787981637361696),(1270,8560329696077853819015),(1271,562985691710455840),(1273,136353871896775),(1274,954873084379930713),(1275,7822320290747717984280),(1277,1387164214594281513),(1278,1715930838636208164),(1280,711652310518341665),(1281,1337602078234935316),(1283,8560320698775009566884),(1284,1017933926738911410),(1286,35727262064149828371067617548309889032),(1287,9298127387684947132540),(1288,1441205211434975263),(1289,3449161),(1290,2892105),(1292,9187519006128649724039),(1293,30528955906382802373124125),(1294,89464348029142593159110694),(1295,76171182117838041390874820),(1296,1139514621721690274),(1297,3449129),(1298,27985420348),(1300,4612122915975123664928),(1303,30528956009983188136435744),(1304,257520847869472037016313266184),(1305,279805884528870629689478348808),(1307,1135007172125007933),(1308,89464680070542517336350758),(1309,13134550210372281212969),(1310,229254080667716),(1311,1121465031054565400),(1313,99136086609449551411879961),(1314,1531272257522278429),(1315,12544240880419002884121),(1318,13134536684180303421481),(1319,4612172462718387396681),(1321,16711688244),(1322,2398355985748044546068),(1323,26599504284276740992434184),(1324,4612122919274195419168),(1326,3514697),(1327,18777455051247683161416566340153802760),(1328,9445818456959444656288),(1329,139104865755329),(1330,123314603042287727034376258),(1331,1878056575856975945),(1333,72846304058987637320040653),(1335,208915598516293),(1337,2629913),(1338,8560226109437798326437),(1339,96718677764131257546350633),(1340,8762280754662050493778749854973984),(1341,8560329705973458854023),(1344,4503148070659668846165739286274198),(1345,11806425149670160670752),(1346,72845344585069535083765900),(1347,127007083520182),(1349,7822320299543273734169),(1350,9335169512216416673951),(1352,68723839246356),(1353,562996687028002841),(1354,29319698112917294421278728),(1356,10330856773201741160468),(1357,1026930678417760325),(1358,229254080667668),(1360,124259512238227),(1361,1531272257522278425),(1362,4612194980714980483113),(1363,217897094246408121622296969236),(1364,58035080926042198404038681),(1366,1121521663822561304),(1367,1139534415414280374),(1368,968373436358566035),(1369,851279847053607069),(1371,1945608371244236832),(1372,1080990367828746281),(1373,616566985794377865346520776836),(1374,139104932995304),(1375,1031441426750709908),(1377,154487289978900),(1379,29319698112917294421295124),(1380,8560329699926145007752),(1381,1117009261793714201),(1382,122060220833942),(1383,3481929),(1384,999917329071923353),(1385,16644579509),(1386,1117018059497611305),(1387,1585320401255989280),(1389,187470759501844),(1391,13577880060690558484528),(1392,1531272257522049043),(1393,9445746397715132317841),(1394,76170591758968490734878868),(1396,968387732626989206),(1397,75264413961639477590433975),(1398,1878056575856975949),(1399,118211594543254),(1401,84628054382809525573066757),(1402,1026938374059368485),(1403,140754200355017),(1405,117112082899092),(1407,108312969494662),(1408,84628054328766330044620820),(1409,13023797650400015990792),(1410,1585320401054203935),(1411,18777455051247682866147057372718333960),(1412,7932955736241568268447),(1413,118210788769887),(1414,69823915677937124003561619),(1415,118203875909655),(1417,72845418376549429549342860),(1418,8892371093253319286929),(1419,8191322758108935544991),(1420,8523395679379462021252),(1421,140754200436967),(1422,16711491608),(1423,140754200355045),(1424,8892375605650314944687),(1425,122060220809351),(1426,999917328669024391),(1427,122060220833927),(1428,614081131044552415654418989201),(1429,136905372795105),(1432,257511175503540295367743766536),(1434,1031441426146336915),(1435,7674750867053080682629),(1436,118211795525765),(1439,9298280541413795692736),(1441,1441187618107940889),(1442,15089914069593136472110),(1444,62871706577752443885592712),(1445,72845344589573134576918664),(1446,8892362086054467592393),(1447,11806353092076257116189),(1448,64987400661665223802036359),(1450,9335137994715606622356),(1451,70126147096801536703266948),(1452,89464347903039054343864345),(1453,9445746393866841620625),(1456,1013429776953188487),(1458,1117002668414541833),(1459,8782540869556344792471200375939080),(1461,8523364151435908800665),(1462,208915598319645),(1465,119860593524918),(1470,126458468614348),(1472,1031442526463664276),(1475,1013429776953188485),(1477,981897982156013608),(1478,819754098429173781),(1479,810733705034899477),(1482,1116993323573371012),(1484,1116978479696093205),(1487,136354543026333),(1490,5111761501465225093730987721425028),(1493,84628054328779523714351121),(1494,70126184003803232857030790),(1495,279801047940044865693445947409),(1497,139104865755342),(1498,4888635188480499354405059534512278),(1499,16711991449),(1500,140754199953480),(1501,812120101421584147895967621137),(1502,84628386437713650757304337),(1503,1535783001827647508),(1504,140754200338633),(1505,71335183677961894102442152),(1507,9335137995816192082120),(1508,8560320698774204096645),(1509,70126220951332925597876375),(1510,62569327476838052316414088),(1511,13023797679537543913477),(1512,1873533183275270192),(1513,30527775301255134706008105),(1514,1076413641617965087),(1518,7932987261437885997188),(1520,84628054328765230532993031),(1521,2292162368747832821461460438949908),(1522,84628054292730935486103572),(1524,702645111263600673),(1526,819754098697609237),(1527,1000289707808124493122297569312),(1528,124809201172684),(1531,1139527817538895912),(1532,402943173855406043667550127828037798273060),(1533,1265567024185417748),(1536,8523413689382341042342),(1538,67103020796430335752716433),(1540,139104865657038),(1543,1000352269719303060980098236441),(1549,864791194482745397),(1551,217895582757038166813796671496),(1552,117111814070405),(1554,6641530511650326749316),(1555,250090486701993780275893706760),(1556,65894242622850078675615876),(1559,141304224686144),(1560,8523413693780588830886),(1561,117111747141780),(1562,4612194980714175078429),(1563,279804976653756654418491842580),(1564,122060220833990),(1565,1121523316177797284),(1566,10330856773201271357448),(1567,563003284097769503),(1569,11806208974137992618001),(1572,136905372786913),(1575,123709756727446),(1576,17614238560735380225243086713983975468),(1578,1035942826683719814),(1586,5050914272654343878442640530284742),(1587,76472491149954224238117023)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2687887 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23bc3eb82af10a1 0x784454890b10ae 0x2e942bb80c70346 0x286420c8465047e) (w 0xdb42fa82e70442 0xcc1288253100a 0x2f0c2b488f904de 0x154c4808653000e)) (q (w 0xc1c2c7830d163e 0x34a003c00900aa 0x154c50f84390822 0x9c410980270b1e) (w 0x34e61d80091356 0x23ba06bc6531201 0x94c2dc862f047e 0x108c26582450d9e))) (q (q (w 0x154c1f888dd0832 0xc343d8800900aa 0x242c42b82af0b1e 0x242455083a6820b) (w 0x4141e183cb07c2 0x4c2a988a90692 0x264069800900aa 0x86411482f11202)) (q (w 0x34c003857b0af2 0x163c2a98b1f01ae 0x26448e4007860e 0x304062800681a7) (w 0x88c24b40078056 0x15a4019810117ba 0x163c12985d70ace 0x282434740c58aa6)))) (q (q (q (w 0x23e412f85d505a2 0x2c840048377018a 0x20bc41c85530b1e 0x1c62489011892) (w 0xac18580c10056 0xae1338542800f 0x92a060c5c1149d 0x11ec26240c582ba)) (q (w 0x2e3406bc1c50766 0x22543d28315110e 0x11bc2a34101800e 0x1d0412589eb15ae) (w 0x51c35a86b70e02 0x262c267811d0a36 0x123c26d81c50c3a 0xf9458e8b8d00aa))) (q (q (w 0x1c44883190622 0x227444c88890b36 0xc2c18a8893110e 0xc440804105896e) (w 0x41444689f50632 0xc2c449889d096e 0x166c18a8b3e8203 0x3bc35b8a98820b)) (q (w 0x2dcc3e6874115de 0x143c28984fd118e 0x137c08288910952 0xc643d281c5113a) (w 0x15418a88871126 0xc2c080888f0622 0x4ce0778286820b 0x1204207808b0f0d))))) (q (q (q (q (w 0x1d042a241a188d2 0x6840b8851b0d6e 0x13f45b941a187ca 0x51402d840f08ae) (w 0x5c408e81330342 0x224413283e50a1e 0xc643d281c5113a 0xc5444388930b36)) (q (w 0x404447831100aa 0x19ac1858105111a 0x40618a859b0c4e 0x2e3454d84dd0981) (w 0x2a1c2074105911a 0x7d43c3808b093e 0x166c05287770e06 0xd2444e8007112a))) (q (q (w 0xc54443831100aa 0xc2c080896b1142 0x68618c87a48117 0x1f32045c30b0116) (w 0x41444785650a0e 0x1ddc3b8868d131a 0x194c45085c10d72 0xc6458e80550c4e)) (q (w 0x221c080808b0622 0xc2c44a889d062a 0x224a045c0070b36 0xdbc0228a430a0e) (w 0x1aec171893b0f9a 0x1d2436b868d14ba 0x1540ff855f0e96 0x1c42e085871132)))) (q (q (q (w 0x18e43e64101909a 0x22542e0884d0a0e 0xc3c44380031126 0x40642688950202) (w 0x1f34052897505ad 0x7fc46c4105946e 0xdbc0228a4283e7 0x161c367870f0d76)) (q (w 0x402101c1ff00e2 0x406003889d0116 0x21342c389fd1311 0x7fc00388950b82) (w 0x87e0038895109a 0x22c10f8a530cd5 0x223457b889d0c62 0x41210fc53d0202))) (q (q (w 0x198444382af0a0e 0x223457b821f1126 0x1c44a86310202 0x406045884d113a) (w 0x224c32a80030635 0x22c426896b15ee 0x4044508143000e 0xc2828892820b)) (q (w 0x137c0dd863e843f 0x4cc28988930f9a 0x1c410f80550a0a 0x22c4268105111a) (w 0x4044508007112a 0x141450d88928203 0x228428987cd055e 0x225444e8887154a)))))) (q (q (q (q (q (w 0x4043d289b3062e 0x406045884d000e 0x11ec4fa81b5145d 0x223c44a889d110e) (w 0x4ce2868c1a820b 0x20c4059809b16e5 0x190c037878716b6 0x13e4099881f0d9e)) (q (w 0x1fbc38d81051126 0xef4093815102a6 0x2ee41578313025e 0x221c55288a10c4a) (w 0x22c426889d062e 0x166444a81431366 0x2aba04dc0070202 0x207a059c1e516b6))) (q (q (w 0x1bc11e86cf0266 0x7fc27c80b30f0e 0x2eec5b387168167 0x297a082c06f038e) (w 0x1e1c0ed815500b6 0x20440708bed020a 0x26c059889313ea 0x18942cc8bb91536)) (q (w 0xc4c080888f0b0e 0x2a9445082af03fe 0x213444e8317110e 0x22540a189b30116) (w 0x2fbc18f409b800e 0xef43f781b50a46 0x16c03181550cfa 0x3f45f681db14be)))) (q (q (q (w 0x27d440880e101d6 0x2264444888d1536 0x22540ff888f0b0e 0x2ce4268887055e) (w 0x1fbc3a587031421 0x1b441d681d10ac2 0x2cc1f28089081a 0xabc0ff83130b0e)) (q (w 0x228431386531126 0x213418b8887154a 0x1c44a81431366 0x134c0a980d48113) (w 0x12c1f2861d099e 0x27d40378a5e8167 0x1e1c059888d1536 0x189c32988930112))) (q (q (w 0x2a9415788a10136 0xc5c4d9888703fe 0x22c42685870286 0x223c0038895113a) (w 0x143426640898202 0x228438b86b71756 0x13742c3872313ba 0x6e452b409b8f4a)) (q (w 0x1c428687cd099a 0x221c42687a509ba 0x21343d2899114a6 0x142c5b940b3912a) (w 0x7845ad80d589f6 0x2cc45086e9099a 0x26c3c3889109ba 0x221c02a80031126))))) (q (q (q (q (w 0x2a6c3d2899114a6 0x26e44a884d111a 0x15d426a861d1795 0x133406a83eb0a5a) (w 0x194c31288a10dd2 0x15400188930136 0x2134446899109ba 0x1c44a889d0116)) (q (w 0x2243d28101111e 0x152c267409b9122 0x12c57b861d07ca 0x2ce19b89888097) (w 0x2e340ff86551142 0x224c00180550636 0x1e9404d8af70096 0x22c42688910112))) (q (q (w 0x223c0038895113a 0x40c2b8404b8202 0x1132044c4a90772 0xc04025409b8276) (w 0xc3418387a681ab 0x2a9418687a08203 0x12c06a80550202 0x26f405241038116)) (q (w 0x1c0818aac820b 0x26f40f641038096 0x4ce1a480f7024f 0x215c17488430fd5) (w 0x2a941a487770e06 0x4cc42a8349014a 0x1ac438d40a5954a 0x127c1f286990302)))) (q (q (q (w 0x31944c541338b32 0x23ca09dc59907ca 0x29605285071526 0x54605283071159) (w 0x22a20aac3071149 0x55418387890266 0x26443b786cf10c2 0x3dc025858703fe)) (q (w 0x4cc183884e8267 0x22c0258151014a 0x229a099c103000e 0x40c09980a50a0e) (w 0xc1c003808b0096 0xc0402a40a58096 0x29602580a50267 0x1f2407783550209))) (q (q (w 0x20f416b410590b6 0x2a943e74151855e 0x3bc0a841558fb6 0x1bac456415186aa) (w 0xc1c0aa835502a2 0x22c0258007020a 0x35402a80a50206 0x229c1578718814b)) (q (w 0x35649b80711322 0x6dc06a850d0e65 0x14f4152896b00aa 0x35428687c881ab) (w 0x354286879881ab 0x12c186808b000e 0x12c18080a50132 0x23bc4c888dc81ab))))))) (q (q (q (q (q (q (w 0x40e42b89030f62 0x4164c88be31149 0x238415784dd0175 0x229a05dc105115a) (w 0x2ee05d88f317c6 0x75c2ee832d1715 0x2f943f58379023a 0x1abc3c188430732)) (q (w 0x6e42dc8baf0df6 0x21544278a8b10a6 0x1540b787330176 0x17745ad87648177) (w 0x6a40de879b0f02 0x8445c789950346 0x2ec3d087b50f4e 0x229205dc05502de))) (q (q (w 0x41645688a71322 0x2ec1a38101109e 0xc0402a810309f2 0xc34045800701aa) (w 0x194c4b5804b036e 0x26428280a50132 0x141447d40a5814a 0x25ac3de88e91322)) (q (w 0x2ee02a8925061a 0x23a44c8830d0f79 0x356431892500aa 0x124c4c58181026d) (w 0x196c24783970c3a 0x166448583e51052 0x35600988fb01aa 0x1f843bb868d05c5)))) (q (q (q (w 0x1ef41a485070c6e 0x22d4431892503fe 0x26406a830d060e 0xc0402a88630176) (w 0x12c0458007014a 0x29632086ec8133 0x25da05dc6f30bfd 0x201c23485e30706)) (q (w 0x4f40c0851b0afe 0x134c05d84cf05ee 0xf94358848f0c3a 0x136c474890b0b32) (w 0x15449288fb1322 0x22d418687bd038a 0x118410b40d5860e 0x5c457589d309ca))) (q (q (w 0x19d2081c4a907ca 0x207c57786af023a 0x144c61089430692 0x137c0388c270fc2) (w 0x714492810311d2 0x1f82081c4a9116a 0x137c0388107184e 0x2ec4c588e90772)) (q (w 0x249425481030de6 0x1ef406a890b116a 0xc0402a830d060e 0x22c003891910c6) (w 0x215a06ac0990096 0x144c47741038116 0x2a94487887f02a3 0xc0402a80f7061a))))) (q (q (q (q (w 0x1dbc37d41559206 0x81c4738a38836f 0x6dc1cd82e10dda 0xd1419e8141055e) (w 0x2c1c02f81c5132a 0x136c0a841b78b0e 0x243c1a387d7036e 0x2bd44818aa5132a)) (q (w 0x22c00381c502aa 0x12c180805501aa 0xc343d889af0206 0xa0411e41038096) (w 0x1b3c541839b1472 0xabc2c381ff0df6 0x1e64289821082a3 0x3a607480eb02ab))) (q (q (w 0x3e607c80fd02a9 0x16c2348b67156d 0x1eb42cc8ac90e4e 0xa3410884b90766) (w 0x123a0aac0e1075a 0x297a0dbc59907ca 0x6dc3d689f700c6 0x1e6428987b50b0e)) (q (w 0x1f0415781ff068e 0x15820dec7b5154a 0x5040a8874302aa 0xc0402a81ff0206) (w 0xabc00387b50b0e 0xc343d080d50202 0x1eb20aac08b0096 0xa3410883b3036e)))) (q (q (q (w 0x8f20e8c7b5075a 0x207c3678a390076 0x1ed42c381ff037a 0xe44039403b855e) (w 0x28e411e821d0506 0x1d2c3a186d70eb2 0xec33e86cd0ac2 0x161c0ff87a903a2)) (q (w 0x3e407480e1055e 0x1c3da8aa50f82 0x40c04587a101aa 0x71c186830100aa) (w 0xee025810102aa 0xec30e8aef1309 0x1c3da8aa50f82 0x2fa402a87a101aa))) (q (q (w 0xc340aa8a01077a 0xc0408183070202 0x1eb201dc08b0096 0x8440db80739022) (w 0x30dc3cc40e98f6a 0x2f543cd40f997d2 0x262c17b813d0afe 0x1cc30e859907ca)) (q (w 0x3e4289821101d2 0x2a9415787c10076 0x1c3d087b50202 0x15418680d50116) (w 0xee081804b0602 0x154039c76f02a1 0x3540a0804b0602 0x2382074c03b038a)))))) (q (q (q (q (q (w 0x136c46281b70412 0xe0c3ff40f991e6 0x262c08e813d154e 0x3e4104861d11c2) (w 0x3a446288f309b6 0xc0402a8007055e 0x35408181410096 0x16d2074c03b038a)) (q (w 0x1fac35b84690e82 0x1bcc09e885f0302 0x16641f2898b023a 0x136c0e280d710a6) (w 0x35c42940f98c3a 0x215426d80f9036e 0x22c00380e910b6 0x12c180805501aa))) (q (q (w 0x217a06bc03b0206 0x6040d8846905d6 0x2ec08e880d0a36 0x6dc30e898b099e) (w 0x22942cc83e50d62 0x22b4453899109b6 0xc1c0458007109e 0x40c025830100aa)) (q (w 0x1b6425340bb8076 0xeac09e808308ae 0x2b2439386b1099e 0x16641f280e31316) (w 0x1bfc19840e98c3a 0x1c45b382a914f2 0xabc0e2847b09be 0x26c407440f98b0e)))) (q (q (q (w 0x7fc07c88db036e 0x1d0c07b88f30b0e 0x3dc42a88f302a2 0x264045800701ae) (w 0x504025830100aa 0x2ec0e280d50206 0xf6c21340bb8076 0xef463384d311c2)) (q (w 0xd1c4ca85b10ffe 0x35e0e284a900aa 0x1c06b80730fb5 0x15406a808b0026) (w 0x40c05d81410602 0xec0e2804b060e 0x131c07c87d280e7 0x384077828d0fb6))) (q (q (w 0x354009800700e6 0x40c025830100aa 0x2fda039c0bb0076 0x16c43f583bd15de) (w 0x15404580730f92 0x2ec28984a90602 0x1ce02583070206 0x99428d843b1149)) (q (w 0x3a42ad40d7959a 0x10ec19288a5098e 0x203429184fd0a1e 0x213c3e780ef01ae) (w 0x264045801300e6 0x1c54180805501aa 0xc1c08180bb0a26 0x23b2009c03b0096))))) (q (q (q (q (w 0x28ca039c8e1154a 0x137c03885ed0892 0x80a05dc1c500e6 0x1bac2e088d90686) (w 0x22b445288b903fe 0x266a05dc1410176 0x283408e84830bc2 0x23fa06bc07109be)) (q (w 0x24a207cc8f3154a 0x1cc07c8a931322 0x2ea039caf7020a 0x12a43138af70b06) (w 0x15406a800700e6 0x19ac01d81030602 0x12c18380130132 0x260c461885280e7))) (q (q (w 0x170431a877515ee 0x213c43381c50692 0x4c335807310b6 0xc0418380550076) (w 0x264025808b000e 0x261c508401381aa 0x15201dc1b50a46 0x16c43e940738006)) (q (w 0xcf41be8bd28177 0xd1c0778be281f3 0xabc46080548203 0x264409d88de8207) (w 0x1ff428983bd11e2 0x24440dc81af0fb2 0x22ac02a87b310b2 0xc341808901060e)))) (q (q (q (w 0x3a43a189b08277 0x16641f2848f02a2 0x144c478899111be 0x4ec08183470fb2) (w 0x7fc552891d1202 0xc1c3d980551156 0x21642c3830d0602 0x3540098911122a)) (q (w 0x1c045804b0132 0x12840c087688027 0x1bec621878f00f2 0x1ac41a482e5134a) (w 0x237c07883e501a6 0x7fc2ca899101ee 0x12c18687b28097 0x65401280908097))) (q (q (w 0xf5c045c0a10936 0x2ed4566844d0d1e 0x86409e89e1162a 0x8e43c787fd052e) (w 0x1b3c621884316b2 0x1624038881f0df6 0x8bc0ff882f07ee 0xd2418687b30952)) (q (w 0x2af42fc86270f72 0x1c488804b11e2 0x26600985951126 0x131c57586090e4d) (w 0x23c4313809911be 0x20bc00985950096 0x240400389111126 0x12c18388aa8097)))))))) (q (q (q (q (q (q (q (w 0xc2c42c404b9126 0x224c09988930096 0x26608287a68097 0x7fc4dc87471499) (w 0xe0c0d78a548143 0x12c624801281ab 0x3a658d80128097 0x40e18980030f49)) (q (w 0x18dc1a4810580aa 0x221c25d872d0eea 0x27d400980e90cbe 0x223c1d9804b07ee) (w 0x22209dc007112a 0x113457783d7021e 0x30fc3f783bd05da 0x189c32f88870636))) (q (q (w 0x1c16c88910952 0x205c02580130b2a 0x41409d822f07ee 0x2132044c0070096) (w 0x2132082c0890342 0x1f3209dc089062a 0x1d5428d81070ea6 0x26c40b8b190772)) (q (w 0x204124409b8952 0x30e43c380db058a 0x2964514851b08fa 0x30fc3f7809b1672) (w 0xd24549888f1122 0x221c0e2831100aa 0x213408284df0276 0x4c2ca83f70112)))) (q (q (q (w 0x2dca040c0070096 0xc6a044c489092a 0xce4121884d0206 0x65c1e0815316e6) (w 0x12c00380890e4e 0x99400985f90cf2 0x5c42728891111a 0x26e040888d1122)) (q (w 0x1fbc234811d0325 0x12bc29983d91316 0x226444484e1083a 0x4d43aa410387ca) (w 0x1e443aa40498092 0x124269861d0962 0x65c38583a10a72 0x165400381030112))) (q (q (w 0x19e4443804b0a7a 0x223444883e50bf2 0x12604d80130102 0x30c40448243032d) (w 0x133c30e84af1796 0x22441f2804909aa 0x20444680130b2a 0x12441c88a08093)) (q (w 0x19ec0ae40498026 0x2060e2820f0a86 0x12402580db01b1 0x26e0e2866e8113) (w 0x1adc38087410101 0x2f8433940d98d6a 0x36e03885890d76 0x40e2f583eb0afd))))) (q (q (q (q (w 0x308439081070771 0x1c541aa8c1e820b 0x1b9c4d7413b8f9e 0x50c1fb8099020a) (w 0x1c45681ff0276 0x1c4024830100aa 0x197c32888b909be 0x416025801301d2)) (q (w 0x15404c84a9135d 0x3a432f80490602 0x1c0a183f70026 0x26bc04481028133) (w 0x4c2ca8099020a 0x264185884e8133 0x12400980e90cbe 0x41618580488133))) (q (q (w 0x1c8409dc3c50e4d 0xbd427983250c12 0x165430e84af0e0e 0x4c074865f0096) (w 0x54e02483e50d62 0x60430480890afd 0x1ac40a980e30e42 0x197c024859507ca)) (q (w 0x30820a9c01301d2 0x556316861d09e6 0x26445281531151 0x26600980e90cbe) (w 0x12404c830d0f4d 0x26600980e90cbe 0x1ca0a9c30d0091 0x29416e41939526)))) (q (q (q (w 0x1541a480a583fe 0x65602483010b12 0x6543d083011551 0x4c074865f0092) (w 0x64c3da41958132 0x4140ca81a190b6 0x1c025809902a6 0x1eb40c98852832b)) (q (w 0x1c0a98105032a 0x27220c9c0990096 0x4f44f083d701c2 0x30fc1a481ff0fee) (w 0x22402a8853049e 0x236c25483010616 0x165400388e111ba 0x264024804b0026))) (q (q (w 0x111406d41958326 0x7fc35786cf0e1e 0x260c37f8080836b 0x36406d86d5040e) (w 0x3cc0da87431476 0x16240ff869b01ca 0xd2403884df038a 0x12a409e86d28103)) (q (w 0xd2404088f30ffe 0x1c0018055187e 0x7140c981410092 0x36602584df0132) (w 0x1f242de8115074d 0x134c1eb851b0ea6 0x1fac09e89e1159a 0x1b9c02a8103187e)))))) (q (q (q (q (q (w 0x215425483010112 0x1c26f80d9101e 0x12402580130b2a 0x22a06cc1930132) (w 0x1d941eb87810586 0x27845da814f159a 0x207c3cd86fb027a 0x2244d98103187e)) (q (w 0x84437384a9147e 0x3643cf87b50f42 0x1240258595000e 0x6540c980990026) (w 0x215c04080728117 0x1c04589030f62 0x6540a080990096 0x2060248105061a))) (q (q (w 0x30841dc81070e61 0x12a404486e70206 0x309c4c887e511fe 0x1654001807100aa) (w 0x137c00389290092 0x23b448781530f82 0x12c00980e90ca2 0xc18588668007)) (q (w 0x3a432880490102 0x122001c0990026 0xc343d840818602 0x243c4778a930113) (w 0x1ddc0ff886e8117 0x2a4c0d086370f42 0x54c02580070692 0x12843cb40d98132)))) (q (q (q (w 0x26c02d806b032e 0x24a4106886709b6 0x1944025800701b2 0xc185801301d2) (w 0x26404080550092 0x182409d83a88137 0x14d438382f50e3e 0x262c4f084d50c3a)) (q (w 0x23fc61f87f9027a 0xf943b086b10136 0x12402585950116 0x26400980e90ca2) (w 0x22e04080550006 0x1b9c3b084c70211 0xc34074804b07ca 0x26e02480130616))) (q (q (w 0x1e43c682ad17a5 0x187c09c837907d2 0x16f40aa873f14f6 0xd243fd86e10fae) (w 0x22442b8af5187e 0x12c003890f1206 0x15404c80e90ca2 0x4c2ca830b0102)) (q (w 0xc045809b0092 0x1e09b898a8007 0x27b2009c12d15d1 0x2e1c0c040498f22) (w 0x2e0058c288097 0x30e203cc01109e9 0x13ec03c40818a36 0x1e2044c50b0b92))))) (q (q (q (q (w 0x137c46d4015802a 0x44005407989b6 0x22e2f285c68017 0x26627e850f0029) (w 0x253204dc4930029 0x238a06ccbbd128e 0xc49740db8006 0x40e00187b681d3)) (q (w 0x416258813509a1 0x22ba084c003112d 0x29d409541158006 0x247a09bc4950786) (w 0xc489413b8006 0x1a2429a86c4829f 0x556001885c82a7 0x241a011c6130045))) (q (q (w 0xb1c5a441938952 0xf7c009419583be 0x5560aa88648027 0x12a0d0c3df16a1) (w 0x45c02a41b59052 0x6e40778260822f 0x29bc23a8400836f 0x7461058054837b)) (q (w 0x46a0f0c2ef00a9 0xbf402a411b85b2 0x7b617f805483cb 0xc82101c2cb00a9) (w 0xb6418e420985b2 0x83616c831a8417 0x152107c2d90425 0x44402a42119566)))) (q (q (q (w 0x84e51080548223 0x15210bc2d906cd 0x2ac402a421d95a6 0x8864b18054843f) (w 0x152111c2d916ad 0xb6455d42279792 0x8f616c86f68473 0x15211fc2d91849)) (q (w 0xb6406e4243859e 0x37e16c80de81bb 0x152122c2d90555 0xb6407640098012) (w 0x3b616c89ac80ab 0xffa124c00311e9 0xd20d3c23b034e 0x7ec17240358216))) (q (q (w 0x5ae036816a8217 0x7ee27f85110029 0x15ba11dc0031209 0x93e2ea8617086a) (w 0x2e7a04dc4870135 0x24d458042518df2 0x2cdc2f9425391d6 0x14b40f3425587ca)) (q (w 0x139421b883284b3 0x99e4458b6c84b7 0x13dc25489070029 0x64c0f342698a06) (w 0x9020c9c2690c36 0x2449842418c3a 0x148c0c84009913e 0x6ae0d58b048323))))))) (q (q (q (q (q (q (w 0x2eca134c305113d 0x16842b3426b9396 0x2432137c3c30baa 0x169c20842718476) (w 0x43455f42758b42 0x9e621b8518821b 0x1cf2140c4a904e1 0x1644498428786aa)) (q (w 0x1a8c00a4289881a 0xf1c27b850316c2 0x20ac59a827300f6 0x139413c428b8502) (w 0x68426a84090132 0x9c403d812f07ce 0xf1c59a82730516 0x436140882b021a))) (q (q (w 0xeac206808d0471 0x2cd40f883a711aa 0xa0441583c70222 0x9c2088c10d0b42) (w 0x44403d840d07ce 0x1ee08683c70b42 0x14645f885d3009d 0x8fc26a8270809f)) (q (w 0x12ac2728abf004a 0x10dc24e8489009e 0x1ec1e3840d080e 0x13f4027410d8b42) (w 0x4465a685a10a1e 0x21c0128055157d 0xec444f4055878e 0x1f8c0dd82670a46)))) (q (q (q (w 0x189c3df89451236 0x15bc2348acd0c16 0xf1c012802f0822 0x64c5c085a100f6) (w 0xbe5c081f10dbe 0x16842fb8137041d 0x4ac20880270256 0xbc272851904f2)) (q (w 0xf1c0c983e50222 0x2434017c10d0b42 0x174c328860e8223 0x101422e861b0ab2) (w 0x4440018bad07ea 0x16841e3810d005e 0x9bc40e8518805f 0x2d54076861d00fa))) (q (q (w 0x1412280df157e 0x168403d83c7005e 0xea4244840a805f 0x7c4256800b0446) (w 0xf8a03ec5a1078e 0x23a008c0110912 0x101c50384a1048e 0x41c1d383ab081a)) (q (w 0x1ec0f8807d157e 0xbc28884ff0022 0x9d203dc3c70b42 0xbc27f807b00aa) (w 0x1082017c5a1078e 0x18740058011044e 0x45c2888abf09fe 0xbc12185a103e2))))) (q (q (q (q (w 0x1274027400b878e 0xe9c20d8421080e 0xbc12185a103e2 0x132005c00b078e) (w 0x882008c011092a 0x2a026c2270c3a 0xbc02683c70022 0x2c8c138400b8b42)) (q (w 0x7c42d0804d084a 0xf1c01784e50486 0x162005c00b0956 0x262c498401180ae) (w 0x24345c084a901a2 0x9cc071889e805f 0x2e042548025005e 0x111a017c00b121a))) (q (q (w 0xf1c49885530b22 0xf7c144404d8016 0x13401783c71812 0x3dc5d5402f921a) (w 0x1a4c19983f2809b 0x1a92027c0030846 0xc5be40558ef2 0x14a441940579066)) (q (w 0x1ee49a87be80b3 0xf2420480250519 0x12842fd407d88ae 0x1bc315408f8b2e) (w 0x10e02186a881a3 0xff206fc0710d0d 0x152022c063008a 0x1484238405581f6)))) (q (q (q (w 0x4362d3840881db 0x15a088c14f1235 0x280c32141178a06 0x14cc347412f83fe) (w 0x13f434441378a6a 0xa8c37141a18a1e 0x2d141cc839d06fa 0xb0413b42218532)) (q (w 0x1ff40d787b28447 0x6bc3df42279402 0x40c3df41af9012 0x1efa11cc1ed0207) (w 0x7b411fc7e30372 0x91e28682438266 0x2741618b13173d 0x6740114267871a))) (q (q (w 0x14ac19680ad172a 0x99c251850b173e 0x90c09981a30f2a 0x4cc42282390382) (w 0x2242988ae28047 0x8c33382430346 0x1e540998393048e 0x246c11c81c10266)) (q (w 0x6bc0998239038a 0x20da011c1ed0266 0xc3af419d8006 0x67442241c1908a) (w 0x8e65fd8bbc833b 0x106c210842500ad 0x144c08d41c18382 0x16b40aa42438992)))))) (q (q (q (q (q (w 0x26e24e809a848f 0x96a03cc07913ed 0x14bc09b425b88ae 0x99e0018bb6826f) (w 0x1142007c00f0575 0x75427341db83b6 0x9ce20c8a6a84df 0xd20cac49b0329)) (q (w 0x162413d403580fe 0x9d62d985b680ff 0xed20f8c1f10a2d 0x16cc3a842778746) (w 0x9ee1c5855c84f3 0x22a026c4dd0099 0x3d400e408b8bce 0x1561aa8054803b))) (q (q (w 0x552140c5ab02a9 0x16740aa42898b46 0xa5618581548517 0x55214fc30302a9) (w 0x2340aa42a3858a 0x1de03b8154811b 0x552152c30902a9 0x21c0aa41e583ca)) (q (w 0x556117822a810f 0x83a115c22f0459 0x8bc164420f845e 0xaa611785ae845b) (w 0x822048c22f0121 0x8bc1054209845e 0x836117820c8417 0x12fa117c0630b75)))) (q (q (q (w 0xe435442ab8d3a 0x3dc54e86af029a 0x644b942ad819e 0x263452240198036) (w 0x6415681770d7a 0x3dc54e86af029a 0x6e09684d48033 0x2872156cbbf097d)) (q (w 0x8be2c486bb045e 0x3ec3f183950e39 0x204449c8349128a 0x1d1c2e8877a8577) (w 0x12ec01e872b08f6 0x16241d982bb082a 0x1d3c1a283490e1e 0x20440f5870d105a))) (q (q (w 0x104c239803c8577 0xecc0f5870d0576 0x114408870f0b12 0xecc49c833d045e) (w 0x204407e80eb0b12 0x29201ec70f0d9e 0x50c3d4803d0b12 0x1162968058807b)) (q (w 0x272c530804f00ad 0x8aa027c65d0aa2 0x11c06340598152 0x9404840478196) (w 0x3f62e081f2814b 0x116402481810381 0x271c2c885530522 0xecc050404987ca))))) (q (q (q (q (w 0x7ae4aa89da8143 0x7ce14583e50b99 0x106457d824507e5 0x9161e9828c845f) (w 0x122040c3db0101 0x834140428d83de 0xedc12142bb957a 0x167c254800d000a)) (q (w 0x12a40f5400d957a 0x58405781c083d7 0x2be0cd819f02be 0xa743ef82831439) (w 0xa761a182de8487 0xda160c705077d 0x13e402b403780ee 0xa3c05840778a12))) (q (q (w 0x1f1459284f11256 0x2c629683eb09d2 0xb0e169811b1865 0x177427b89cb00ad) (w 0x2ac02c41d983b2 0x272c27b811680b3 0xb260568056858b 0x8aa154c2a90821)) (q (w 0xeb412a42cb851e 0x14602882ca84ab 0x2f42031c063075d 0xad2165c4b30692) (w 0x27c01b406d80da 0x72c61080570382 0x5ce1a48172806f 0x101a15ac3e51165)))) (q (q (q (w 0xb361e083e5086e 0x72c5a582c90191 0x2a1402b42c98546 0x5c0cc853502fa) (w 0xd841b8838f0156 0x67428081cb027a 0x98c29a89d682fb 0x72c09e8491015a)) (q (w 0x88420b4263833a 0x88628e84730a7e 0x18e1fc806307fd 0x114c02b816108c5) (w 0x7341b485010a2a 0x3a44a042cf833a 0xb66084889e85ab 0xb76381868d04c1))) (q (q (w 0xa560018295112d 0x86c3ab82c90f29 0xa8c13180368593 0xa0431340378b7a) (w 0xa96152889e8503 0xb8607185bd0381 0x20ca172cc3f1001 0x1d02139c37704e6)) (q (w 0x11ec01d42e796ce 0x54c02b403b855e 0x54e0ce85010a2a 0x95e12b8a731885) (w 0x82206ac0f701a9 0x2b4444f42098726 0x6a41a38a5485d7 0xbb629788090706))))))))) (q (q (q (q (q (q (q (q (w 0x23f2177c0fb1241 0x1f8c17782ed05d6 0x14b4294811685db 0xc18388ae822f) (w 0xc1c44b42ef8212 0x30a179c11505e3 0xbc2061c37318aa 0xd4c08542f18006)) (q (w 0xa7e14f889e8217 0x233405742fd916e 0x20ca057c09d12de 0xe2409e88cd180a) (w 0x1e5217fc1df0a02 0x14c58b42398472 0x59e0b3868880a7 0x69e1038acf034d))) (q (q (w 0xa4614889c71261 0x5c414582cd1199 0x86c0c0803e859b 0x67428784fd0342) (w 0x2d9423e8a94807f 0x1b720c0c8eb0f2a 0x4320d0c34306a6 0x21c1e4842307be)) (q (w 0x33c2f440879842 0x2b1c0a6827d0652 0x2d3c0db8177073a 0x4360e2834701de) (w 0x254c289894f1289 0x250447588c70e6e 0x4343f188b71236 0x1c0c35b868d0d82)))) (q (q (q (w 0x250423d88c70e82 0x234c48d88b711d6 0x2a8c47e410d9272 0x231c39b897b021a) (w 0x246c45b894111d6 0xb361668930821b 0xb3616685b11011 0xb3447e8adb1545)) (q (w 0xc063df834701de 0x1c0c4c180c50a85 0x18f43bb877508ee 0x249c1a485c10d72) (w 0x24e4289802f128a 0x22dc4a081c511a6 0x5742a140c59236 0x1c043a0824b13d6))) (q (q (w 0x2532181c6b50d6e 0x2b8403a897b0e6e 0x1a4433f81230002 0x7434240018072) (w 0x412586fb12f6 0xc0c0a6885f0072 0x71434080f7038a 0x25ec342400181ee)) (q (w 0x23f200ec737179e 0xc043f180c50002 0x24e44a0810d07ee 0x1efc14f88b711a6) (w 0x19ec3a640019236 0x1d040db8b4f0a86 0x1ad435b89a50e02 0x1d61a381c50d5e))))) (q (q (q (q (w 0x5dc35e897905bd 0xe403486a9019e 0x16c403a8be5029a 0x24e40778347038a) (w 0xa7c45b87e311a6 0xe6475891b0f7e 0x1b2034c501006d 0x51c0a6827f023e)) (q (w 0x1d0438186b70736 0x148c14283450056 0x3160e2831f0706 0xb7428e852118a1) (w 0x2964514838106fa 0xd2431b89ef0eee 0x3144048069128a 0x71446989390302))) (q (q (w 0x52a034c8eb0bf2 0x9fc03686dd0cee 0x1d0438186b71686 0xa141a2833d0056) (w 0x71418f83830a46 0x1e5427f80368057 0x25141a48a2908fa 0x39401588090a26)) (q (w 0x234c49c806901e6 0x17e448d88b7038a 0xd5a015c89f11d6 0x314404803784c6) (w 0x3dc5498181128a 0x714469802b11fa 0x23ac2fc891b116e 0xa7c0008039113e)))) (q (q (q (w 0x146c350402b8f7e 0x4f45468acd128a 0x22dc0e285b11012 0x2b6c25f4039913e) (w 0x22dc1a3803911fa 0x14440b3403981de 0x1bc40e084d3020e 0x12a4043889f01c6)) (q (w 0x1a60ce80390fc6 0x10ac0ae824d181d 0x150c2a48ad701da 0x1d041308205097a) (w 0x1adc4d2897b0e02 0x3dc0e286af0d6a 0xb740ae8c0e80db 0x1cbc23c80b90e06))) (q (q (w 0x7457085430a92 0x53402e80650d52 0x1404164806d10be 0x7144698939030a) (w 0x251407b83f70bf2 0x1a04404401d9526 0x23f407b801d00bb 0x1f8c45b81c500d2)) (q (w 0x1efc000802b0072 0x24c2000c29f1236 0x1c0c0fa875703e6 0xd242e086b90eee) (w 0x1f8c2898945113e 0xa7c45b8941059a 0x171445e802f124e 0x6743df891b0002)))))) (q (q (q (q (q (w 0xae4e18944803b 0x22f42d88809007e 0x42e2801d048e 0x1efc14f88b71236) (w 0x227c1708808807f 0x144c4a28349024a 0x7401f87e3010e 0x12a414f88b7038a)) (q (w 0x246c00085c5117a 0x171406f40018f7e 0x1f4378401d91d6 0x2643448aef099e) (w 0x2514287889f09fa 0x740178927186a 0x1efc3f181bb01de 0x12a44a080011236))) (q (q (w 0xb04153403f833a 0x284c2c28b59037a 0xd0c16d86d712a6 0x3cc3a087370e72) (w 0x744618a311452 0x11ec03885c51272 0x7ea032c8eb0b16 0x1a60ce8387015a)) (q (w 0x2ac00b825b018d 0xe7c1ac836504f6 0x82c09e838900d2 0x6c40e188090f2a) (w 0x251433280650346 0x12dc4a080010a26 0x6743df891b007e 0x20240d88544802f)))) (q (q (q (w 0x144428d88cd0776 0x1d1407981710ac6 0x26243b883371262 0xbc49383f7096e) (w 0x1d6412181a10e0a 0x3f437586cf0e6e 0x2b540ff8513128a 0xfc00b802f124e)) (q (w 0x448d87bf1272 0x1abc42f40179282 0x6ec07b8a9d0032 0x3dc45e8a9c8033) (w 0x1b040ba406591fa 0x1a5c067872f012e 0x17c53286a9097e 0x5344f58ad70a92))) (q (q (w 0x1abc39b8af310be 0x36400c835100ca 0x23f445e81bb01ee 0x6aa02fc93911a6) (w 0x22f447e805f06c6 0x82a02fc91b1282 0x1963ca851505fe 0x23f407b80d900ba)) (q (w 0x1f8c48d8941117a 0x445b801700be 0x2c3c2a040698f7e 0x1c3c39b835d1486) (w 0x23ac54e847b0d5e 0x6c4032880880db 0x23f407b80d900d2 0x1f8c48d8941117a))))) (q (q (q (q (w 0x445b801700be 0x3dc03640658f7e 0x1efc47e8001117a 0xab449340699236) (w 0x9744e3822a80db 0xb4405680a90bea 0xe7c15f83870572 0x77c105813d0712)) (q (w 0x6c4340407d833a 0x1a4036807d1012 0x251433286590676 0x3dc06c879500ca) (w 0x246c4a088bd11fa 0x22dc00b805f0fc6 0x251200bc7bf0002 0xbc2898927154a))) (q (q (w 0x162c173405f9282 0x23ac00e8071118e 0xfa00ec2af038a 0x250400b801d00be) (w 0xfe3df891b0002 0x17e1a3810100cd 0x32404e82930459 0x122c2338bcd033e)) (q (w 0x20cc4668689015a 0x174280819d0396 0x53408e805b0a2a 0x234c49c830310be) (w 0x2a4c4a2801d0726 0x1f8c07b80d90f2a 0x250448d81c500be 0xfc47e8001117a)))) (q (q (q (w 0x5e48d80170f7e 0x754105813d06b5 0x1d46178809116e 0xa1c3a08945050a) (w 0x53428d86af0d6e 0x17140c080710aaa 0x4469893911d6 0x3bc48d81bb002e)) (q (w 0x249a00ec19d0f7e 0x302201fc02f17f6 0x196254811d15de 0x1e5425081971261) (w 0xfc0a2805b00d6 0x246c0dd800100ca 0x1f8c00e87bf01de 0x1b844a2403f802e))) (q (q (w 0xbc49381ff007e 0x43df87e3003a 0x1afc03f8278803b 0x42c14e86330cf6) (w 0x26944a982070e82 0x148435786b30d6e 0x1c42aa814d0a3a 0x3fc1c4820a807f)) (q (w 0x14c28888cc80cb 0x4f41c48c210382 0x73425485bd04c6 0xfc0e18795113e) (w 0x17142fc88d31272 0x744758513128a 0x1efc48d8001002e 0x20240d8803e80a7))))))) (q (q (q (q (q (q (w 0x1714289894500a6 0x1efc469893911d6 0x5c2fc80011236 0x30840e0403f803a) (w 0x12a42de80e30b86 0x512033c89f00a7 0x1224204805b17f6 0x1bc461083c907be)) (q (w 0x6c444f8847023a 0xbc49380671012 0x246c3df88b7007e 0xbe00e80170002) (w 0x1d042a4846b0441 0x53435a86b70e02 0x23ac2e280710aaa 0xfe0e288d31272))) (q (q (w 0x1a661f85131289 0xfc03ec0671012 0x448d87bf005e 0x117c26b402f803a) (w 0x14444668057033e 0x227c09e84a909fe 0x22dc0e6889f0712 0x11cc1ee83fa807f)) (q (w 0x1fc21885cf0826 0x279c3a781a10e1a 0x284c33a81210cee 0x1ce41a986b70dae) (w 0xa1429d89570e82 0x6c403880f30a46 0xfc4048513128a 0x234c49c88eb0b8a)))) (q (q (q (w 0x2c0c142403f8bf2 0xad4498407f8362 0x1bc461083c90912 0xfc033889f108e) (w 0x1c0c110403f9236 0x28a452c877708d6 0x2514033c3490c6e 0x71446989390a26)) (q (w 0xfc03e85c511d6 0x246c3df801d005e 0x94a00ec0170002 0x6ec017c0f71586) (w 0x19411c8926807f 0x61400c833b001e 0x22dc01f80f711a6 0x22f43b68945185e))) (q (q (w 0x23f400087bf1236 0x2022007c017003a 0x1efc48d800f0322 0xe2007c01d11fa) (w 0x246c45e800f0726 0x192007c7bf003a 0xe645b8c2f06d2 0x9c0b0822304bd)) (q (w 0x2d405280910306 0x126c04f85d5008e 0xfe0ce82c7032a 0x82c13189e100ad) (w 0x2b0c1ae811d007e 0xe44a286590676 0x6c40e188090f2a 0x2644493802f0346))))) (q (q (q (q (w 0x22f400b800111d6 0x7447e80f71236 0x22dc00787e30f7e 0xe2409e82ce805f) (w 0x148413c40398416 0x26d42a48ad70856 0x254c3a084bd0c66 0xfe35786b712f6)) (q (w 0x65406588bf015d 0x1e5402d84a1058e 0x217c5de814d023a 0x11e0ce81cd01ee) (w 0x11c357876f007d 0xd4c07b85f911a6 0x3dc54e403f8cb2 0xadc13e864e808f))) (q (q (w 0x83c04782350bc6 0x864115805b03f2 0x97405581950256 0xb4c0cc851b119a) (w 0x1df444f838906be 0x24e449380470d9e 0x22fc13785f90f7e 0x2ca409a815f039a)) (q (w 0x1e5425088b7058e 0x9f413f864e80fb 0x86402d8235056e 0x146c466825d032a) (w 0x1df444f835f05a6 0x1f40ff876f0d9e 0x12841638b2902be 0xd4c01f81c30f2a)))) (q (q (q (w 0xe44a286590686 0x5c2fc80011272 0x23f407b891b117a 0x3c3f187bf003a) (w 0x1cda017c02f116e 0xbc4048285008e 0x7447e891b117a 0xdc3ca402f8f7e)) (q (w 0x25143578bbd113e 0x17402380f71526 0x3c3f1802f038a 0x7447e88bd01ee) (w 0x448d87bf002e 0x63414d80bc8003 0x1ac04981450cee 0x5940f3400f82b2))) (q (q (w 0x249c0ff80b2802f 0xbe28387e2803b 0x453189451382 0xdc077802e806f) (w 0x2c22017c0010f7e 0x2b0a01bcb170ae6 0x14417c403981ee 0xfe1b98b170c42)) (q (w 0x1cac3948adf034d 0x162c158847f097e 0x1e541968b9e808f 0x67c01f8553008e) (w 0x78c475852f0712 0x18cc271808a808f 0x1cb44ac87750c9e 0x6240c384bf0e4a)))))) (q (q (q (q (q (w 0x47402388090316 0x227c01c825306ba 0x2504036807111a6 0x26fc1a1876d0fc6) (w 0x1efc07b88eb1596 0x298c4a2802f11fa 0xbe45b82fd0002 0xe64af8c4f1065)) (q (w 0x11e4af8c4f00ad 0x842028c19d04bd 0x674109405b833a 0x1b60ce868880bb) (w 0x2a0203ec19d092d 0x6741b54087833a 0x23e0ce865a8117 0x2c32048c19d1631))) (q (q (w 0x6740424097833a 0x2760ce8612810b 0x6b2003c19d000d 0x124498409f80d6) (w 0x23f407b801d134e 0x25144a087bf0326 0x126000889f14c6 0x74024852d0521)) (q (w 0x3dc4a08a63128a 0x1efc000819311fa 0x7645b802f05fa 0x1ddc34689670f7d) (w 0x298c4a283550c6e 0xbe3f18001116e 0x9e41c285270145 0x56c049809504ea)))) (q (q (q (w 0x5e4085829d0c76 0x26944a986c302ee 0x51435786ad12e2 0x2b32024c35501de) (w 0x155c024811d04b2 0x298c4a288d31272 0x1efc17e80710bf2 0x1e540d181d91012)) (q (w 0xb140f187e3002e 0x445b801d0cc6 0x5e405b800e8093 0x1a7c35a86ab02ee) (w 0x4bc17186ed0dde 0xd54077807103fe 0x3c0248926801f 0x68c0f187950fc6))) (q (q (w 0x76416280171012 0x25143df88d31272 0x22dc00e866314c6 0x3e47582fd0002) (w 0x15c01b826d049d 0x25a40b6803f00a2 0x67c10b832f09d6 0xe24032832d0336)) (q (w 0x1e5440482c70a5e 0x5ac08e81a3034a 0x2a74357835d04a6 0x743318a6302de) (w 0x2b2c44f8001116e 0x23f44c8892701ee 0xbf43df88eb001e 0x2e7c1bb8930802f))))) (q (q (q (q (w 0x26444938001003a 0x1efc475800f11fa 0x3e00b87e305fa 0x3c01781e304a1) (w 0x445b801d0cc6 0xb7c4d482aa801f 0x18454e86fb0496 0x2a74357814d002f)) (q (w 0x24e428288fd1596 0x2504475800111a6 0xd1c3df80ef047e 0x272200ec00f0fc6) (w 0xca436e86c7003e 0x5e416b83990542 0x63c35586fb02ee 0x744a286a50e7a))) (q (q (w 0x8fc4a089390aae 0x1f8c1a387bf01de 0x2484000401d801e 0xecc00b8a56803f) (w 0x234c49c801f00f6 0x1efc077823f11d6 0x249c00787e3068e 0x5c0938944802f)) (q (w 0x3bc1a3801d124e 0x25043df800f0fc6 0x762868000802f 0xbe000850d002d) (w 0x201bca9311f9 0x141c01b40498a0e 0x400b802f128a 0x1e5200bc7bf001e)))) (q (q (q (w 0x123402686170546 0x23f42dc8bb30d5e 0x432b85d30a0a 0xa2447587bf001e) (w 0xba44044017802e 0x8fc0008125113e 0xbe00787e3068e 0x1efc00b8945006e)) (q (w 0x5e00787e3068e 0x23ac52387bb0e5d 0xbc4a2404d8f7e 0x249c02688fd003e) (w 0x5e00787e3002e 0x14344a28049006d 0x5c3df800f0002 0x5c104800e802f))) (q (q (w 0x4f44af8bb2802f 0x23f43df80d51012 0xd1c00080170326 0x7e44f800f0fc6) (w 0xca401084330d29 0x1aac1cc817702f2 0x1a9415982a10df6 0x63c4288055102a)) (q (w 0x25141a389391282 0x1f8c00f802a8043 0xf940da401f8f7e 0x7600e801e8057) (w 0x2024285813d0071 0x1ddc44f87031086 0x744a283490c6e 0x40078017003e)))))))) (q (q (q (q (q (w 0x25c0e040018f7e 0x5e1348000801f 0x22da00ec03f033d 0x43c122401f802e) (w 0xde26c8604805f 0xbaa01cc2a50001 0x23f44c185450a36 0xabc1ce80370e02)) (q (w 0x4475847b0072 0x1f8c1a381bf1282 0x6a01fc91b003e 0x268c2d88809119a) (w 0xf94000808d0516 0x130c23482548037 0x23f428d80fb0a8a 0x25ec4c18265046e))) (q (q (w 0x227c37d87010262 0xfc498801b1506 0x246c00f81bf068e 0x6e4a087e30002) (w 0xfe000811715a1 0x126000834d1765 0x68c0d485dd1011 0x3ec02486670042)) (q (w 0x15c1c9803f11fa 0x40988c4f069a 0x1f8c00f889f1262 0xbc007401b8036) (w 0x3e254860304e6 0x8625b82ed0001 0x150c46886fb0441 0x6fc1b18a9d006e)))) (q (q (q (w 0x3022017c4d901f6 0x23f456889db08b6 0x23ac49c88d3005e 0xe448d87e3003e) (w 0xde000889f0262 0x1a3400789fb124d 0x18dc017877711fa 0x23ac00d893911a6)) (q (w 0xe449887e3068e 0x251448d801f0002 0x74c4a2400f806e 0xd1c17480211012) (w 0x8600f800f0fc6 0x195c5d985eb0161 0x24c4000800f0036 0x7e42c687f0805f))) (q (q (w 0x1544e48927075a 0x23f441980fb0142 0x4c4010834d189e 0xd1c475801b113e) (w 0xe4000800f0fc6 0xbc4a28931003e 0x86c0428196801f 0x7bc09689e11316)) (q (w 0x13b430e84f28043 0x227c1f2813116d6 0x3c49880218042 0x2352017c0010036) (w 0x24c40f787ab0e16 0x6c007802f093a 0x1854419400f8002 0x4c1ab401b919a))))) (q (q (q (q (w 0x4b457781fa8027 0x178c0d3402f8952 0x71c24c875d0e76 0xabc2c5847b00de) (w 0x1f428a88cc806f 0x3c498812d03b6 0x1864325403f8002 0x4a401b833b0b7e)) (q (w 0x162c01f879502f6 0x250401788fd09b2 0xde000800f1262 0x1e5428d81db0121) (w 0x25141a4817b132e 0x23f426c866d006e 0x3c000812d005e 0xe4c4a0847b1262))) (q (q (w 0x1a447e402f9236 0xbc404803b09b2 0x23ac0078941003e 0x6a017c0391236) (w 0x2bbc3b9401b825a 0x249a01bc9e10952 0x144c0178931178e 0x299c01e403b801e)) (q (w 0x23ac26c80390002 0x23f401d803d9236 0x5c45b800f0a26 0xde09680368077) (w 0x11a4031823307f5 0x15bc30b83db075a 0x58c2eb894b09ae 0x20cc04584e1095e)))) (w 0xfe14b8939119a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136353871495221),(1,2040039),(3,574474001627545014367587590276),(4,16644874292),(5,132506520821961),(6,5132066196709150427745339216814133),(7,136353871527989),(8,896320791733747847),(9,76473708644070286712610969),(10,131956026753228),(11,136353871831093),(12,1967611634693235165324981957795865),(13,614083246849330299824701153433),(14,38219808106123012211099813651244302377),(15,136353870774325),(16,74962293187205210490609817),(17,100609676443681),(21,8560329705424642711685),(23,9150666047630238875701),(26,7231862353554964619397),(27,9150553451588482211993),(28,136353870684200),(29,9335169517164353355829),(30,614085967264447762735372443701),(31,40784391182904476312400557063587862133457845085713637515377604752924204589339354662772754),(33,2619734912536380850180),(34,1117016417613045964),(35,1013428127350202518),(37,8560302679977648242821),(39,9187564039927511048352),(41,7933059328928937926813),(43,14631420108),(44,8486254462465070981161),(45,103915527053364),(46,139100905914420),(47,2292130188351624967088196232126489),(51,20771337609744264274104126972476334112),(52,74961259836200881274396703),(54,981902929958609095),(57,1026874044844417049),(58,46691283527550123795728364647942955033),(59,16980385998),(60,954873082366664793),(61,1117002668951937109),(63,3579064684110969749512),(64,118211794952263),(67,549700692219197856098387468438),(68,131956496515229),(71,8560302678328783478967),(76,139104328786126),(77,123709689569481),(78,132503634845841),(79,84626320145663420233056273),(83,562985689696952349),(93,60452046801771206751461407),(95,495449289687171103),(96,4612194980716524249161),(97,569512871704780454913102643334),(102,2109588500407897874208609993408520),(104,257513593465923039463133675537),(105,138555176222816),(107,4361238031037259339522879969820697),(108,34155733468802882713321489),(109,16711745608),(110,7859236311740372279349),(113,968389382095954055),(116,16712073328),(120,139104932995273),(124,3726535069304258691113),(128,34155880939179279103795225),(129,1245208),(130,122060220391571),(132,2039990),(136,1835104),(137,11806479192864413949969),(138,16711680064),(140,8892375595753301155976),(141,5756068780064155664437),(146,562985691576008735),(153,16711606324),(155,1004420928095117408),(156,8523251546600273862791),(157,16711975012),(160,107),(167,16711942240),(168,1030000268751005144916731174944),(169,76472491095887937220558993),(170,819750800901324841),(171,15436906723),(180,968376734893375635),(185,864776898751209525),(189,29319698081410241320525841),(190,626470505591985433147398660241),(191,4612140917726900461600),(201,123709488275657),(215,1116979579207557153),(217,11806208975237504294929),(224,9798992004),(232,95118829854772),(240,846774597487591476),(242,12281348136),(245,8486470664937689759878),(246,12282175540),(247,1040449724912705683),(248,626467786025530756280627101897),(251,1182071539703720489834797261730564286609301512),(256,89464348029139843910148101),(257,12282388532),(262,864791194214244393),(266,26599504284276740992450568),(270,16644579380),(271,968361341596360756),(275,1008893188150665249),(277,1035923583015108649),(279,4665481634772789365172564762230837),(280,1126024165952250003),(285,2040022),(286,64987142326133364151984153),(287,1116978479695929377),(288,4868350296952988682477744485089430),(290,1031442526463230085),(292,16711843924),(296,77380403053824954267336861),(297,693321382779709518946624544788),(299,26598766378489943393730577),(305,72845713664078841734471825),(307,2039961),(309,77380587624862778054598816),(312,214),(315,3136297812335899353094),(320,140754200436776),(326,8855477612803018793113),(330,2039848),(332,1441187618040913952),(340,5030631862446118527668895565807657),(349,76473745654647078184484917),(353,527424420936141807935334416437),(357,562985691710398512),(362,1966192),(363,11806479192864883712025),(364,182),(370,8486213911373505110069),(372,1013428127954034847),(375,2039872),(376,2040001),(377,16711991360),(378,8560329705974398378119),(381,12953509940),(385,5699636905115111169562333051002912),(399,436884902009806879),(403,4058707070319363227680),(405,15384863813639971528733),(422,8523409190181364228249),(442,2292130184724220264900957787332628),(443,1085494519158989007),(476,8412674679794329354372),(527,15385039467768931754009),(535,26598766387497142648487953),(549,176477522534468),(551,923348437818286213),(578,2271892347914856037619194541916176),(601,229256563531829),(613,89464679944432381115809817),(628,72846562295392469364818062),(632,1013428126947205273),(713,136905372770529),(728,436884901539864605),(737,968389382498754719),(759,77380144848943670346776751),(774,812119194395110487953636663321),(781,136905372737737),(790,959382182841000069),(796,37783101313542316703850521),(802,16912449632),(806,257520848090868998546473385992),(826,84628386370159656816549910),(827,14647012049144898576388),(828,136902150586440),(830,1823994134176776196),(832,3579064713798253535252),(838,3547445),(841,123709756727494),(851,250090487439953610268752379912),(852,2435105338364073656324),(856,118210789040275),(858,3514649),(859,3547417),(869,3252519),(877,13577312602188096856112),(878,1783483730447679532),(882,138555311210687),(888,1117010917370028164),(897,3547457),(916,3481969),(974,76473745654667421163258044),(981,8892371098750474723463),(1044,1040455223679312073),(1050,14905446628855839596585),(1057,1441187618913247257),(1071,84628386424209449414762518),(1072,89464680084040120937947153),(1128,1585320401054589001),(1130,136349240836228),(1169,14056927926662725967904),(1173,8781690632659889864870),(1193,3416445),(1199,1013428127551529110),(1210,3121473),(1220,208915598811237),(1224,3726625148993387438105),(1225,1013428127148531847),(1241,16710533144),(1254,3449113),(1258,169335864131637),(1260,77380144848956864352092305),(1261,118211795796118),(1264,120410952949910),(1265,138555311251631),(1271,562985691710455840),(1273,136353871896775),(1287,9298127387684947132540),(1288,1441205211434975263),(1289,3449161),(1290,2892105),(1297,3449129),(1298,27985420348),(1307,1135007172125007933),(1310,229254080667716),(1313,99136086609449551411879961),(1323,26599504284276740992434184),(1326,3514697),(1329,139104865755329),(1339,96718677764131257546350633),(1345,11806425149670160670752),(1352,68723839246356),(1353,562996687028002841),(1354,29319698112917294421278728),(1360,124259512238227),(1362,4612194980714980483113),(1372,1080990367828746281),(1374,139104932995304),(1381,1117009261793714201),(1382,122060220833942),(1383,3481929),(1386,1117018059497611305),(1394,76170591758968490734878868),(1398,1878056575856975949),(1399,118211594543254),(1407,108312969494662),(1412,7932955736241568268447),(1413,118210788769887),(1426,999917328669024391),(1427,122060220833927),(1429,136905372795105),(1432,257511175503540295367743766536),(1441,1441187618107940889),(1484,1116978479696093205),(1487,136354543026333),(1504,140754200338633),(1507,9335137995816192082120),(1520,84628054328765230532993031),(1532,402943173855406043667550127828037798273060),(1536,8523413689382341042342),(1564,122060220833990),(1566,10330856773201271357448),(1567,563003284097769503)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2687887 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xa5c01f85d513b1 0x10f44ea8034807f 0x185c04e816911aa 0xde400d85d50936) (w 0x1ddc346803f0596 0x72431b88d10cd2 0x1c3c1bb80eb025a 0x227c17a84b30e6e)) (q (w 0x3841a4817b0f2a 0x246c45b84d91522 0x4007803711fa 0x24c42c68553128a) (w 0xdc47e803d124e 0x400b88b70076 0xbc01c88eb001e 0x246c034800e8037))) (q (q (w 0xd600f801b1012 0x249c61f8bc71289 0x24c401a88fd007a 0x6c404802f1236) (w 0xfac5cf401b803e 0x24c4007800109e2 0x18dc4ba8a76805f 0x3a01ac3490706)) (q (w 0x251201bc01b0a1a 0x202401c8037006a 0x6c4a0801f005e 0x24ac1478154803f) (w 0xfac2968b2509d2 0xe45cf834d0bd6 0x3c000801b003e 0x1b2c5fc401b9262)))) (q (q (q (w 0x179c37e86dd1446 0xc7c05f8a11068a 0x3e44a280131012 0x249c56a81ff154a) (w 0x40078939051a 0x250415789310036 0x246c00b88b70072 0x94428686668027)) (q (w 0x4009800f03ba 0x84007c0170036 0x4e000801b1262 0x20a43d5804b11a9) (w 0xf9400785970026 0x4498801b03de 0xd1c2d880188003 0x3e3d688bb0fa6))) (q (q (w 0x2009c13d0039 0x2042a04017852a 0x1adc56787411486 0x6623d84df0d66) (w 0xc54a81c505e5 0x3dc23d807109be 0x28542a0401b8492 0x2b341ed851b1486)) (q (w 0x7623d84df13b6 0x2c9c0e081351001 0x13241d6864d0a36 0x4740a480e1048a) (w 0x6406b81b1003a 0x11ec03884df0006 0x30f400e401f8952 0x6603884df0032))))) (q (q (q (q (w 0x760018ab9003d 0x146c61c80c30f25 0xa401680050c9a 0x70c26483b9075a) (w 0x6406b80e10346 0x11ec00d84a9003a 0x1c426f80031572 0x8ba002c003125e)) (q (w 0x143db40198a22 0x160008003002e 0x200dc0bb0fed 0x18da002c00501b6) (w 0x760e283491246 0xc4578a9311e9 0x86282814e803f 0xa645780351001))) (q (q (w 0x22d440381b90249 0xba40b980290fc2 0x53c2838897060e 0xc002802101a6) (w 0xc3db80170002 0x6e402f40218002 0x137418388af0053 0x143447a88970fba)) (q (w 0xc49780010006 0x1400b8021029e 0xbc400f402d8002 0x4002802d01a6) (w 0x400187b70042 0x99c000800311c6 0x115c61c40058002 0x13f404c81f100da)))) (q (q (q (w 0xbbc000401f8a1e 0x54c34088008043 0x1e4c3ee885f023a 0x136c06c80290606) (w 0x1edc47a81c501ee 0x19ac00f80031192 0x14f40a08bc10b4a 0x107c47a401f8726)) (q (w 0x54449987dd0a26 0x247c00e81c50202 0x7c0a080030f6e 0x1400b8003125e) (w 0x244a00ec0210002 0x7e5e080030ca6 0xb5c00180890fb9 0x23c31b87770e06))) (q (q (w 0x7c069866b0692 0xe4c5e085a5041a 0x4043ee401f855e 0xc489891f0a1a) (w 0x5c010801d003e 0x247a014c001000a 0x7c01480d3154a 0x400280170006)) (q (w 0xc3db8021003a 0x99c00080e90002 0x264447a40058002 0x164c4894017923e) (w 0x264444a401d8006 0x19c499401f911e 0xc26f80299192 0x7140a0859f157a)))))) (q (q (q (q (q (w 0x4406e8056805b 0x276c0f589e115de 0x1fdc4f7813d06f2 0xb44768c3f0692) (w 0x2af42548003038a 0xe4c14a859f041a 0x276c00c81368023 0x210c3fe813d159a)) (q (w 0xd2431b87770e06 0x2af4106801101a6 0x164c1c980030952 0x23d2008c2950b3e) (w 0x1c40e288c903ee 0xa5400181410033 0x1e2a016c01100f2 0xc7c12b87f702fa))) (q (q (w 0x23b43ce820d0676 0x236c0078a9301ee 0xa541c98079005a 0xc3db801d0022) (w 0x1f0c3f98074801f 0x1c426f867500fe 0x47409e801b038a 0x3411e851303d6)) (q (w 0xa541c980030576 0x360108001000a 0x137c084823d0051 0x238c00081c50006) (w 0x414a8003001a 0x8f400c400d8042 0xa540078003003e 0x4010800d00f2)))) (q (q (q (w 0x400188e3000a 0x462828110801b 0x244c44b82e91001 0x18dc3bb87031086) (w 0xc00880d30692 0x3600680210002 0xa540078003002d 0x14006800311c6)) (q (w 0xc3db80210002 0x2a4c499400d8002 0x19e408a400f91ea 0x142fc800d07ee) (w 0x8ac17c40118002 0xb0c11886e513c6 0x2b9408c80250236 0x14c56689e100ae))) (q (q (w 0x55c078813d0b86 0x83407180030016 0x17e41fb86790b52 0x2a8429c40178952) (w 0x7045668aef05a6 0x16c43f2862d141e 0x12a4071853d1016 0x55c106801705ca)) (q (w 0x19e407880030016 0x14f414a85f907ee 0x3c4001800e8017 0x89c092400b8016) (w 0xd240c980170ffa 0x23c2007c0f101a6 0x34c007861b1526 0x3c400882950016))))) (q (q (q (q (w 0x1edc0008005001a 0x413380010006 0xbdc02c819e8003 0x2e000890c800b) (w 0x600580010475 0x2e0a5804307f9 0x1352006c2f50381 0x142c023400f827a)) (q (w 0x4f40234011827a 0x260008008802f 0x7b200cc00105f5 0x424004401b8002) (w 0x2600080090266 0x78200ec00103a1 0x4101401f8002 0xa600089b28043))) (q (q (w 0x172016c00100b5 0x410e402f8002 0xde000821e806b 0x4ca01cc00100e5) (w 0x4011403b8002 0x600081e48047 0x2d0a01ec46d0db5 0x75c002403f855e)) (q (w 0x1efc01c8000800b 0x246c004889f0036 0xa2024c2950087 0x10c02480090072) (w 0xa602180031226 0xe6004813b124d 0x1dc324848d0bdd 0x227a021c02f0cae)))) (q (q (q (w 0x10a00dc2670036 0x40a021c02f057a 0x142400b401b8036 0x1ac430e800c8093) (w 0x165c01583e5000e 0x1c43534007893a 0x50c4758b99047e 0xae08a88b6801b)) (q (w 0x12e14a8001113d 0x7a026c95f00ed 0x102401980518062 0x13e424e850900da) (w 0x13437880830086 0x186c135850d03d2 0x8429e86450cae 0x191430d889f0092))) (q (q (w 0x2b2c00640338a7a 0x3601c88eb11fa 0xe001803b112d 0x19142868505001a) (w 0xe4c019804b0a7a 0x298a006c0290286 0x6c006802b05e2 0x9c4014853d0c8a)) (q (w 0xce0038930801b 0x112c0d940438052 0xa0c19340498766 0x19f436e88351662) (w 0x12e1c181210cee 0x295c07380f5042a 0x1b7437d8298809b 0xd040bf8677147a))))))) (q (q (q (q (q (w 0x1212029c38313de 0x52c06686af15da 0x134293852500a6 0x295c024834101ea) (w 0x14f40bf838313de 0x50c03d88d30052 0x23ac1d9801b00e2 0x6bc00080430072)) (q (w 0x141c47e8019116e 0x3400d81430052 0x10e404889f0282 0x6940538019116d) (w 0x227c40480430fc6 0x10e001800d0036 0x34421780410d51 0x1e541318b9e8083))) (q (q (w 0x22dc01188d30082 0x23ac0008185006a 0xba447e801100f6 0x1060a18029113e) (w 0xb4043801d003d 0x4c09c82250382 0x39c02083791612 0xecc52b80e101ea)) (q (w 0x44475807b00e2 0x50c01b81cf0002 0x23f409e80210a5e 0x22dc011802905d2) (w 0x12009c89f006a 0x44c1298795000e 0x2c2400087030d6e 0x27bc31b83790eee)))) (q (q (q (w 0x4c3f18b99069e 0xba445b88fd0046 0x50c44f80350042 0x1bea002c0290a5e) (w 0x1f343c38113144a 0x73c0eb8887146e 0x1974140804f0076 0x10c297800505e2)) (q (w 0x34318801b0052 0xcc47540058072 0x1444f80010b12 0x160c59580290072) (w 0xb541388029000a 0xf941e282a8800b 0x41426a84930382 0x142fc80171326))) (q (q (w 0x2409e80290a5e 0x9c012801e800f 0x264c00381050382 0x1e014852f0042) (w 0x39c35a8a5d0015 0xecc1ba86d501ea 0x23ac03d80710996 0x2c2447e8219000e)) (q (w 0x202419d837905d2 0xabc01f8a830736 0x50c002800115aa 0x227c01180210036) (w 0x2401488d3124e 0x8a44af8240800f 0x142fc813f01c6 0xa2005c0290042))))) (q (q (q (q (w 0x2c2c025400d8a1a 0x1ac04f811d023e 0x102457f80508027 0xcfc00987950106) (w 0x343f18b990696 0x80446981430676 0x249c0028ad5055e 0x704014819311fa)) (q (w 0xbdc60040178012 0x133c00f861d005e 0x11c00a8aff0062 0x20c2278409008a) (w 0x26c01080050bf2 0x1ac400581c10d26 0xcac00940158052 0x543ca886103fa))) (q (q (w 0x5c00687e31732 0x50c1c189310016 0x234c0a080230042 0x288c15782010df6) (w 0x26c358819311fa 0x2b5449389f30d26 0x1c37e89cd0002 0x1400d853d0c8a)) (q (w 0x2e0048029113e 0x2c404852f001d 0x2e44f802913e6 0x1832006c5050051) (w 0x94c1d98be104ee 0x249c00688fd1596 0x132c01e800911d6 0x2b54157800b11d6)))) (q (q (q (w 0x288c4e687290002 0x1c37e86ff1426 0x14014853d0c8a 0x2444f80230036) (w 0x1bec4a98988800f 0x1f8c0088809007e 0x170400080290c72 0x2e0048005124e)) (q (w 0xfc37d89530c65 0x1449385c10002 0x2b2c06040018012 0x440482e911fa) (w 0x1c493800b11d6 0x6c0028029113e 0xac13880030012 0x2d90032))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h59 h63 h64 h92 h108 h110 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u60 := (R u63 (R u59 (R u57 Z3000 57) 59) 63)
  have u51 := (R u63 (R u59 (R u57 Z3010 57) 59) 63)
  have u43 := (R u63 (R u59 (R u57 Z3011 57) 59) 63)
  have u27 := (R u63 (R u59 (R u57 Z3012 57) 59) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2687887 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3974 u51 51),(R u1 Z5 1),(R u1 Z5 1)⟩,Z899,Z1844,(R Z2883 u64 64)⟩,⟨⟨Z179,Z4046,Z179,Z179⟩,(R u21 Z1140 21),Z2031,Z3327⟩,⟨⟨Z488,(R Z4124 u43 43),Z488,Z488⟩,(R u92 Z1424 92),(R u110 Z2365 110),Z3618⟩,⟨(R u110 Z717 110),(R u63 Z1562 63),(R Z2646 u123 123),Z3895⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3993,(R u1 Z42 1),(R u1 Z42 1)⟩,Z971,(R u101 Z1894 101),(R u121 Z2944 121)⟩,⟨⟨Z289,(R Z4063 u27 27),Z289,Z289⟩,Z1191,Z2056,Z3399⟩,⟨⟨Z517,Z4142,Z517,Z517⟩,(R u92 Z1446 92),(R u63 Z2390 63),Z3670⟩,⟨Z776,(R u37 (R u1 Z1666 1) 37),Z2685,Z3922⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4010,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u92 Z1020 92),(R u101 Z1938 101),(R u110 Z3187 110)⟩,⟨⟨Z400,(R Z4084 u43 43),Z400,Z400⟩,Z1223,(R (R Z2141 u41 41) u58 58),Z3458⟩,⟨⟨Z559,(R Z4162 u60 60),Z559,Z559⟩,Z1504,(R (R Z2456 u46 46) u64 64),Z3764⟩,⟨Z794,Z1749,Z2764,Z3938⟩⟩,⟨⟨⟨Z150,Z4029,Z150,Z150⟩,(R u21 Z1077 21),(R u101 Z1998 101),Z3309⟩,⟨⟨Z459,Z4106,Z459,Z459⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2276,Z3524⟩,⟨Z647,Z1536,(R (R Z2565 u49 49) u58 58),Z3831⟩,⟨Z818,Z1797,Z2804,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3978 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,Z925,(R Z1866 u108 108),Z2893⟩,⟨⟨Z185,(R Z4051 u27 27),Z185,Z185⟩,(R u85 Z1158 85),Z2043,Z3335⟩,⟨⟨Z495,(R Z4128 u43 43),Z495,Z495⟩,(R u92 Z1428 92),(R u110 Z2369 110),Z3635⟩,⟨Z730,Z1585,Z2663,Z3903⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3997 u43 43),(R u65 Z65 65),(R u65 Z65 65)⟩,Z982,Z1905,(R u121 Z3137 121)⟩,⟨⟨Z331,(R Z4069 u43 43),Z331,Z331⟩,Z1196,(R u121 Z2093 121),Z3427⟩,⟨⟨Z543,Z4146,Z543,Z543⟩,(R u21 Z1461 21),Z2409,Z3710⟩,⟨Z780,(R u101 (R u65 Z1703 65) 101),Z2690,Z3926⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4014,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1038,(R u37 Z1960 37),(R u110 Z3204 110)⟩,⟨⟨Z404,(R Z4089 u51 51),Z404,Z404⟩,Z1230,(R (R Z2167 u108 108) u122 122),Z3500⟩,⟨(R Z589 u28 28),Z1513,(R (R Z2461 u46 46) u64 64),Z3782⟩,⟨Z804,Z1753,Z2768,Z3943⟩⟩,⟨⟨⟨Z156,(R Z4034 u27 27),Z156,Z156⟩,(R u85 Z1103 85),Z2011,(R Z3313 u127 127)⟩,⟨⟨Z465,Z4110,Z465,Z465⟩,(R u92 Z1325 92),(R u110 (R u101 Z2310 101) 110),Z3564⟩,⟨Z656,Z1542,(R Z2589 u122 122),Z3866⟩,⟨Z824,Z1801,(R Z2829 u51 51),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3983,(R u65 Z27 65),(R u65 Z27 65)⟩,Z929,(R Z1870 u108 108),Z2908⟩,⟨⟨Z191,(R (R Z4055 u27 27) u43 43),Z191,Z191⟩,(R u85 Z1168 85),Z2047,Z3357⟩,⟨⟨Z501,Z4133,Z501,Z501⟩,(R u92 Z1435 92),(R u110 Z2373 110),Z3654⟩,⟨Z748,(R Z1601 u127 127),Z2676,Z3910⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4001,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1002,(R u37 Z1911 37),Z3158⟩,⟨⟨(R Z347 u69 69),Z4073,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1201,(R u121 Z2106 121),Z3434⟩,⟨⟨Z548,(R (R Z4151 u51 51) u60 60),Z548,Z548⟩,(R u85 Z1484 85),Z2417,Z3733⟩,⟨Z784,Z1724,Z2698,(R Z3930 u43 43)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4021,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1060 85),(R u37 Z1971 37),Z3301⟩,⟨⟨(R u65 Z434 65),Z4096,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1274 121),(R (R Z2219 u108 108) u123 123),Z3510⟩,⟨(R u92 Z597 92),Z1517,(R Z2486 u108 108),Z3816⟩,⟨Z808,Z1757,Z2777,Z3948⟩⟩,⟨⟨⟨Z161,Z4038,Z161,Z161⟩,(R u85 Z1109 85),Z2020,Z3318⟩,⟨⟨Z472,Z4115,Z472,Z472⟩,(R u92 Z1369 92),(R u101 Z2317 101),Z3570⟩,⟨Z677,Z1546,Z2626,Z3876⟩,⟨(R u85 (R u65 Z862 65) 85),Z1813,Z2851,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3987,(R u1 Z36 1),(R u1 Z36 1)⟩,Z936,(R u101 Z1889 101),(R u121 Z2939 121)⟩,⟨⟨Z284,(R Z4059 u27 27),Z284,Z284⟩,Z1187,Z2052,Z3384⟩,⟨⟨Z505,Z4137,Z505,Z505⟩,(R u92 Z1440 92),(R u110 Z2379 110),Z3661⟩,⟨Z771,(R (R Z1629 u28 28) u64 64),Z2681,Z3918⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4006,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1013 u28 28),(R u101 Z1934 101),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨Z372,Z4077,Z372,Z372⟩,Z1216,Z2132,Z3447⟩,⟨⟨Z555,(R Z4156 u60 60),Z555,Z555⟩,Z1496,(R Z2432 u127 127),Z3760⟩,⟨Z789,Z1729,(R u101 (R u85 Z2742 85) 101),Z3934⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4025,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1066 85),(R u101 Z1987 101),Z3305⟩,⟨⟨(R u65 Z447 65),Z4100,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1288,Z2234,Z3517⟩,⟨Z621,Z1529,Z2554,Z3827⟩,⟨Z813,Z1763,Z2796,Z3952⟩⟩,⟨⟨⟨Z174,Z4042,Z174,Z174⟩,Z1129,Z2026,Z3322⟩,⟨⟨Z476,Z4119,Z476,Z476⟩,(R Z1393 u123 123),(R u110 Z2358 110),Z3614⟩,⟨(R Z697 u46 46),Z1553,(R Z2641 u123 123),Z3880⟩,⟨Z883,Z1839,Z2859,Z3970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3975,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z906,Z1845,(R Z2884 u64 64)⟩,⟨⟨Z180,(R Z4047 u60 60),Z180,Z180⟩,(R u21 Z1142 21),Z2034,Z3328⟩,⟨⟨Z489,(R Z4125 u43 43),Z489,Z489⟩,(R u92 Z1425 92),(R u110 Z2366 110),Z3619⟩,⟨Z718,(R u63 Z1563 63),Z2647,Z3900⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3994,(R u65 Z62 65),(R u65 Z62 65)⟩,Z972,(R u101 Z1895 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z305,Z4066,Z305,Z305⟩,Z1193,Z2057,Z3417⟩,⟨⟨(R (R Z538 u27 27) u43 43),Z4143,(R (R Z538 u27 27) u43 43),(R (R Z538 u27 27) u43 43)⟩,Z1447,(R u63 Z2392 63),Z3689⟩,⟨Z777,(R u37 (R u1 Z1672 1) 37),Z2686,Z3923⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4011 u60 60),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u92 Z1023 92),(R u110 (R u101 Z1939 101) 110),(R u110 Z3192 110)⟩,⟨⟨Z401,Z4086,Z401,Z401⟩,Z1224,(R (R (R Z2142 u41 41) u46 46) u58 58),Z3460⟩,⟨⟨Z565,Z4163,Z565,Z565⟩,Z1507,(R (R Z2458 u46 46) u64 64),Z3776⟩,⟨Z795,Z1750,Z2765,Z3940⟩⟩,⟨⟨⟨Z151,Z4030,Z151,Z151⟩,(R u21 Z1078 21),(R u101 Z1999 101),Z3310⟩,⟨⟨Z460,(R Z4107 u51 51),Z460,Z460⟩,(R (R Z1313 u25 25) u58 58),(R (R (R Z2299 u41 41) u46 46) u61 61),Z3525⟩,⟨Z648,Z1539,(R Z2567 u58 58),Z3832⟩,⟨Z819,Z1798,Z2806,(R Z3958 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3979,(R u65 Z23 65),(R u65 Z23 65)⟩,Z926,Z1867,Z2899⟩,⟨⟨Z186,(R Z4052 u27 27),Z186,Z186⟩,(R u85 Z1159 85),Z2044,Z3337⟩,⟨⟨Z496,(R Z4129 u43 43),Z496,Z496⟩,(R u92 Z1429 92),(R u110 Z2370 110),Z3644⟩,⟨Z731,Z1587,Z2666,Z3906⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3998 u43 43),(R u65 Z67 65),(R u65 Z67 65)⟩,Z983,(R u37 Z1906 37),(R u121 Z3138 121)⟩,⟨⟨Z334,Z4070,Z334,Z334⟩,Z1197,(R u121 Z2096 121),Z3428⟩,⟨⟨Z544,(R Z4148 u51 51),Z544,Z544⟩,(R (R Z1470 u25 25) u61 61),Z2412,Z3712⟩,⟨Z781,(R u101 (R u65 Z1704 65) 101),Z2691,Z3927⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4017,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1044 21),(R u37 Z1961 37),(R Z3206 u122 122)⟩,⟨⟨Z405,(R Z4090 u51 51),Z405,Z405⟩,(R u121 Z1265 121),Z2207,Z3501⟩,⟨(R Z590 u28 28),Z1514,(R u110 Z2464 110),Z3783⟩,⟨Z805,Z1754,Z2770,Z3944⟩⟩,⟨⟨⟨Z158,Z4035,Z158,Z158⟩,(R u85 Z1106 85),Z2016,(R Z3314 u127 127)⟩,⟨⟨Z469,(R Z4111 u60 60),Z469,Z469⟩,(R u92 Z1326 92),(R u110 (R u101 Z2311 101) 110),Z3566⟩,⟨(R Z668 u69 69),Z1543,(R Z2591 u122 122),Z3868⟩,⟨Z830,Z1808,Z2838,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3984,(R u65 Z31 65),(R u65 Z31 65)⟩,Z930,(R u37 Z1873 37),Z2909⟩,⟨⟨Z258,(R Z4056 u27 27),Z258,Z258⟩,(R u85 Z1170 85),Z2048,Z3372⟩,⟨⟨Z502,(R Z4134 u51 51),Z502,Z502⟩,(R u92 Z1436 92),(R u110 Z2374 110),Z3656⟩,⟨Z749,Z1606,Z2677,(R Z3911 u51 51)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4002,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1008,(R u37 Z1912 37),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R Z352 u69 69),Z4074,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1202,(R u121 Z2109 121),Z3436⟩,⟨⟨Z550,(R Z4152 u51 51),Z550,Z550⟩,(R u85 Z1488 85),Z2421,Z3756⟩,⟨Z785,Z1726,(R u37 (R u21 Z2710 21) 37),Z3931⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4022,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1062 85),(R u37 Z1974 37),Z3302⟩,⟨⟨(R u65 Z440 65),(R Z4097 u60 60),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1277 121),(R (R Z2220 u108 108) u123 123),Z3512⟩,⟨(R u92 Z599 92),Z1518,(R u121 Z2516 121),Z3820⟩,⟨Z810,Z1758,Z2790,Z3949⟩⟩,⟨⟨⟨Z163,Z4039,Z163,Z163⟩,(R u85 Z1111 85),Z2022,Z3319⟩,⟨⟨Z473,Z4116,Z473,Z473⟩,(R u92 Z1370 92),(R u101 Z2320 101),Z3591⟩,⟨Z692,Z1547,Z2630,Z3877⟩,⟨(R u85 (R u65 Z868 65) 85),Z1814,(R Z2853 u127 127),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3988,(R u1 Z38 1),(R u1 Z38 1)⟩,Z942,(R u101 Z1890 101),(R u121 Z2940 121)⟩,⟨⟨Z286,(R Z4060 u27 27),Z286,Z286⟩,Z1188,Z2053,Z3385⟩,⟨⟨Z506,(R Z4138 u60 60),Z506,Z506⟩,(R u92 Z1441 92),Z2382,Z3663⟩,⟨Z773,(R (R Z1631 u28 28) u64 64),Z2682,Z3919⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4007,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1014 u28 28),(R u101 Z1935 101),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨Z374,Z4079,Z374,Z374⟩,Z1217,(R (R (R Z2138 u41 41) u46 46) u58 58),Z3452⟩,⟨⟨Z556,(R Z4157 u60 60),Z556,Z556⟩,Z1500,(R Z2433 u127 127),Z3761⟩,⟨Z790,Z1734,(R u101 (R u85 Z2745 85) 101),Z3935⟩⟩,⟨⟨⟨Z141,Z4026,Z141,Z141⟩,(R u85 Z1068 85),(R u101 Z1995 101),Z3306⟩,⟨⟨(R u65 Z449 65),Z4103,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1305,Z2236,Z3519⟩,⟨Z622,Z1530,Z2560,Z3828⟩,⟨Z814,Z1765,Z2797,Z3953⟩⟩,⟨⟨⟨Z176,(R Z4043 u51 51),Z176,Z176⟩,(R u21 Z1130 21),Z2028,Z3323⟩,⟨⟨Z478,Z4120,Z478,Z478⟩,(R u92 Z1421 92),(R u110 Z2359 110),Z3615⟩,⟨Z698,Z1556,(R Z2642 u123 123),Z3881⟩,⟨Z894,Z1840,Z2869,(R Z3971 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3976,(R u65 Z19 65),(R u65 Z19 65)⟩,Z922,Z1851,(R Z2885 u64 64)⟩,⟨⟨Z182,Z4048,Z182,Z182⟩,(R u21 Z1145 21),Z2035,Z3331⟩,⟨⟨Z491,(R (R Z4126 u43 43) u51 51),Z491,Z491⟩,(R u92 Z1426 92),(R u110 Z2367 110),Z3620⟩,⟨Z724,(R u63 Z1573 63),Z2659,Z3901⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3995,(R u65 Z63 65),(R u65 Z63 65)⟩,Z980,(R u101 Z1898 101),(R u92 Z3096 92)⟩,⟨⟨Z308,Z4067,Z308,Z308⟩,Z1194,Z2058,Z3424⟩,⟨⟨Z539,Z4144,Z539,Z539⟩,(R u21 Z1449 21),(R u63 Z2398 63),Z3707⟩,⟨Z778,(R u101 (R u65 Z1692 65) 101),Z2687,(R Z3924 u27 27)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4012 u60 60),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u92 Z1026 92),(R u101 Z1941 101),Z3193⟩,⟨⟨Z402,Z4087,Z402,Z402⟩,Z1227,(R (R Z2143 u46 46) u58 58),Z3467⟩,⟨⟨(R Z586 u28 28),(R Z4165 u60 60),(R Z586 u28 28),(R Z586 u28 28)⟩,Z1511,(R (R Z2459 u46 46) u64 64),Z3778⟩,⟨Z796,Z1751,Z2766,Z3941⟩⟩,⟨⟨⟨Z152,(R Z4031 u60 60),Z152,Z152⟩,(R u21 Z1080 21),(R u101 Z2000 101),(R Z3311 u127 127)⟩,⟨⟨Z462,Z4108,Z462,Z462⟩,(R (R Z1314 u28 28) u58 58),(R u110 (R u101 Z2304 101) 110),Z3545⟩,⟨Z650,Z1540,Z2580,Z3854⟩,⟨Z821,Z1799,(R u63 Z2814 63),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3981,(R u65 Z25 65),(R u65 Z25 65)⟩,Z927,(R Z1868 u108 108),Z2900⟩,⟨⟨Z187,(R Z4053 u27 27),Z187,Z187⟩,(R u85 Z1166 85),Z2045,Z3339⟩,⟨⟨Z498,(R (R Z4130 u43 43) u60 60),Z498,Z498⟩,(R u92 Z1430 92),(R u110 Z2371 110),Z3651⟩,⟨Z735,Z1591,Z2674,(R Z3908 u43 43)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3999,(R u65 Z68 65),(R u65 Z68 65)⟩,Z985,(R u37 Z1908 37),(R u121 Z3150 121)⟩,⟨⟨Z335,Z4071,Z335,Z335⟩,Z1199,(R u121 Z2100 121),Z3432⟩,⟨⟨Z545,(R Z4149 u51 51),Z545,Z545⟩,(R u85 Z1475 85),Z2413,Z3713⟩,⟨Z782,Z1712,Z2692,Z3928⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4018 u27 27),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1052 21),(R u37 Z1962 37),(R u63 Z3231 63)⟩,⟨⟨(R u1 Z408 1),Z4093,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1268 121),Z2214,Z3505⟩,⟨(R Z591 u28 28),Z1515,Z2469,Z3810⟩,⟨Z806,Z1755,Z2771,(R Z3945 u27 27)⟩⟩,⟨⟨⟨Z159,Z4036,Z159,Z159⟩,(R u85 Z1107 85),Z2017,(R Z3315 u127 127)⟩,⟨⟨Z470,Z4112,Z470,Z470⟩,(R u92 Z1328 92),(R u101 Z2313 101),Z3568⟩,⟨(R Z669 u69 69),Z1544,(R Z2592 u122 122),Z3874⟩,⟨(R u21 (R u1 Z836 1) 21),Z1809,Z2839,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3985 u27 27),(R u65 Z32 65),(R u65 Z32 65)⟩,Z931,(R u37 Z1879 37),Z2910⟩,⟨⟨Z262,(R Z4057 u27 27),Z262,Z262⟩,(R u85 Z1171 85),Z2049,Z3378⟩,⟨⟨Z503,Z4135,Z503,Z503⟩,(R u92 Z1438 92),(R u110 Z2375 110),Z3658⟩,⟨Z759,Z1608,Z2678,(R Z3915 u60 60)⟩⟩,⟨⟨⟨Z87,(R Z4003 u51 51),Z87,Z87⟩,(R Z1010 u28 28),(R u101 Z1932 101),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z353,Z4075,Z353,Z353⟩,Z1205,Z2112,Z3437⟩,⟨⟨Z551,Z4154,Z551,Z551⟩,(R u85 Z1490 85),Z2426,Z3758⟩,⟨Z787,Z1727,(R u37 (R u21 Z2716 21) 37),Z3932⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4023,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1064 85),(R u101 Z1985 101),Z3303⟩,⟨⟨(R u65 Z443 65),(R Z4098 u60 60),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1280 121),(R (R Z2221 u108 108) u123 123),Z3514⟩,⟨(R Z613 u108 108),Z1519,Z2537,Z3823⟩,⟨Z811,Z1760,Z2791,Z3950⟩⟩,⟨⟨⟨Z164,(R Z4040 u43 43),Z164,Z164⟩,(R u85 Z1112 85),Z2023,Z3320⟩,⟨⟨Z474,(R Z4117 u51 51),Z474,Z474⟩,(R u92 Z1372 92),(R u101 Z2322 101),Z3602⟩,⟨(R Z693 u46 46),Z1550,Z2636,Z3878⟩,⟨(R u85 (R u65 Z873 65) 85),Z1817,(R Z2856 u127 127),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3990,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z962 u27 27) u51 51),(R u101 Z1891 101),(R u121 Z2942 121)⟩,⟨⟨Z287,(R Z4061 u27 27),Z287,Z287⟩,Z1189,Z2054,Z3394⟩,⟨⟨Z512,Z4139,Z512,Z512⟩,(R u92 Z1444 92),(R u63 Z2385 63),Z3665⟩,⟨Z774,(R (R Z1632 u28 28) u64 64),Z2683,Z3920⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4008,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1015 u28 28),(R u110 (R u101 Z1936 101) 110),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z378,Z4080,Z378,Z378⟩,Z1218,(R (R Z2139 u41 41) u46 46),Z3454⟩,⟨⟨Z557,Z4158,Z557,Z557⟩,Z1501,Z2435,Z3762⟩,⟨Z791,Z1735,(R u101 (R u85 Z2746 85) 101),Z3936⟩⟩,⟨⟨⟨Z146,(R Z4027 u51 51),Z146,Z146⟩,(R u85 Z1073 85),(R u101 Z1996 101),Z3307⟩,⟨⟨(R u65 Z450 65),(R Z4104 u43 43),(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2238,Z3521⟩,⟨(R Z639 u5 5),Z1532,(R (R Z2562 u49 49) u58 58),Z3829⟩,⟨Z816,(R (R Z1791 u43 43) u51 51),Z2798,(R Z3954 u51 51)⟩⟩,⟨⟨⟨Z177,Z4044,Z177,Z177⟩,(R u21 Z1131 21),Z2029,Z3325⟩,⟨⟨Z479,(R Z4121 u60 60),Z479,Z479⟩,(R u92 Z1422 92),(R u110 Z2361 110),Z3616⟩,⟨Z705,(R u63 Z1557 63),(R Z2644 u123 123),Z3882⟩,⟨Z896,Z1842,(R Z2880 u64 64),Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3977,(R u65 Z21 65),(R u65 Z21 65)⟩,Z924,(R Z1865 u108 108),Z2887⟩,⟨⟨Z183,(R Z4050 u27 27),Z183,Z183⟩,(R u85 Z1156 85),Z2042,Z3333⟩,⟨⟨Z492,(R Z4127 u43 43),Z492,Z492⟩,(R u92 Z1427 92),(R u110 Z2368 110),Z3632⟩,⟨Z725,Z1582,Z2660,(R Z3902 u27 27)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3996,(R u65 Z64 65),(R u65 Z64 65)⟩,Z981,(R u101 (R Z1904 u69 69) 101),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R Z323 u5 5),Z4068,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1195,Z2061,Z3425⟩,⟨⟨Z542,(R Z4145 u60 60),Z542,Z542⟩,(R u21 Z1455 21),(R u63 Z2402 63),Z3708⟩,⟨Z779,(R u101 (R u65 Z1698 65) 101),Z2689,Z3925⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4013,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u92 Z1029 92),Z1958,(R u110 Z3198 110)⟩,⟨⟨Z403,Z4088,Z403,Z403⟩,Z1228,(R u110 Z2161 110),Z3491⟩,⟨(R Z588 u28 28),Z1512,(R Z2460 u64 64),Z3780⟩,⟨Z797,Z1752,Z2767,Z3942⟩⟩,⟨⟨⟨Z155,Z4032,Z155,Z155⟩,(R u21 Z1084 21),Z2009,(R Z3312 u127 127)⟩,⟨⟨Z463,Z4109,Z463,Z463⟩,(R u92 Z1316 92),(R u110 (R u101 Z2307 101) 110),Z3546⟩,⟨Z651,Z1541,(R Z2588 u122 122),Z3861⟩,⟨Z823,Z1800,(R u63 Z2815 63),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3982,(R u65 Z26 65),(R u65 Z26 65)⟩,Z928,(R Z1869 u108 108),Z2906⟩,⟨⟨Z188,(R Z4054 u27 27),Z188,Z188⟩,(R u85 Z1167 85),Z2046,Z3351⟩,⟨⟨Z500,(R Z4131 u43 43),Z500,Z500⟩,(R u92 Z1433 92),(R u110 Z2372 110),Z3653⟩,⟨Z747,Z1596,Z2675,Z3909⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4000,(R u65 Z69 65),(R u65 Z69 65)⟩,Z989,(R u37 Z1909 37),(R Z3155 u127 127)⟩,⟨⟨Z343,(R Z4072 u51 51),Z343,Z343⟩,Z1200,(R u121 Z2102 121),Z3433⟩,⟨⟨Z547,(R Z4150 u51 51),Z547,Z547⟩,(R u85 Z1481 85),Z2415,Z3715⟩,⟨Z783,Z1723,Z2695,Z3929⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4019,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1970 37),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4095,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u121 Z1271 121),(R (R Z2217 u108 108) u123 123),Z3509⟩,⟨(R u92 Z594 92),Z1516,(R u110 Z2475 110),Z3813⟩,⟨Z807,Z1756,Z2776,Z3946⟩⟩,⟨⟨⟨Z160,Z4037,Z160,Z160⟩,(R u85 Z1108 85),Z2019,Z3317⟩,⟨⟨Z471,(R Z4114 u43 43),Z471,Z471⟩,(R Z1339 u122 122),(R u101 Z2316 101),Z3569⟩,⟨Z671,Z1545,(R Z2593 u122 122),Z3875⟩,⟨(R u21 (R u1 Z842 1) 21),Z1811,Z2842,(R Z3965 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3986 u27 27),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z932,(R u37 (R Z1888 u5 5) 37),Z2911⟩,⟨⟨(R Z270 u5 5),(R (R Z4058 u27 27) u51 51),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1182,Z2050,Z3380⟩,⟨⟨Z504,Z4136,Z504,Z504⟩,(R u92 Z1439 92),(R u110 Z2376 110),Z3660⟩,⟨Z765,(R (R Z1628 u28 28) u64 64),Z2679,Z3916⟩⟩,⟨⟨⟨Z88,(R Z4004 u51 51),Z88,Z88⟩,(R Z1011 u28 28),(R u110 (R u101 Z1933 101) 110),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z369,(R Z4076 u60 60),Z369,Z369⟩,Z1206,Z2117,Z3439⟩,⟨⟨Z554,Z4155,Z554,Z554⟩,(R u85 Z1493 85),(R Z2429 u127 127),Z3759⟩,⟨Z788,Z1728,(R u101 (R u85 Z2736 85) 101),(R Z3933 u51 51)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4024 u43 43),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1065 85),(R u101 Z1986 101),Z3304⟩,⟨⟨(R u65 Z446 65),Z4099,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1282,(R Z2222 u123 123),Z3515⟩,⟨Z619,Z1525,Z2541,Z3825⟩,⟨Z812,Z1761,Z2792,(R Z3951 u43 43)⟩⟩,⟨⟨⟨Z173,Z4041,Z173,Z173⟩,Z1128,Z2025,Z3321⟩,⟨⟨Z475,Z4118,Z475,Z475⟩,(R u92 Z1375 92),(R u110 Z2356 110),Z3613⟩,⟨(R Z694 u46 46),Z1551,Z2639,Z3879⟩,⟨(R u85 (R u65 Z875 65) 85),Z1818,(R Z2858 u127 127),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3992,(R u1 Z41 1),(R u1 Z41 1)⟩,Z969,(R u101 Z1892 101),(R u121 Z2943 121)⟩,⟨⟨Z288,(R (R Z4062 u27 27) u60 60),Z288,Z288⟩,Z1190,Z2055,Z3395⟩,⟨⟨Z513,(R Z4141 u51 51),Z513,Z513⟩,(R u92 Z1445 92),Z2386,Z3668⟩,⟨Z775,Z1656,Z2684,Z3921⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4009,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u92 Z1017 92),(R u101 Z1937 101),Z3186⟩,⟨⟨Z396,Z4082,Z396,Z396⟩,Z1222,(R (R (R Z2140 u41 41) u46 46) u58 58),Z3456⟩,⟨⟨Z558,Z4159,Z558,Z558⟩,Z1503,Z2444,Z3763⟩,⟨Z793,Z1737,Z2753,(R Z3937 u60 60)⟩⟩,⟨⟨⟨Z149,Z4028,Z149,Z149⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1997 101),Z3308⟩,⟨⟨Z455,Z4105,Z455,Z455⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2241,Z3522⟩,⟨Z645,Z1533,(R (R Z2563 u49 49) u58 58),Z3830⟩,⟨Z817,Z1796,Z2803,Z3955⟩⟩,⟨⟨⟨Z178,Z4045,Z178,Z178⟩,(R u21 Z1133 21),Z2030,Z3326⟩,⟨⟨Z484,Z4122,Z484,Z484⟩,(R u92 Z1423 92),(R u110 Z2362 110),Z3617⟩,⟨(R u110 Z713 110),Z1561,(R Z2645 u123 123),Z3886⟩,⟨Z898,Z1843,(R Z2881 u64 64),Z3973⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
