import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2691861 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 139101174472877) (lf 139104396091621) (lf 141838207991812)) (node (lf 117108257235091) (lf 119310502109321) (lf 16980599003) (lf 117108257235091)) (node (lf 53328528777241) (lf 122610110881991) (lf 3539297) (lf 53328528777241)) (node (lf 7449468967) (lf 6510338127) (lf 123157382692916) (lf 7449468967))) (node (node (lf 10134610055) (lf 11806208975238779502624) (lf 132507191861423) (lf 10134610055)) (node (lf 47830433718291) (lf 15906480325) (lf 141304224751857) (lf 47830433718291)) (node (lf 123705863938201) (lf 48934106505241) (lf 3539327) (lf 123705863938201)) (node (lf 106114751783057) (lf 141302345490593) (lf 117660629778496) (lf 106114751783057))) (node (node (lf 92919001325701) (lf 125907840344261) (lf 1153054011731607728) (lf 92919001325701)) (node (lf 119307280507017) (lf 62128917192777) (lf 3293443) (lf 119307280507017)) (node (lf 1026915284316102788) (lf 119311307448473) (lf 136349643374616) (lf 1026915284316102788)) (node (lf 103366241173652) (lf 1892455) (lf 126458065109076) (lf 103366241173652))) (node (node (lf 87420906365063) (lf 127007083520135) (lf 991285) (lf 87420906365063)) (node (lf 6936696433977169445004) (lf 1744981) (lf 3424585) (lf 6936696433977169445004)) (node (lf 92919873962120) (lf 123709890978005) (lf 126454441230366) (lf 92919873962120)) (node (lf 16845889723) (lf 62129454243913) (lf 138555109113976) (lf 16845889723)))) (node (node (node (lf 9798992004) (lf 139100905971869) (lf 139104396091565) (lf 9798992004)) (node (lf 99516339658901) (lf 972888033719779464) (lf 139105067180221) (lf 99516339658901)) (node (lf 53330676293657) (lf 9076798002144061571222) (lf 3309933) (lf 53330676293657)) (node (lf 12819226791) (lf 6376054815) (lf 1572928) (lf 12819226791))) (node (node (lf 1122313) (lf 869299194305052832) (lf 62129856946225) (lf 1122313)) (node (lf 118207768879251) (lf 100949364644900102929432590) (lf 141304224686273) (lf 118207768879251)) (node (lf 123708011454617) (lf 53332287234073) (lf 105562780467216) (lf 123708011454617)) (node (lf 132503030833321) (lf 8302034753247350751392) (lf 136352327729216) (lf 132503030833321))) (node (node (lf 110511187435657) (lf 125908377247941) (lf 2023635) (lf 110511187435657)) (node (lf 972861642219094152) (lf 123709085573321) (lf 3383707) (lf 972861642219094152)) (node (lf 96218610196615) (lf 136904298930329) (lf 1277980) (lf 96218610196615)) (node (lf 4362510377) (lf 13208364209916567142438) (lf 126458870415456) (lf 4362510377))) (node (node (lf 6493974569610265067656) (lf 127008023044231) (lf 827477) (lf 6493974569610265067656)) (node (lf 8191075032088930599054) (lf 119311307415701) (lf 3359055) (lf 8191075032088930599054)) (node (lf 1433773) (lf 123709890928845) (lf 105564391079976) (lf 1433773)) (node (lf 68723839311925) (lf 66528037642341) (lf 68723839311925) (lf 68723839311925)))) (node (node (node (lf 11074117765) (lf 4362592315) (lf 1080994217999302828) (lf 11074117765)) (node (lf 117110136316053) (lf 1695949) (lf 1153060609606910140) (lf 117110136316053)) (node (lf 106113677910173) (lf 1777753) (lf 3506545) (lf 106113677910173)) (node (lf 16040452239) (lf 1008928926440472734) (lf 1835104) (lf 16040452239))) (node (node (lf 40134926016521) (lf 1153027620096835744) (lf 141303419363565) (lf 40134926016521)) (node (lf 963857191810515078) (lf 14966972615) (lf 141303956119745) (lf 963857191810515078)) (node (lf 125905692598437) (lf 119311441764505) (lf 85772107743256) (lf 125905692598437)) (node (lf 132504104607913) (lf 15504023779) (lf 123158724870216) (lf 132504104607913))) (node (node (lf 7379382255801213173892) (lf 1026932878649892996) (lf 2056371) (lf 7379382255801213173892)) (node (lf 102815008792731) (lf 123709085556937) (lf 3309863) (lf 102815008792731)) (node (lf 95668787273862) (lf 14967087323) (lf 123155772080156) (lf 95668787273862)) (node (lf 8120606761) (lf 1071983720075411622) (lf 131956697071716) (lf 8120606761))) (node (node (lf 7674638256168252850312) (lf 1035945575865442438) (lf 16577781975) (lf 7674638256168252850312)) (node (lf 18144022470681) (lf 990909030104334484) (lf 3473751) (lf 18144022470681)) (node (lf 7315267629) (lf 139103053717709) (lf 125355600674856) (lf 7315267629)) (node (lf 139101174472891) (lf 66528037642313) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 9597689991) (lf 105565935583406) (lf 7584211047) (lf 9597689991)) (node (lf 117110136283269) (lf 14027432133) (lf 25636487262) (lf 117110136283269)) (node (lf 106113677910161) (lf 53332287348809) (lf 3383707) (lf 106113677910161)) (node (lf 62125695639569) (lf 12986944728738600517664) (lf 2031736) (lf 62125695639569))) (node (node (lf 92919001325703) (lf 55531042054213) (lf 141303419117745) (lf 92919001325703)) (node (lf 2214797321) (lf 8781650092566125265038) (lf 1157561459784024256) (lf 2214797321)) (node (lf 99517413499013) (lf 123709622493385) (lf 116558433779736) (lf 99517413499013)) (node (lf 12550840499) (lf 129757741859012) (lf 136352864600136) (lf 12550840499))) (node (node (lf 86321394720901) (lf 127007486189767) (lf 1126035161941164210) (lf 86321394720901)) (node (lf 981886983818403986) (lf 8855446076609906966672) (lf 3547567) (lf 981886983818403986)) (node (lf 92919941079177) (lf 53332555816989) (lf 1294366) (lf 92919941079177)) (node (lf 8120705049) (lf 62129454243941) (lf 136354877866086) (lf 8120705049))) (node (node (lf 1220629) (lf 99135754527523827993837576) (lf 17181909238) (lf 1220629)) (node (lf 35736342749201) (lf 1540282755513507862) (lf 3440993) (lf 35736342749201)) (node (lf 12684992677) (lf 1826911) (lf 1474612) (lf 12684992677)) (node (lf 106115557138605) (lf 1941613) (lf 106115557138605) (lf 106115557138605))))) (node (node (node (node (lf 1106053) (lf 139101174472861) (lf 132507057823949) (lf 1106053)) (node (lf 99516339626131) (lf 972891882211819716) (lf 16980598971) (lf 99516339626131)) (node (lf 53328528777233) (lf 119311441649815) (lf 3359079) (lf 53328528777233)) (node (lf 11879702695) (lf 6510338079) (lf 125356405981236) (lf 11879702695))) (node (node (lf 11208417415) (lf 106115557105825) (lf 131407143362735) (lf 11208417415)) (node (lf 47830836387863) (lf 15906611405) (lf 141304224751841) (lf 47830836387863)) (node (lf 106113677893777) (lf 66526426882073) (lf 85771570872336) (lf 106113677893777)) (node (lf 132504104607919) (lf 123709890961569) (lf 123158187999296) (lf 132504104607919))) (node (node (lf 110511187370117) (lf 125908377215173) (lf 1153054011597390000) (lf 110511187370117)) (node (lf 119307817394313) (lf 53331750363153) (lf 3326211) (lf 119307817394313)) (node (lf 1026919682631049348) (lf 136903762026649) (lf 138548666662936) (lf 1026919682631049348)) (node (lf 99517749035156) (lf 1612349146718330950) (lf 131955623329876) (lf 99517749035156))) (node (node (lf 113809185431687) (lf 127008023109831) (lf 1024101) (lf 113809185431687)) (node (lf 8117414157133615939732) (lf 12544200349672429617172) (lf 3457353) (lf 8117414157133615939732)) (node (lf 96768366002312) (lf 139103322218715) (lf 131951999451166) (lf 96768366002312)) (node (lf 9224227824150620029082) (lf 62129454243881) (lf 9224227824150620029082) (lf 9224227824150620029082)))) (node (node (node (lf 10000343173) (lf 139100905906333) (lf 139104127590605) (lf 10000343173)) (node (lf 117108525703317) (lf 972891882211819656) (lf 141304224653501) (lf 117108525703317)) (node (lf 53330676293649) (lf 9076770979996205891734) (lf 3375473) (lf 53330676293649)) (node (lf 11745419407) (lf 122609976598687) (lf 1638472) (lf 11745419407))) (node (node (lf 40133852209159) (lf 1153027620231151792) (lf 13577312605488510992464) (lf 40133852209159)) (node (lf 87421443301511) (lf 14027448519) (lf 141304224555201) (lf 87421443301511)) (node (lf 123708011454609) (lf 66526426767385) (lf 109960827043856) (lf 123708011454609)) (node (lf 106114751766673) (lf 9445746397716005191840) (lf 138551351017536) (lf 106114751766673))) (node (node (lf 110512261177481) (lf 117111747289221) (lf 2023603) (lf 110512261177481)) (node (lf 972865490711134344) (lf 132505178595529) (lf 3375385) (lf 972865490711134344)) (node (lf 127005338443943) (lf 136903761928345) (lf 105563585773596) (lf 127005338443943)) (node (lf 4362510361) (lf 127008828350631) (lf 131956428636256) (lf 4362510361))) (node (node (lf 7674566190327676371080) (lf 963883583378350214) (lf 696373) (lf 7674566190327676371080)) (node (lf 8191210140627843104910) (lf 990910679573217476) (lf 3391829) (lf 8191210140627843104910)) (node (lf 1532077) (lf 139103322218709) (lf 109962437656616) (lf 1532077)) (node (lf 68723839311901) (lf 62129454227529) (lf 68723839311901) (lf 68723839311901)))) (node (node (node (lf 11074183301) (lf 4362592287) (lf 1135039063399170220) (lf 11074183301)) (node (lf 99516339626117) (lf 1794253) (lf 1153060609606779068) (lf 99516339626117)) (node (lf 88521357598865) (lf 53332287348821) (lf 3449251) (lf 88521357598865)) (node (lf 1450033) (lf 1004422578034032798) (lf 1867876) (lf 1450033))) (node (node (lf 40134926082057) (lf 1613893) (lf 141303419347153) (lf 40134926082057)) (node (lf 1253401) (lf 16040714439) (lf 141303419248833) (lf 1253401)) (node (lf 99517145063557) (lf 136904298930391) (lf 1245208) (lf 99517145063557)) (node (lf 132503030800529) (lf 15436906723) (lf 125357748158536) (lf 132503030800529))) (node (node (lf 7379454313395251101828) (lf 1630279) (lf 1859795) (lf 7379454313395251101828)) (node (lf 102815008776339) (lf 132505178579145) (lf 3326251) (lf 102815008776339)) (node (lf 126455515504774) (lf 14832853147) (lf 126454307012636) (lf 126455515504774)) (node (lf 8120606745) (lf 1108012517094375590) (lf 136354743648356) (lf 8120606745))) (node (node (lf 1204243) (lf 1646665) (lf 2039929) (lf 1204243)) (node (lf 35736342749213) (lf 990910679573102740) (lf 3318163) (lf 35736342749213)) (node (lf 11879686309) (lf 121510330736797) (lf 126455112319016) (lf 11879686309)) (node (lf 103916399665309) (lf 66528037642281) (lf 103916399665309) (lf 103916399665309)))) (node (node (node (lf 10134560903) (lf 1581121) (lf 7584211023) (lf 10134560903)) (node (lf 6641530511650192507012) (lf 14832771277) (lf 25636487230) (lf 6641530511650192507012)) (node (lf 123708011454623) (lf 66526963769431) (lf 3441023) (lf 123708011454623)) (node (lf 62126769446929) (lf 12986944728738600452128) (lf 2064508) (lf 62126769446929))) (node (node (lf 110511187370119) (lf 55530236715013) (lf 1153054011731837136) (lf 110511187370119)) (node (lf 84628054144109948558278664) (lf 1712209) (lf 9482761497348356702400) (lf 84628054144109948558278664)) (node (lf 125906229502117) (lf 136904298930389) (lf 123155503644696) (lf 125906229502117)) (node (lf 12148170899) (lf 129757741858980) (lf 138551887888456) (lf 12148170899))) (node (node (lf 95118293082253) (lf 113812943986823) (lf 1024121) (lf 95118293082253)) (node (lf 981886983952621714) (lf 14430150867) (lf 3178821) (lf 981886983952621714)) (node (lf 97318121808009) (lf 68725987057749) (lf 105563719991326) (lf 97318121808009)) (node (lf 8120508441) (lf 66527500755045) (lf 138553901154406) (lf 8120508441))) (node (node (lf 46731190542357) (lf 99135754527527676485877768) (lf 140754200477912) (lf 46731190542357)) (node (lf 53328528793617) (lf 1540279456911376406) (lf 3473761) (lf 53328528793617)) (node (lf 11611185293) (lf 6510338139) (lf 105565196386356) (lf 11611185293)) (node (lf 106115557138589) (lf 62129722662989) (lf 106115557138589) (lf 106115557138589))))) (node (node (node (node (lf 1204357) (lf 103915996946589) (lf 132507057823917) (lf 1204357)) (node (lf 117108525670547) (lf 7969930299079227113608) (lf 2072701) (lf 117108525670547)) (node (lf 53330676293661) (lf 9076798002144061571270) (lf 3424615) (lf 53330676293661)) (node (lf 12819243183) (lf 6376087639) (lf 131953475846196) (lf 12819243183))) (node (node (lf 13355901063) (lf 141300197728433) (lf 131957436039342) (lf 13355901063)) (node (lf 47830433718279) (lf 14832738445) (lf 141304224751809) (lf 47830433718279)) (node (lf 106113677861009) (lf 53332287332425) (lf 86871082516496) (lf 106113677861009)) (node (lf 106114751766697) (lf 141302345474209) (lf 126456722931776) (lf 106114751766697))) (node (node (lf 110512261111941) (lf 117111478853765) (lf 2056439) (lf 110512261111941)) (node (lf 720660063086346376) (lf 62127843385361) (lf 3350935) (lf 720660063086346376)) (node (lf 1368103) (lf 136904298930377) (lf 86871887822876) (lf 1368103)) (node (lf 846776247694688404) (lf 1612349146718330918) (lf 136353669906516) (lf 846776247694688404))) (node (node (lf 113811198713999) (lf 118211393151111) (lf 1024085) (lf 113811198713999)) (node (lf 8117414157133615890572) (lf 121510599237829) (lf 3293515) (lf 8117414157133615890572)) (node (lf 96768365985928) (lf 139103053766869) (lf 138549069316126) (lf 96768365985928)) (node (lf 1548349) (lf 66527500755017) (lf 1548349) (lf 1548349)))) (node (node (node (lf 11074084997) (lf 9298023808194401632412) (lf 139104127590573) (lf 11074084997)) (node (lf 99516071190661) (lf 972891882211803272) (lf 141304224522429) (lf 99516071190661)) (node (lf 88521357631641) (lf 9076798002144061472918) (lf 3457393) (lf 88521357631641)) (node (lf 16040452263) (lf 1008928926708973774) (lf 1736788) (lf 16040452263))) (node (node (lf 40133852209157) (lf 1153027620231151776) (lf 13577312605488242360368) (lf 40133852209157)) (node (lf 118207768879239) (lf 14966989007) (lf 141303956250849) (lf 118207768879239)) (node (lf 8264866511433774596240) (lf 119311441764553) (lf 116557896908816) (lf 8264866511433774596240)) (node (lf 132504104607917) (lf 9445746397715736690848) (lf 116561655005256) (lf 132504104607917))) (node (node (lf 110512261243017) (lf 125908377182341) (lf 2056419) (lf 110512261243017)) (node (lf 972865490711117960) (lf 132506252353743) (lf 3473689) (lf 972865490711117960)) (node (lf 127004935774343) (lf 9150593986187843240136) (lf 109961632350236) (lf 127004935774343)) (node (lf 8120705077) (lf 1108016365720846534) (lf 136354475212896) (lf 8120705077))) (node (node (lf 7674638247921714299016) (lf 1035941177416278150) (lf 16712130791) (lf 7674638247921714299016)) (node (lf 8191210140627843072142) (lf 990910679573217428) (lf 3359063) (lf 8191210140627843072142)) (node (lf 1532079) (lf 139103322218701) (lf 117659019165736) (lf 1532079)) (node (lf 106115557187765) (lf 66527500738633) (lf 106115557187765) (lf 106115557187765)))) (node (node (node (lf 13221666949) (lf 106115691405471) (lf 1135037413527748780) (lf 13221666949)) (node (lf 117108525670533) (lf 1794255) (lf 1139548160517701820) (lf 117108525670533)) (node (lf 106113677910169) (lf 48934106603593) (lf 3416479) (lf 106113677910169)) (node (lf 62126769446959) (lf 1843297) (lf 1884262) (lf 62126769446959))) (node (node (lf 84122371432583) (lf 46734412161093) (lf 141303419347121) (lf 84122371432583)) (node (lf 2214797335) (lf 13893165199) (lf 1157563659344281824) (lf 2214797335)) (node (lf 125906229469349) (lf 136903762043081) (lf 105563317338136) (lf 125906229469349)) (node (lf 132504104607889) (lf 1876069) (lf 126457259802696) (lf 132504104607889))) (node (node (lf 15944059559941) (lf 47834058006599) (lf 1859763) (lf 15944059559941)) (node (lf 120407194820755) (lf 132506252353741) (lf 3375425) (lf 120407194820755)) (node (lf 1384489) (lf 14967070875) (lf 136349911810076) (lf 1384489)) (node (lf 4362412057) (lf 1108016365720617126) (lf 138553766936676) (lf 4362412057))) (node (node (lf 12013723795) (lf 99135754527527676485877828) (lf 141303956299993) (lf 12013723795)) (node (lf 53328528793629) (lf 1761367) (lf 3375457) (lf 53328528793629)) (node (lf 12685025453) (lf 139103053717661) (lf 131952670539816) (lf 12685025453)) (node (lf 139100906021045) (lf 62129453998121) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 11208302727) (lf 4362592305) (lf 132507192058063) (lf 11208302727)) (node (lf 7822122132367603810436) (lf 15906513101) (lf 25636356158) (lf 7822122132367603810436)) (node (lf 88521223381137) (lf 53332287348761) (lf 3473791) (lf 88521223381137)) (node (lf 106114751783081) (lf 12986944728738332016672) (lf 109964048269376) (lf 106114751783081))) (node (node (lf 110512261111943) (lf 11953940561512800755716) (lf 1153054011731837104) (lf 110512261111943)) (node (lf 84122774184073) (lf 62127843434569) (lf 3162371) (lf 84122774184073)) (node (lf 125906229436549) (lf 123709622493337) (lf 126454038577176) (lf 125906229436549)) (node (lf 1482805) (lf 125909249589412) (lf 123159530176596) (lf 1482805))) (node (node (lf 918828891648401540) (lf 127008023060679) (lf 991333) (lf 918828891648401540)) (node (lf 1286173) (lf 14698586323) (lf 3375433) (lf 1286173)) (node (lf 792726454291169416) (lf 53332555767837) (lf 109961766567966) (lf 792726454291169416)) (node (lf 16845873339) (lf 57731273498697) (lf 136355548954736) (lf 16845873339))) (node (node (lf 86321931657363) (lf 99135754527527676485861384) (lf 16712122584) (lf 86321931657363)) (node (lf 53330676293663) (lf 12617996333166656798742) (lf 3490145) (lf 53330676293663)) (node (lf 15906218149) (lf 6510338135) (lf 109963242962996) (lf 15906218149)) (node (lf 139101174472885) (lf 62129722662957) (lf 139101174472885) (lf 139101174472885))))) (node (node (node (node (lf 1204359) (lf 139100905971885) (lf 139104396091597) (lf 1204359)) (node (lf 117110136283283) (lf 936859236700815496) (lf 141304224768189) (lf 117110136283283)) (node (lf 53328528744465) (lf 8191327264458147414166) (lf 3457383) (lf 53328528744465)) (node (lf 16040468655) (lf 6376054863) (lf 136351522422836) (lf 16040468655))) (node (node (lf 13356032135) (lf 141300197728417) (lf 1974385) (lf 13356032135)) (node (lf 87421443301523) (lf 5302181903) (lf 141304224686305) (lf 87421443301523)) (node (lf 123705863905425) (lf 53332287332377) (lf 1179664) (lf 123705863905425)) (node (lf 97318390276241) (lf 9445746397716005191888) (lf 131954281152576) (lf 97318390276241))) (node (node (lf 92919001391241) (lf 125907571875973) (lf 2023651) (lf 92919001391241)) (node (lf 972865490711134356) (lf 62128917192721) (lf 3449251) (lf 972865490711134356)) (node (lf 1324083581899038726) (lf 123709622395033) (lf 98966515908636) (lf 1324083581899038726)) (node (lf 103366241058964) (lf 1612345848116068390) (lf 138552693194836) (lf 103366241058964))) (node (node (lf 114910844690577) (lf 127007486173319) (lf 1024053) (lf 114910844690577)) (node (lf 7010483411371519295630) (lf 121510599237781) (lf 3342667) (lf 7010483411371519295630)) (node (lf 163831125229612) (lf 121510733455517) (lf 1376296) (lf 163831125229612)) (node (lf 35738221977629) (lf 57731273269289) (lf 35738221977629) (lf 35738221977629)))) (node (node (node (lf 13221568645) (lf 1564735) (lf 139104127393965) (lf 13221568645)) (node (lf 117108257235077) (lf 181425459019852) (lf 1153060609606910172) (lf 117108257235077)) (node (lf 88521357631633) (lf 9076798001593970114710) (lf 3482023) (lf 88521357631633)) (node (lf 16040583343) (lf 1008928926708973726) (lf 1753174) (lf 16040583343))) (node (node (lf 40133852274697) (lf 1153027620231053472) (lf 13577312604388730732592) (lf 40133852274697)) (node (lf 118208171532423) (lf 16040730831) (lf 141303956250817) (lf 118208171532423)) (node (lf 99517413531813) (lf 136903762043093) (lf 131951059927056) (lf 99517413531813)) (node (lf 106114751733905) (lf 9445746396616225063072) (lf 117661166649416) (lf 106114751733905))) (node (node (lf 6198790635083801870468) (lf 954875284611965060) (lf 2056403) (lf 6198790635083801870468)) (node (lf 87421711769747) (lf 123709085573265) (lf 3522845) (lf 87421711769747)) (node (lf 127005338427527) (lf 8265118743802991411352) (lf 116558702215196) (lf 127005338427527)) (node (lf 3557105689) (lf 1108016365720846502) (lf 126459138850916) (lf 3557105689))) (node (node (lf 7674638256168252850316) (lf 1035945575462789254) (lf 16712130775) (lf 7674638256168252850316)) (node (lf 1318945) (lf 972894631594852500) (lf 3424599) (lf 1318945)) (node (lf 12483674284) (lf 139103322218653) (lf 123156577386536) (lf 12483674284)) (node (lf 106115557187741) (lf 66527500738601) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 13221798021) (lf 106115691307167) (lf 1957999) (lf 13221798021)) (node (lf 117110136348821) (lf 14631420108) (lf 1153060608667254972) (lf 117110136348821)) (node (lf 123705863954585) (lf 48934106603545) (lf 3359103) (lf 123705863954585)) (node (lf 62126769446953) (lf 12986944728738600517712) (lf 1966192) (lf 62126769446953))) (node (node (lf 92918464454791) (lf 55530505183301) (lf 132507057660081) (lf 92918464454791)) (node (lf 1677910025) (lf 16040714383) (lf 1157563658807279808) (lf 1677910025)) (node (lf 125905424130181) (lf 136903762043033) (lf 109961363914776) (lf 125905424130181)) (node (lf 8855234388183685070992) (lf 130307497435301) (lf 131954818023496) (lf 8855234388183685070992))) (node (node (lf 42333143965709) (lf 56630687899719) (lf 1728691) (lf 42333143965709)) (node (lf 981886983952629915) (lf 132506252353737) (lf 3522881) (lf 981886983952629915)) (node (lf 97318121824421) (lf 1810525) (lf 138548935098396) (lf 97318121824421)) (node (lf 8120705065) (lf 9076870067985174806694) (lf 131956831289446) (lf 8120705065))) (node (node (lf 7748434236364146507923) (lf 99135164195684672269221896) (lf 140754200477912) (lf 7748434236364146507923)) (node (lf 53328528793625) (lf 1540282755513507910) (lf 3408225) (lf 53328528793625)) (node (lf 15906250925) (lf 9298167940976811278492) (lf 136350717116456) (lf 15906250925)) (node (lf 139100906021021) (lf 66527500509225) (lf 139100906021021) (lf 139100906021021)))) (node (node (node (lf 13355786375) (lf 4362592289) (lf 132507192058031) (lf 13355786375)) (node (lf 1237015) (lf 14832738501) (lf 210014103650366) (lf 1237015)) (node (lf 106113677893785) (lf 66526426882121) (lf 3506559) (lf 106113677893785)) (node (lf 132503030849705) (lf 12986944727638820388896) (lf 116561118134336) (lf 132503030849705))) (node (node (lf 84122371432581) (lf 117111747322053) (lf 1085498367919390896) (lf 84122371432581)) (node (lf 119307817394327) (lf 62127843418185) (lf 3187075) (lf 119307817394327)) (node (lf 810742502202318980) (lf 136903762026697) (lf 131951596797976) (lf 810742502202318980)) (node (lf 103366241173668) (lf 129757741613220) (lf 125358553464916) (lf 103366241173668))) (node (node (lf 918828892453707908) (lf 118210990497927) (lf 991317) (lf 918828892453707908)) (node (lf 85837127663781805736230924) (lf 14295916691) (lf 3408201) (lf 85837127663781805736230924)) (node (lf 96768366002340) (lf 68725987057693) (lf 117658348077086) (lf 96768366002340)) (node (lf 12819325083) (lf 66528037642343) (lf 138554572243056) (lf 12819325083))) (node (node (lf 99516071190675) (lf 114912455614601) (lf 17181909208) (lf 99516071190675)) (node (lf 35736342732825) (lf 119311441748167) (lf 3514795) (lf 35736342732825)) (node (lf 15906349229) (lf 53332690001951) (lf 116560312827956) (lf 15906349229)) (node (lf 106115557073053) (lf 13429788191944442740780) (lf 106115557073053) (lf 106115557073053))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbda2f1c1d70acd 0x222f2c2570632 0x71a2f3c035007e 0x17a60498139040a) (w 0x24e0498133038d 0x17ae01d80430011 0x17b61bf831d05f9 0x13b22f7c1fb0381)) (q (w 0x106424d45f18a32 0x17c031806c8be7 0x541284063852e 0x123c17582ed0802) (w 0x132a036c2dd0902 0x113c17644cb8be2 0x23400445f5891e 0x146428b45f780fe))) (q (q (w 0x29c05580088bf3 0xc322fec0590bf7 0xbba183c3070892 0x17b2186c099048a) (w 0x128c2d145ed8146 0x111424745ff894a 0x180e08b80ca8c03 0x85610a821702dd)) (q (w 0x18161a1834b0b59 0x18142dc83410b89 0x14dc19f85388c0b 0xbb2303c6050a82) (w 0x146427a46098122 0xe74306c5170c17 0x141c28784f08c1f 0x184e23f85988c23)))) (q (q (q (w 0x13b230ac51509d5 0x185e17b860b8c16 0xbaa27ec4ff09f9 0x4bc0b744ff847e) (w 0x162c1a0858c8c33 0x151c048854e8c37 0x18760d2816e8a8f 0xeba30fc1b10461)) (q (w 0x2442be462185ae 0x146428546238b5a 0x15e4048858c8c4b 0x18a6237847a8c4f) (w 0x21c315c1bb0381 0x18be04380088c5b 0x8aa153c2a705ed 0x7f424946318362))) (q (q (w 0x59c26284d28c67 0x134e16d82ec82cf 0x5ba31ac2090925 0x22c2bf46378906) (w 0xbb22a3c5470112 0xa64145457f86ea 0x5cc0b746398512 0x18f610481c08c77)) (q (w 0x15ee2c081290af5 0x145a281c5190a05 0x5340b146258c4a 0x19061b786348c7f) (w 0x190e0d2812f02c9 0x13d426484ed05f1 0x191618d839d05f3 0x191e05680a90011))))) (q (q (q (q (w 0x5bc011819d02c5 0x190c03a81b90162 0x47c04480cc80eb 0x19161be86448c87) (w 0x18ba324c1b102c5 0x40c1cd464b8132 0x193e02480ca8c9b 0xc962c583250b19)) (q (w 0x19460c481830451 0x194e236831108f9 0x39c15883550719 0x90c1de40e781da) (w 0x19561be82f686ab 0x11b432bc33f08f9 0x13be28984ee8cb3 0x138232dc2f70a36))) (q (q (w 0x197e27c865d8a26 0x198e1ce866184f6 0xee41de817d0825 0x5dc0be81648ccb) (w 0x81c0b746678826 0x13f41ce41f583ea 0x19ae30c81c28cd3 0x19b626484ed0ca9)) (q (w 0x137e275851509bd 0xee2275c1b902dd 0x102c1dd45158816 0x19be24184588817) (w 0x7de0fb820b02dd 0xe0c1ce860d0939 0x77c10c420b8426 0x130a074c0ed01d2)))) (q (q (q (w 0x6ec03b41df898a 0x86611983b880ef 0x24c00480830c55 0x131623684788987) (w 0x14a230bc6170731 0xb041cf452980e2 0x19c630583988c57 0x3bc073c0e70ab1)) (q (w 0x17b417e839d013e 0x132426384ed09f2 0xfd413d84dd09c2 0xe5412982c10066) (w 0x7fc10a44c786fa 0x17b60888231045e 0x8aa339c2c70739 0x105233ac1890306))) (q (q (w 0x19de21e8441053a 0x157e1be83830abd 0x19e62bc81350acd 0x2233dc1cb0af1) (w 0x704049867d8376 0x19fe0a5816e8127 0x1a0616083f504f5 0x5ba341c2a1049d)) (q (w 0x7cc0b7468583da 0x24e0498205840a 0x71c0e081330cf9 0x1a1e102854a8cfb) (w 0x77622881dd0cd5 0x13ec286c50f0a19 0xe7c32f82748cd7 0x8e6160823907d6)))))) (q (q (q (q (q (w 0x702344c017049d 0x7542c4417982f2 0x14cc346c5670d17 0x1a4626284a50d1f) (w 0x4bc0dd866f02dd 0x1a4e33d85888cdf 0x9c23680090cde 0x1a4a337c14b0796)) (q (w 0xbfc348866f0266 0x11b426284a508fa 0x1a4c299466f8a66 0x1a5e25084788d2b) (w 0x165a34cc4a508f1 0x11b423c869b8942 0x6fc24384588d3b 0x164c1ae8238890f))) (q (q (w 0xef211cc58b0a92 0x17a433e8239002a 0x9c129816f040e 0x152c2f4816e8473) (w 0x2411c81090202 0x9c24381bb0372 0x133428784e28473 0xbfc11c8692890f)) (q (w 0x97432983cb08fa 0x8e623686990296 0x97616082c70a55 0x14cc34e866f0471) (w 0x1a64347846d08f2 0x10341dd423988da 0x424080854a85ff 0x12fc25e8000899b)))) (q (q (q (w 0x119411c859a897b 0x12fe08083988473 0x19b427a44e386ba 0x24e04981508a57) (w 0x130a2f4c4650b35 0xe641ae854903ee 0x195427684c909ea 0x94c084858f06fa)) (q (w 0x152c34384c28cdb 0x13b426484f509c6 0x19b42d0837d0caa 0x1294349868d0296) (w 0x9c236825308f2 0xdf430b44c38ca6 0x138e1ae85488993 0x17a22a5c0a30ab1))) (q (q (w 0x8e629982390986 0x129434a44c38b1a 0x7d433e45a1898a 0x1294346466d8296) (w 0x1a1e0aa86908cdf 0x192c343866d0acd 0x1a1e01384c30b42 0xbc4347c00f0011)) (q (w 0x70c0b284570376 0x192c33e812f02ea 0x4cc16f800882eb 0x13ac32581c308b2) (w 0xa54049837702ea 0xcbc19f826b0522 0x52c33e847d03ba 0x9c32583cb08da))))) (q (q (q (q (w 0x1a1c1ca85670127 0x77612683bc82eb 0x1a32263c4c70b1d 0x13142638597095e) (w 0x24c29986530b16 0x62c0ba83950d0e 0x11f20bac6590312 0x11b40ba818b865e)) (q (w 0x131e00b800882eb 0xe54049817502a1 0x8e42c68687004e 0x33e06780e28127) (w 0x159c29381af00e1 0xfd4014802f01de 0xb0413a8277073a 0x964332858b0466))) (q (q (w 0x94c14882b50556 0x5d627a84dd084e 0xe72037c05b00dd 0x13ae17e82398c16) (w 0x15b2305c24d05e5 0x24c2bc456d86fa 0xfac33285928127 0x138413b827b0466)) (q (w 0xb041ce84f90a26 0x94c05b80b50b2e 0x9ea05ac2910796 0x164c1ce83eb0172) (w 0x94c2cb81750582 0x13b428c84f509ba 0x94c25b80b505fa 0x163c1be83950796)))) (q (q (q (w 0x12bc12c858b04c6 0x194c04981cb0b12 0x11b423c86870a66 0x24c0c5826a8127) (w 0x195c23680270986 0x14a2049c46d0986 0xe74014803101de 0x146426e84f50d02)) (q (w 0x19541be82c109da 0x39a05ac59d0b4e 0x2de1ca80ef01fa 0x165c32a82c10471) (w 0x2dc05cc37d0b16 0x42c29340b784a6 0x4407283570732 0x29c06c8209038e))) (q (q (w 0x2e206cc0eb0bf6 0x13d406c855901fa 0xbf403884ed0a32 0x2dc04f80bf0182) (w 0xac414a825306fa 0x60c0b682b50556 0x17dc13581510312 0x2d42b44071804e)) (q (w 0xad4155825300e2 0x5440c184a50942 0x9c1a5833704d6 0x11e4329866d0b1e) (w 0x17dc236847d066e 0x166c04980270af2 0x2d61a1847c80e3 0x11b405bc33708f9))))))) (q (q (q (q (q (q (w 0x17f403540bf8126 0x152429380e9008e 0x3f4082810b0ab2 0x94c2c780b901de) (w 0x9ac15a82ab0562 0x11e4250821b004e 0x24c329846d0296 0x128422040b9817e)) (q (w 0x3660e48566817f 0x1622038c0710172 0x39e23c80b9894a 0x11f2038c46d00e2) (w 0x11b403880e98696 0x11fa038c59b0126 0x2d42c640eb8696 0x134066417588da))) (q (q (w 0xad60fc86848473 0x2d42c6846500e1 0x11da038c09308da 0xb6c17740938686) (w 0xe24109849c8797 0x98c12c834e8987 0x95c1c482fc84b3 0x1ec2a442638642)) (q (w 0x1386199862889bb 0x12442288173037d 0x12c423c44ed82ee 0x98c26580ba8a53) (w 0x8542ac80a301e2 0x152423f83a3045a 0x6fc1b7807902fa 0x7f424884930382)))) (q (q (q (w 0x12c4270858f0642 0xe8e20c849881e3 0x146a265c6250859 0x12b423c44e18a26) (w 0x137c13e45fd88da 0x7bc0ff816e89bf 0x6e40a081be83df 0x121c05d416b82d6)) (q (w 0x14a42cc40bb84f6 0x3c42f441ff83b6 0xd142c6858b0066 0x11b42ca847f0676) (w 0x15e40ff84450896 0x73c0ed85990962 0x7fe159842481e3 0x1a3213dc34508f9))) (q (q (w 0xf0a078c15501e2 0x340e1448784ae 0x45c2fd808d019a 0x11fc1a485328a53) (w 0x10641e146258962 0x189607886248c53 0x1622270c4e10a09 0x6b410a46258c4a)) (q (w 0x141a329c22d0462 0x94c1eb45078a1e 0x2c063450f882e 0x11b423e466d8196) (w 0x31c03f85e68cfb 0x8522f3c1270196 0x1a0611682310356 0x272342c4510381))))) (q (q (q (q (w 0x12ac249836b06de 0x71a1b7c003000e 0x14ca343c00b001a 0x116c2cd40f181e2) (w 0xbba34ac5990d23 0x1a3e22b81bb0d1e 0x170234ec4010921 0x71a34fc5c30832)) (q (w 0x12ac32046a18276 0x18ee0c2863a8c83 0xcf4351c45f0b19 0x71c0dc863a8d4b) (w 0x1662353c2310382 0x24417746a58d4a 0x6dc167806a8d53 0xa5c02f80210802))) (q (q (w 0x5dc05e85f70282 0x6fc1b68363030a 0x1244118822d0d4e 0x12ac0fe86410926) (w 0x179c0db40218252 0x5ac01084910802 0x13b40b781b903c2 0x1a9c118808d030a)) (q (w 0x4a42cd81fd045a 0x86c31286a502aa 0x84255859a8043 0x86c31285988043) (w 0x11540df405f88b6 0x2f622a81c280d7 0x10520dbc2db0d51 0x2f41de41e18546)))) (q (q (q (w 0x105616b8440859f 0x820efc1df0001 0xfbc2e8402180be 0x5b4106405f87e6) (w 0x179e09e81c2841b 0x16220bcc1790385 0x84320c59903ae 0x1400180b08d4b)) (q (w 0x1ab601085888d57 0x162a352c47f0d49 0x10641f18049090e 0x3e42ca80cd0a4e) (w 0x794110867d01de 0x12610981970382 0x124357c4650c4d 0x146428984d50a0a))) (q (q (w 0x156426185170a36 0x12b42cb81bd0a52 0x190435684a30b36 0x11f2024c6a50042) (w 0x12401086410896 0x135623185928093 0xe9406645178bce 0x11942c6868f0c12)) (q (w 0x191c2fb851708ae 0x166c024858f015a 0x1a9401086410946 0xe9626c84d68093) (w 0x7ac26bc5210442 0x15642a482130986 0x48607781170242 0x4840f5c6af018d)))))) (q (q (q (q (q (w 0x11942c64121837a 0xe8418482db0987 0x4842c7846f03d6 0x166c2cb81970092) (w 0x190425184ad0d5a 0x12601081bd0d4a 0x8402483490c81 0x12612181408043)) (q (w 0x14d2090c1c305de 0x85411741eb8d1a 0x8407843a18236 0xf24270849e8043) (w 0x1412078c2570832 0x75429943c98a26 0x144e1b582ec8a0b 0x145e10081f102dd))) (q (q (w 0x334294c00f05dd 0x16622f3c449011e 0x15e2323c57903a2 0x724312468f8042) (w 0x11fa010c0210c8e 0x1a3a312c4b10692 0xd1423f40218042 0x7f4353822c8d1f)) (q (w 0x1a9e0dd80b08d4b 0x46008817b0281 0x6da0bdc46f0315 0x12b4347418b8662) (w 0x17be04485ee836f 0x18fa356c44b0381 0xc4c32a46af807a 0x98e05182628cab)))) (q (q (q (w 0x1a02276c20709d9 0xe1c15346818232 0x3c61f080f0854f 0xa3a000c4c10001) (w 0x139c14744c189ca 0x146427482a8851f 0x133e26c84ce8553 0x1302000c4f30001)) (q (w 0xa4c03644c189e6 0x82e07e820a80db 0x22031c00300c5 0xbb417982df048a) (w 0xfbc2d944d986d6 0x90c14643ef87ee 0x124a272c2d707ef 0x70a273c41102fe))) (q (q (w 0x16fa274c1350376 0x15e2279c45f08ba 0x4cc0e14519839a 0xfa41f885b28d63) (w 0xf6c1f485d68b67 0x139e273848e87b7 0x175622d845d0ba9 0x6fa194c3290c55)) (q (w 0x5ac0dc862b8026 0x71c00880e482d7 0x1ad6160827c8d67 0xa8c35bc17d0821) (w 0x112c2488493037e 0x5dc31b46b9888a 0x11ea0bbc4970926 0x50231bc46f065e))))) (q (q (q (q (w 0x6fc0e0801302fa 0x1aee24b849308a2 0x70235ec21b0971 0x5ba0b5c1b902d6) (w 0x68629381ab0342 0x6ae29381230a91 0xffe260850907fd 0x124a260c60d0731)) (q (w 0x5c12845098906 0xa1612d82848d7f 0x13fa360c09705d9 0x16c03444ff86e2) (w 0x12a42cb405b80c2 0x852030c59b0b12 0x114424940698812 0x502361c1fd038a))) (q (q (w 0xa7c1bb46c58812 0xaec14546c785de 0x9f632f827c8d93 0x6ec04381790241) (w 0x19841cf4121861a 0x8ee11d8278873f 0x9e616582d3052d 0xbb4177829f04a1)) (q (w 0x1600280870cbf 0x1272330c4830921 0x102424844c18982 0x5ba365c16f03ea) (w 0xe5a0d6c1ad0346 0x6d4118427d84fa 0x10bc335839a836b 0x1b3e16d830c8d9b)))) (q (q (q (w 0xf4c1e6818d02a1 0xa2c31c82d882a3 0x1b4604382ee8c73 0x1262315c62b0381) (w 0x702306c3990c1a 0x6fa369c097040a 0x112c248862b0d8a 0xabc212462b888a)) (q (w 0x11bc19b847a855f 0x1b5604881c08d8b 0x11fa36bc4af08fd 0xb0c1ce46d9867e) (w 0x112c044863c8db7 0x1b76251847a8c7b 0x2236fc2b104e1 0x23406646e18076))) (q (q (w 0x12ac35240438086 0x1004253848e8dc7 0x1b9e1b582f28dcb 0xa5a374c401091d) (w 0xbe41cc42d585aa 0x15c41f485748dd7 0xfe01f80cc87d3 0x11ea376c4a508f5)) (q (w 0xb1c21746ef8942 0x1bce05580ca8de3 0x1ae201ac0350226 0x6c066462b8c56) (w 0x91402446f5818e 0x12f426d823c8093 0x12f62068494847b 0x1016202813b0775)))))))) (q (q (q (q (q (q (q (w 0x136e1e68071079d 0xee237bc3b10775 0x1bee1fc86f98762 0xbca37ec2db0615) (w 0x86c34640498092 0x11b41d884da8dff 0x18de25286368e03 0x77e05080a503bd)) (q (w 0x106c12a82a70551 0x180434b42558be2 0xcd423e42a78802 0xce412182ea8553) (w 0x70c19c80488837 0xea415d842c8093 0x18061b584968753 0xbb222cc3b108b1))) (q (q (w 0x131a381c2eb002a 0x131e0e381c10376 0xd74171470585e2 0x4141cc407b80f6) (w 0x1c1e189837d06ba 0x3b2384c4a50c65 0xcf4304470b8322 0x1c3e0be813e8e1b)) (q (w 0x124a388c115018d 0x90c17747138406 0xc24158830a8e2b 0xc261a186ec8563) (w 0x1ee30a832700f5 0x1c5e176829f05dd 0xc1a363c6c705d9 0x58a057c0af04ca)))) (q (q (q (w 0x41c33942658072 0x1c6e045857e8e33 0xa3238ec2150451 0x4a41d5471f8596) (w 0xb7c17647218956 0x57c0c4822e8e47 0x198620086608313 0xef2392c2df0e29)) (q (w 0x12ac31947278762 0x1cae08b83928e53 0x10b2314c3d90c51 0x104a396c19b058a) (w 0x12b423f417f82fe 0x11bc19a847a8827 0xaa623782a88e5f 0x93c2458015038d))) (q (q (w 0x5ec1de83bb0816 0x108421e440b826a 0xd4413683048e63 0x9b638b8377052a) (w 0xc1608f808901c5 0x134e048833109a5 0x13a238bc4530771 0x1c3c1dc473380fe)) (q (w 0x1c92387c453077a 0x13414647258102 0x1cde1b582ea8e6b 0x78a39cc0910385) (w 0xba41de40d381a6 0x61e0c3842483c7 0x1cee09a81b9037d 0x58a30ec19d0c39))))) (q (q (q (q (w 0x3a239ec14b033e 0x7c138473f88da 0x1d06141828d0566 0xf0c1e38181028d) (w 0x6060e58532828f 0x1de16f808700ed 0xb4616482d1052d 0xf0e1f283f10bad)) (q (w 0x3ee16180fb0739 0x1aa21e3c2c1073d 0x26435843f18686 0x1b3e19686ce8d63) (w 0x70a3a1c3410619 0x1044248474588ae 0x454116436d86da 0xb6c19687148e8f))) (q (q (w 0x1d2e04681c68e93 0x1ce605a844b0e71 0x4823a6c37d0931 0x45438e412185be) (w 0x1d460f6873a8e9f 0x1d4e1e782b304d5 0x1d560a6826107a5 0x2d23abc29d0771)) (q (w 0xd1c310475988da 0x8e61a382388c43 0x31c062804d0699 0xe5e1be8396868f) (w 0xeba3adc33b08fd 0x49411842ad855a 0x1d7e02080cc8ebb 0x1c923b0c4e10745)))) (q (q (q (w 0xce427247258682 0x136e23684da89cb 0xc12153c4a1054d 0xd94036430583f6) (w 0x136619c84d880db 0x9520c4c19d0311 0x5e40244255870e 0xe3c14a83908093)) (q (w 0xf4422383d4870f 0x1616f8004871f 0x18d212ac2bd04a9 0xdd404b82090d0a) (w 0xe462228478857b 0x1a221e8c2a1092d 0x1ba41dc83bb053e 0x10042508445088e))) (q (q (w 0xc8405082fa87ab 0xe400440a184ae 0x18d62f882f685f7 0x81e2048207092d) (w 0x33201fc08d007d 0x9b2344c33d0252 0x1aac0ae82b50296 0x1c0c06481150446)) (q (w 0x112c0208003019a 0x4cc0e381fb03fa 0x1ac422b87430122 0x104111816484db) (w 0x1c0e0488133038e 0x5923a1c61d045d 0x6e40998743044a 0x7e435886ab042a)))))) (q (q (q (q (q (w 0x1c0c0628133038e 0x244020826d0662 0x1c0e1bb82f084db 0x174a3a1c25105e1) (w 0x16da2e9c5e108c6 0x16ce2d985d107da 0xd0c0fe85d50ba5 0x8c30e815c8ba7)) (q (w 0x174c39981350012 0x174e0f6826d0182 0x88c0ae81490569 0x4d40048039018a) (w 0x174c13680910e66 0x240a482648bab 0x7b4136861d056a 0xa4c1a987428ec7))) (q (q (w 0x35e16f807701ae 0x24406281150ec6 0x7ec0f6834104da 0x1c0a3a1c5d50ba6) (w 0x7f425a470384a2 0x10fc1c6870a8ec7 0xa8c14d87630e17 0x12d2151c291045e)) (q (w 0xbc415082990e16 0x8bc38182910546 0x1dc06b80d5042a 0x30c01c800905be) (w 0x175415a861d0e86 0x7f40f681fb0ba6 0xd04136809103f2 0x2203bc3430662)))) (q (q (q (w 0x7040dd80c384ca 0x2206ac19d0122 0x7040dd80d78292 0x11742c942658122) (w 0x9b413280d48547 0x7040dc816f00ee 0x24403b81c7025e 0x35632880c280ef)) (q (w 0x22132c14902b9 0x9b4061445d814e 0x88c0ad80cc8187 0x30c02680048447) (w 0x1dc111813502c6 0x9c431c40c38122 0x52c3638677052a 0xb7c00280a9031a))) (q (q (w 0x5ba054c00902de 0x2401c861d04ca 0x70c0fc81ed0376 0x88e1368091038e) (w 0x7f40f682270151 0x55c097813504da 0x8c06681250c86 0x24411181590192)) (q (w 0x62c35340a980ee 0x8c05481c1098e 0x56406680c9022a 0x8e11180770122) (w 0x2b437a811500e9 0x1dc00480390192 0x24413681c10376 0x8e11180230186))))) (q (q (q (q (w 0x1d616382c30b6d 0xffa03bc2ad0755 0x2a6215842d02e2 0x12061c60f0745) (w 0xc1a0abc08709d2 0x127a0acc01b003e 0xe1424c41718996 0x99623786ee8447)) (q (w 0x11f4136c46d0b29 0x11fc34d859a855b 0x14fc1a185c2860f 0x16341a18532870b) (w 0xe0c24e43ab860e 0x11bc23e43ff8426 0x132e250847e893f 0x163a2e9c04d02c9))) (q (q (w 0xc9418c85d582f6 0x64c2e983258b16 0x149c02381648c1f 0x174c2c5860f01f6) (w 0xc1a2e9c1930706 0x124a183c34308ce 0x12840c6844503ee 0x166c2a480bf0d2e)) (q (w 0xc1c2c6835b06ba 0x149c2cb804702c6 0xd5c1c180fb0582 0x19542c740fb8576) (w 0x90c074858d08de 0x9c0a981690286 0x58c00b825300e2 0xd2c026828d0516)))) (q (q (q (w 0xe7415d80fb0b16 0x3ee1c181bd0732 0x163423783130b1d 0x5a40a1824301d2) (w 0x5c038802702a6 0x134188828d0516 0x163c23780e880e3 0xf641e241438626)) (q (w 0x106417582430b26 0x195c18382ad0892 0xe6c1ab81430b1a 0x58c0a280710576) (w 0xc9418881bd009a 0xe0c0c085d301f6 0x13f428d83c909de 0x36411081930a3e))) (q (q (w 0x84c1ff8521074a 0x1c60e6859901fa 0x3ee0be8173087d 0x5c20a1c3330db9) (w 0xb0421641738582 0x7de14f83d08303 0x8860b1800d02bd 0xf4a156c67f071d)) (q (w 0x7c135426984d2 0xc1e22b86a884d7 0xc961e780270799 0x6fa1ccc0210acd) (w 0x112c0df439b8376 0x2de23780b6874b 0xf161be82c10185 0x60a3800109a1))))))) (q (q (q (q (q (q (w 0x1d3428d84ef0bc9 0x3dc061414786fa 0xc641cb43c98706 0xc641e243978582) (w 0xf3e04580c6878b 0xf4612b865b0745 0x12fa108c2110935 0x25430543ff86be)) (q (w 0xf3e08f83ce8937 0x159a187c01f061d 0x7ec35944bf83b6 0x12ac11844d18112) (w 0x47c26844ef83fa 0x45c093852489a3 0x174e01085908a43 0x14cc2c881290dc5))) (q (q (w 0x183e20f83d68c17 0x18e62a482030b11 0xee2321c401077d 0x4d41674651889a) (w 0x85430e8228859f 0x1d44241836c8cab 0x674276861d02ee 0xdb60fe84ef0c3e)) (q (w 0x13be08681130a45 0x13bc2a2811d0a49 0x148e0ec853289df 0x1c9a292c1b302c5) (w 0x6a40b74545826a 0x46c2ac41a9833e 0x137626e85328237 0x38c068c0d10ca9)))) (q (q (q (w 0xa940d7805c81c7 0x85407180e10452 0x46c2c8405d81a2 0x38e255836c81a3) (w 0x46e0d887410829 0x8a60fe86850c65 0x4d43a8861d02c9 0xe405580c486db)) (q (w 0x6960d28214882b 0xe8232ac7470462 0x195410081f10c3a 0x14ca0f8c5890956) (w 0x45c0f8465583a6 0x1ba4200865083e3 0x196e0ce81ee8ca3 0x10b2342c75307a5))) (q (q (w 0x4c417f469b8cd6 0x149602585248263 0x1ace0cf814902c5 0x5ba02dc03700b5) (w 0x117c2cc42ff85fe 0x1b7609480e28d8f 0x7d439d806b05fd 0x5860b081650306)) (q (w 0xeea17fc04105f5 0x4141e246e38d06 0xebc39583a68ddf 0x123c1488293053a) (w 0x11a42c943a789ce 0x14ae29583968e07 0xbfc0b0c13502c1 0x17a438182ff8e66))))) (q (q (q (q (w 0x1cae231859a8e17 0x10640a3473b8b26 0x165c3a1c5950e83 0x184630884868e8f) (w 0xef41dd80150d05 0x111c22581c3002b 0xd3c25185e88d07 0x4d4341847d08f2)) (q (w 0x1b1c17a82e10e06 0x6e430c47538e16 0x16a30cc1c1038e 0x3dc375405b834e) (w 0x12941c88708834f 0xeec120817e8723 0x6dc22383a5077a 0x1a3a0dbc13504f6))) (q (q (w 0x13a4004427b8946 0x24041854889d3 0x15c02a823c8107 0x133c30a80df05c6) (w 0x1bac28084f7014a 0x424293837d0e0e 0x6ec0df81e506ba 0x20c06e809d00e6)) (q (w 0xe6a02ac07905c2 0x1542c4800903fa 0x9ec299859109d2 0x58401e80450096) (w 0x1c0c1da81350bd2 0x1c2c363875304e6 0x15418b853280ab 0xdfc0d340558e16)))) (q (q (q (w 0x15602a857880af 0x104a039c24f0cc9 0x103410a40838692 0x9c204ec491045a) (w 0x296144828d0556 0xef202ac46b00a9 0x18442f240df888e 0x69e189859082c3)) (q (w 0x1bea0f2c1bd0d25 0xf4211ec42b0466 0x3ac299424f86fa 0x1036075858a8737) (w 0x162a267c46d0d09 0xb1c216439b8736 0x12ac1be85cc885b 0x72c2d444e98b52))) (q (q (w 0x17960cd86f08a03 0x66c34d810b0ce5 0x19ac1ce4611858e 0x69411646158856) (w 0x5da0d2c1110bda 0x6843ae4177830a 0x174c2b341858a4e 0x1a160fe85788cd7)) (q (w 0x160a375c6ad0af1 0x16422c1c62b08d2 0xd242ca8597049e 0x11142c1869d08fe) (w 0x14cc342847908da 0x162423580550736 0x73c2b345838172 0x1bee2c180550de3)))))) (q (q (q (q (q (w 0x156404e80ef0c19 0x1a742cb841906fa 0x2740518056813b 0x7f4319862b06ae) (w 0x160c02a85790b2a 0x1a642368445094a 0x7f431540578df6 0x154335409d894a)) (q (w 0x1a342c1405780ae 0x8aa02bc05700aa 0x1b1a034c49100d2 0xec062405780ae) (w 0x18ae09e80088b07 0x91e123813d0779 0xfa20e8c1d10acd 0x18740b1405f80be))) (q (q (w 0x1fe03f81c087d3 0x4c430e867f02bd 0x1bee1d88751026a 0x15e2383c5f90745) (w 0x28c068470983a6 0x17441ef85ce81a3 0x198633081ac8b9f 0x15a28ac2410a29)) (q (w 0x10240b7470b83aa 0x1d4e0e480568813 0x15e207fc0ff0aa1 0x16522a8c5670ea6) (w 0x1d4e20b84190e02 0x5cc288821f0cd1 0xf4a0b9c2c10302 0x11bc0a1418184ce)))) (q (q (q (w 0x6de13d81b68287 0x14aa0f8c1f10acd 0x44402e421f8632 0xa04359841080bb) (w 0x5bc17682a104a2 0xc0be81410372 0x115c17883b70e0a 0xdd40e08451092a)) (q (w 0x5061048097038e 0x121a13dc4a30eb5 0x43c02d451187ba 0x43e1ea869680b7) (w 0x162c02b873f0a09 0x4141ae860c87ab 0x18f42cb85490832 0xd2c206847d0942))) (q (q (w 0x15c1be870b0a66 0x174c1ea85950b16 0x1c0a1eac5670aa2 0x103613982e1021e) (w 0x5ca295c37d0b21 0xfd40cb85910ea6 0xe64206852b0b2e 0x175a02bc70300ae)) (q (w 0x159a0b9c3f507ce 0x102202bc3d500ae 0x65e24984970906 0xe9a02bc05500ad) (w 0x15a1b1c48106c6 0x128c1cd41a7834e 0x15c18b8315034e 0x19042bb40578b32))))) (q (q (q (q (w 0x42429841a78436 0x17ec0634315820a 0xe6e0fa8618862f 0x15c21d3c3ef0ad5) (w 0xe9e1f783a707da 0x5ba02bc45f00ad 0xab21eac1f50a12 0x5b420f873d04d6)) (q (w 0xab61ed85ce84d7 0x16d21edc44d0925 0x11da1f6c5b707be 0x1a6c1ce43ef867e) (w 0x21416f857e8813 0x142620f8440881b 0x9340ee801305e5 0x16404a80e48a57))) (q (q (w 0x2561d8835480b3 0x39611681770461 0x5de1b28371052d 0x131215fc2bf0855) (w 0x1a4c2cc8531894a 0xec409b81dc8aa3 0xa3c1fd82be8ae3 0x1c242a842238446)) (q (w 0x21406742bf8a66 0xfee1248296819f 0xbda280c1d30a01 0x156a17bc4990a1e) (w 0x12661bc87210712 0x1622287c4ab01c9 0xedc0c445518252 0xb741b1848f0e6e)))) (q (q (q (w 0x1dc28b83930902 0x4a425587210a1e 0x159c28c858903e2 0x191c2cc833d06d6) (w 0xd8e15f82f50b22 0xebc03b806d05a9 0x129c19e836b0c42 0x1de0e6858880db)) (q (w 0xafc2cc806d0252 0x15ea0e6c59106c6 0x16042c3806d0a32 0x1d6415f8363039a) (w 0x1c5c38a406d857e 0xbaa0e6c4010486 0x192216ac36505ba 0x11143074363809a))) (q (q (w 0x18cc10383db07aa 0xb941dc439383fa 0xede09781be875f 0x18c4034821508a2) (w 0x18a034c1fd0362 0x1bc42994063803e 0x143e1ba8712891f 0xa9e20083af054d)) (q (w 0x1ba4328848107f5 0xfec24086e8875f 0x1c0437c841d05ca 0x11fa172c4cb0802) (w 0x1adc248441d8686 0x27604e84788ab7 0x27434b8447054d 0x156a04ec58908fe))))))))) (q (q (q (q (q (q (q (q (w 0x7042adc1c708a2 0x7f435d837105ce 0x244305457b88fe 0x1afc0e1457f8a76) (w 0x1b9c22b84070092 0x1261b585130bea 0x5ba0cbc517032d 0x120c09881a90e62)) (q (w 0x942098c401089a 0x24437384570d62 0x6a61b5833d0e1a 0x19415c806304dd) (w 0xeba031c2950522 0xd0427f40658262 0x53c13383d684a3 0xf0c1f642678846))) (q (q (w 0x4d422881be84df 0x180215cc1fd0c66 0x11440fe83b70822 0x16d21d7c36b09ce) (w 0x5ce0b985b707c6 0x15d42b583e10ae5 0x81c1ea43b782e6 0x11cc0fe864687c3)) (q (w 0x191c2b343ed8ace 0x108c36a85328847 0x76c1f6869d08a2 0x159c32084730ace) (w 0x191a1f6c2a308e6 0x139e2b3842388e6 0x159c27381fd0c81 0xd0418344ff88e6)))) (q (q (q (w 0xd0417543078daa 0x66436645878486 0x12440c283f9058e 0x8a422881b906ae) (w 0xdf421180910daa 0x76c299859707e6 0x61627f83ed0ace 0x1a920ccc267052d)) (q (w 0x14cc07786470c4e 0x6140e8856703b6 0x15a20c2c47300ae 0x61623981850c82) (w 0x612114c3410e29 0x156c36a41858bc6 0x15fc2d142678122 0x7440eb81db0b02))) (q (q (w 0x15e20c2c1850ade 0x109c03041d78122 0x178c1ca8185090a 0x17c42fc82f687db) (w 0xb0418d839d09ea 0x6843a7855885ef 0x53c17b810301ea 0x4f40b785950012)) (q (w 0x6e40dd83d10276 0x15240e386ad08aa 0xc6c2cb81fd0daa 0x504048837d07da) (w 0x162c30d87148277 0x7f436a813b08ae 0x15c27380910972 0x61415183ed08e6))))) (q (q (q (q (w 0x159c0ed8533072a 0x90c1a087348277 0x8c2308578829f 0x6162c4813b072a) (w 0x4ec0c282ff0a31 0x114c28a41858546 0x1a625480688343 0xa1a17bc1850a65)) (q (w 0x74c17b42878486 0x149403142ff8af2 0x19d40c78407052e 0x65c10384970902) (w 0x7f431881b10c66 0xa5c098869c80c7 0x18c1b283710546 0x152c09686450576))) (q (q (w 0x1a430f82bd070e 0x16242cb806103fa 0x4ec1ca82f5090a 0xf0417f82f7030a) (w 0x12c1b682a280c3 0x162418d86730a4e 0x13d2031c3c50b16 0xbfc09d80630e0e)) (q (w 0xdf417b81d900c2 0x4ec37d82a280c3 0x186030859505fe 0x184031c1d90b11) (w 0x16c38e406185ee 0x16406781af0012 0x18e42ac852706ea 0x3bc09d85890a92)))) (q (q (q (w 0x41c07b81010212 0xee202cc2f700c2 0x14fa02dc29d0532 0x942030c53d07be) (w 0xa2415582970342 0xd04026814f05aa 0x9bc03080698486 0x67c2844061855a)) (q (w 0x1642c840cf87c2 0xa0a096c399020f 0x8ea098c28d003e 0x284000413b805a) (w 0x194372400184ae 0x14ea032c4a706d6 0xf9403285b100d2 0x1b742d3406180c2))) (q (q (w 0x138424340a18b0a 0x15f436e859c830b 0xf440f884988343 0x55405081a1063e) (w 0xcf4032836b08c2 0x4b41518069020e 0x4d43a2870c8143 0x121a0aac57d0c46)) (q (w 0xea20d0c4190a06 0x142c3968521043a 0xe241bc84190342 0x17ca0d0c31f07a2) (w 0x165c20c81a1030a 0xcf403480a102aa 0x164030846100ae 0xa8c083806506d6)))))) (q (q (q (q (q (w 0x12ac15c4061825a 0x186030853280cb 0xdac2c480650af1 0xa8c03081d3020e) (w 0x165403081d9025a 0x18402c806c80c3 0x114c224875480db 0x125435b81c48143)) (q (w 0x13640cc81f482ab 0x10440fb82f0830b 0x1ca424b817d089e 0xdac25581fd0d86) (w 0x8fc0c281548333 0x113c22b845305ba 0xdac28986e70892 0xce402441558672))) (q (q (w 0x154437a4049894e 0x14373824b0012 0x41c19e80910352 0x616299812d00da) (w 0x1420b6c16d07c1 0xe4c0958221003e 0x162407181b107d2 0x129c103816d0cfe)) (q (w 0x1b4083836b00c2 0x1460c280b3025a 0x1b408381990b11 0xb1405d416d80a2) (w 0x162c2cb8527005e 0x8ac0c783d704a6 0x103c33f861d07aa 0x3bc09580d10906)))) (q (q (q (w 0xebc24b83db0d72 0x12ac0fe80e30e52 0x41c1b5806100b2 0x1624191812d00da) (w 0x614028816d00f2 0x129c16b80ce80a3 0xb240c386ae80b3 0x53401e838f0516)) (q (w 0x264004807984c2 0xce402c8155010e 0x41c1b5806100a2 0x9aa028c12d00da) (w 0x81c1f080cf059a 0x18417a84a706d6 0x4b405dc06d020e 0xb1420b8170819f))) (q (q (w 0xf5c10983890336 0x165c01285590a4e 0x32408b81270b16 0x240a580390dea) (w 0xe6c22484530496 0x1c340d480050dce 0x184299836b067a 0x144096806d020e)) (q (w 0x24429940cf819e 0x1440ec806d019e 0x144c05084d880a3 0x16403c40a18672) (w 0x28404380990012 0x14402cc33906d6 0x41c030806d025a 0xe9c05d85b280a3))))) (q (q (q (q (w 0x984325407980a2 0x1242208183071e 0x129c16b83e1083e 0x1b402c836b00be) (w 0x184083807900a2 0xfec0a681808093 0x112416f82dd0012 0x15c41d885130dce)) (q (w 0x1622028c33d0122 0x4b4036836b00ca 0x148a02cc049020e 0x1b4083805900a2) (w 0x1260308049025a 0x14625084a90b51 0xf4202cc3d10b4d 0x16e42ec85dd09d2))) (q (q (w 0x1642ce405f80a2 0x17fc252837d0b4a 0x16e202cc05100be 0x167202fc5cd0632) (w 0x17c2ff84a50632 0x1074323405980b2 0x18602480590ace 0x15cc2b683d10ae9)) (q (w 0x15e2032c2f50ade 0x198a030c06101b2 0x184247406d86fa 0x140c00040618af2) (w 0xac01684f50be2 0x95c18c8663073a 0xc64127853e8003 0x182015c5410942)))) (q (q (q (w 0x1242cc402d8732 0x1e620e853280c3 0x1bfc04e40a180c2 0x28601680a100c2) (w 0x7f413383710d75 0x2ec37785a88177 0xaf402485550bba 0xcc080806c8177)) (q (w 0x155416080bb0a82 0x17342bb805f0bba 0x17e15e82570092 0x17c2bd868d00f1) (w 0x17e01680a1076e 0x17c02c84a1034d 0x1af402c406d8092 0x286036804900be))) (q (q (w 0x1962b7831900c9 0x1124356848d05d9 0x2ee048834308fa 0x2ec0ea802b0a75) (w 0x16403680a100ca 0xae016804900be 0x14f402fc1d50139 0x15cc02485d9083a)) (q (w 0x1b62bd868c80cb 0xb420e853d00ca 0x19601580490bb2 0x16405d81d50a79) (w 0xac2ec857300ca 0x15aa015c02d0092 0x16e420e853700be 0x107429b806d0092))))))) (q (q (q (q (q (q (w 0xac02485b9005a 0x2ec0ea853680bf 0x16e42b5805f00b2 0xe6401680490056) (w 0xb604982be8057 0x14da02cc5050acd 0xaa02fc319063a 0x19603080590eb2)) (q (w 0x1b603280b900c1 0x19415f857b03d5 0x24c015806100da 0xac030846d00da) (w 0x128404e802c80db 0x184032806d08da 0x1284172402b8056 0x1862238664805b))) (q (q (w 0x772032c2010429 0x1632036c13d017a 0x2762c7809380ae 0x1c2050c1e700e1) (w 0x3c333407183d2 0xb0418c84ea801f 0x40c36d40b984ae 0xf340c684248177)) (q (w 0x18ec11840bd87a6 0x1d5c33240cf845a 0x36604782ee81a3 0x1c3a01bc0370c7d) (w 0x12bc23c40e38486 0x38e07187148207 0x69205cc37f0171 0xa5a083c5ed0cb6)))) (q (q (q (w 0x36a093c37306ce 0xb7c368412d86a6 0x5b60d684b482ab 0x99206cc24501b1) (w 0x9ec2cd4171866a 0xa4414a83768303 0xd7c2a382ec8307 0x26a0c2c2e106ae)) (q (w 0x48c0da41878006 0xef4150800e8333 0x7ba007c1370776 0x198209bc6530346) (w 0x12720d0c1a30a2e 0xb1c32641a389ae 0x68625481a0834b 0x69e1c180f50c19))) (q (q (w 0x6a61c180f70739 0x6d601e825b050d 0x61a047c08f0a51 0x63c2124007800e) (w 0x63e08a8346830f 0x74e31581dd0011 0xbbc1758367000d 0xa4c1c641d985ba)) (q (w 0x45420a41dd8522 0x1b604c806c83d3 0x88a0cbc4a9032d 0x15c2f441eb87d6) (w 0x151409a86e283e3 0x5a410641f58762 0x236046875e83ef 0x106a100c0850e45))))) (q (q (q (q (w 0x57a103c2dd06c2 0x83609a87510c3a 0x544148800300e5 0x3b205ec3b1017a) (w 0x343a2415183ba 0x193a047c091011e 0xe0c2604091824a 0x382092c21301fa)) (q (w 0x341aa41dd854a 0x54a006c4530e1e 0x6ec03f4153803a 0x8760dc81c080ff) (w 0x8860fe84a50459 0x7f40d0816b0359 0xad42bc41a18362 0x46e16b811a8447))) (q (q (w 0x85c10a82b50d41 0x1ac0f181c6842f 0x8ee1ae85c683c7 0x1bca09bc1370bd9) (w 0x92e22e823f8076 0x8c2127c4a508fd 0x220d0c1fd0342 0x1b642614085810a)) (q (w 0x1cbc04e41fd895e 0x7f42cd84af0db2 0x105c33b41fd8b16 0x9862f4858c84a3) (w 0xa0a0fec1fd0b2d 0x7a422e425b84b6 0x63e0e38133031e 0x15e2132c4c70795)))) (q (q (q (w 0x4e43a542678d96 0xd6c1af854e8273 0x9be233857884d7 0x130a143c59b026a) (w 0xa1c393828b85d2 0x19f426284a50b36 0x59421a8666850f 0xa8400a809d0502)) (q (w 0xec439383bb05d2 0xee2140c4c50cfa 0x164426d84310516 0x131433e83b1095a) (w 0x130c19d84b68517 0x131433e859b0516 0xd0c15f4287850e 0xa0409a8287013a))) (q (q (w 0xadc03742818cfa 0x1be0b482af084a 0x1d320b4c37f0ab1 0xdf41ce84f50bf2) (w 0x136c20b83110212 0xb42cb82c10a66 0x19f41a1832f0b1e 0xb623680e70762)) (q (w 0xb404e83370b41 0x162073c67d0b16 0x27419b83b10816 0x162433e858b005a) (w 0xb626280e70a62 0x16619f83350139 0x164419d83330139 0xb633e8059005a)))))) (q (q (q (q (q (w 0x3c2c481f50cf5 0xd1401683b10962 0x16441a485330676 0x17f4262866b0cfa) (w 0xb4130400f8b22 0x133c0c681ee81cf 0x6bc01b806f00ba 0x149c0d585590a92)) (q (w 0x13f438c81a907fe 0x1d341be82c10a3e 0x11e425782810b2e 0xb42cd831108da) (w 0xec400784db082e 0x162c1a185330ae2 0x39c197858f067e 0x4d4349405d8cfa))) (q (q (w 0xb425b84310776 0xec400784db072a 0x19f407383430a66 0x130a02ec4c500ba) (w 0x1be1cb858b067e 0x636016826f0b35 0x3bc07b80ed0ab1 0x7fc1cf81870322)) (q (w 0x94c12c83010606 0x165c05e82c107ea 0xc442368479095e 0x3c26d8395005a) (w 0x162c019832f0762 0x19f419b8533066a 0x14cc346805d0ace 0x2f602e867d066e)))) (q (q (q (w 0x14cc084837d0c19 0xc442c480e70686 0x3c26d84170cfa 0x39e05e858f0762) (w 0x1d3428f84fd00dd 0x39c23c84af0b2e 0x19f423680bd0b1e 0x136c20b802d0b36)) (q (w 0x1ad2037c3b1001e 0x105c16083f5047a 0x5ba05ec3b109b6 0x107c2028205043a) (w 0x197428680bd0b2e 0xcc3a6851b0a3a 0x25c299858b0b1e 0x15241a1833f065e))) (q (q (w 0x1bc1ad835f0b1a 0xb42cd867d0622 0xec400784db082e 0x3e0c6805d0ace) (w 0x1352016c67105f9 0x1be2cd805d801e 0xcdc2c680550b1d 0x11a42c64055816a)) (q (w 0x39e2c7832f017b 0x52c358862f0735 0xf341c7845501db 0x149c20b8193006e) (w 0xde2f2842b085e 0x10a40f5821102cd 0x3b20a5c3fd032a 0xf341c78455029a))))) (q (q (q (q (w 0xdc0a58409082e 0x17e417a809d07d6 0x13ec28684f504aa 0xde160837d073a) (w 0xd6414781df05f9 0x4ec13a821f046e 0x95432e803704a6 0xe7427a84f90be2)) (q (w 0x2740a0854906fa 0xfac23682f5057e 0x165c160800f0b26 0x14c42c485330212) (w 0x1642c5805501ce 0x164c236859100de 0x2f201bc311001e 0x3c2c980370676))) (q (q (w 0x3c38140378cfa 0x1caa037c17500ab 0x166a015c5930056 0x11b423d805d0cde) (w 0x1be0378533006e 0x1bc197802b0b1d 0x163432c800f006e 0x118c2df400f80aa)) (q (w 0x1a5c2cd402b88ca 0x3e007846d00ba 0xde0dd80870389 0x78a02ac45d018d) (w 0x9942bc405d826a 0x39e0e0857880df 0x44c01a803f00a9 0xfe03a852e806b)))) (q (q (q (w 0x4da02ac1fd0b39 0x9ba03ac111095e 0x166c2c584d5036e 0x16b402b85ae81db) (w 0x1a3c076827b0286 0x1652076c0ed0946 0x112423e4137801e 0x50e12280a48277)) (q (w 0x15e20a5c1fb0af1 0x2242bc4097812e 0x59e0dd85788113 0x15e209dc13b05d9) (w 0x17bc2bc412f825e 0x61e0df857882eb 0x15e20c6c1c30af1 0x7e42bc419183da))) (q (q (w 0x6ae0e38578832b 0x15e204dc1bd0135 0x2642bc4087810e 0x4ce09985788133) (w 0x15e20d7c1b90af1 0x4d42bc41b783e6 0x4f609e8578826b 0x15e209fc1bd027d)) (q (w 0x18242bc41b98412 0x6fe10285788377 0x15e20e0c6870af1 0x62c2bc41c38d52) (w 0x71627685788317 0x15e20bcc1790af1 0x5ac2bc406b80d6 0x71e35c857882d7)))))))) (q (q (q (q (q (q (q (w 0x15e20efc6a70af1 0x4842bc4005800a 0x7ae18685788243 0x15e20f6c6d30af1) (w 0x17dc2bc40438086 0x7ce182857883df 0x15e20fac1bd0e1d 0x134c2bc41f98d9e)) (q (w 0x7fe399857883f7 0x15e2102c7390af1 0x55c2bc40238046 0x826325857882af) (w 0x15e2108c3a50af1 0xb3c2bc421d89a2 0x8de1c88578843f 0x15e211ec6830af1))) (q (q (w 0x18642bc41418282 0x91e1238578848b 0x15e212ac1bd057d 0x1b42bc4259860e) (w 0x9961f8857880db 0x15e20aac1550af1 0x74c2bc426f8c5a 0x7660de81d883a7)) (q (w 0x15e2003c1bd000d 0x8342bc408d811a 0x360de800c841b 0x15e213ac7450af1) (w 0x23c2bc42818e96 0x63e0c78578811f 0x15e20d0c1a10af1 0x8842bc4217842e)))) (q (q (q (w 0x78e0f185788443 0x15e201bc0370af1 0x1fc2bc41398272 0x17602e857880ff) (w 0x15e2071c1bd01c5 0x1b042bc4035806a 0x171400785c0837b 0x8e611c8398850f)) (q (w 0xa2e109819b0345 0x8240e984530e29 0x554141828d003e 0xa3e1be87068413) (w 0x8fc12581ef018d 0x181412741ef8086 0x4540f7423f8b8a 0x92e024809c83df))) (q (q (w 0x166a127c59b05ea 0x112c0c6429180ae 0x90420183b8852b 0x4c0be813e8483) (w 0x112406f83b905de 0x4d41df417d888e 0xa8613c828c8533 0x8a2152c6ab0cd9)) (q (w 0xd041fb42298116 0xa5a156c7250bd6 0xee4144829d0556 0xb7422983410486) (w 0xa7615687250bd6 0xda41688285052d 0xec2c38243040e 0xa7406c87250012))))) (q (q (q (q (w 0x19c0b142078682 0x9401382d90196 0x53c14481830536 0xec0e181d100d2) (w 0x3643928009040e 0xa7411485870682 0x119c2f040678486 0x24425d847700d3)) (q (w 0x5dc16c806108fa 0x81c0e182ab004a 0xd0406c87250012 0x161c14d80670486) (w 0x2401d8289053a 0xa741a080d90e4a 0x2401d828d0486 0xd0406c82430e4a))) (q (q (w 0x1b841464025853a 0x364392800880c3 0x58a033c341053a 0x11f2048c0eb0872) (w 0x1840e1809102fa 0x9c14e872501b2 0x941a0803b0512 0x18603385990486)) (q (w 0xa740e1836300ed 0xec0128289004e 0x74403082430682 0xd0414e81c300c2) (w 0xa7406c80090486 0x1a2012c7250682 0xee421986d908c2 0x11f42cc403b8486)))) (q (q (q (w 0x19e012865480c3 0xd9401d844700c2 0xa0c14d82cb052e 0x12cc08d403b8486) (w 0x1c54005804e80c3 0x1841d6800d0256 0xb5c01282430dbe 0x1c52027c4b309ca)) (q (w 0x90c022800b001a 0x360ad813e8017 0x11603382a90b31 0x9c40c1804f0a01) (w 0x1860338068809f 0x29407d800d087d 0x95413c80130566 0xb540e6840102ee))) (q (q (w 0x9401d824300c2 0x190c027400d808a 0x90c2a0800d012a 0x114033803b004a) (w 0x12b40be83ee801b 0x4e121827301da 0x60c20084a10875 0x9c413f82b30026)) (q (w 0x114006800f014a 0xdda006c2430076 0x114c01e824109ca 0x76438a81cd01c6) (w 0x90c0068003000e 0x14ac04d4007804a 0xbac179845305be 0x1e0128243000e)))))) (q (q (q (q (q (w 0x90401e871f052d 0x114c16e81f50012 0x90c175849b0402 0xb2c0da400d800e) (w 0xb7c14b81f50012 0xb2c12d40138486 0x21438a403b852e 0xdcc1b3803b0026)) (q (w 0x4e1218007001a 0xd9c009800b0541 0x1e1218007001a 0x90c00381550011) (w 0xec16981308017 0x91c22981ea801b 0x90c006800a8027 0x150a005c0070026))) (q (q (w 0x362cc84bf08b6 0x2c12182d5004a 0xa6421b81628077 0x11f400f80270076) (w 0x4c0048131088e 0x9e121800702aa 0x9c144803d0019 0xb54012844708fa)) (q (w 0x554009800b0012 0x32013c243000e 0xee409a84330db2 0x24098802706aa) (w 0x554009800b05aa 0x1e0128243000e 0x83404380d70445 0x18c036821f00ba)))) (q (q (q (w 0x14cc0038243097e 0x16640128655004a 0x632003c007067e 0x108421f400b810e) (w 0x7e40438008801b 0x106430640138e92 0xc841e8402786fa 0x11634280e68077)) (q (w 0x18a2027c1330355 0x8ec2ab405d8ec2 0x138c2c6406184d6 0x1bac342837680cf) (w 0x7c0ac86fd06a2 0x1bd406483cf0252 0xa7c19881d7015a 0x159a034c1fb0316))) (q (q (w 0x52c0d5407782ca 0x24622a80e6810b 0x21204ac45701cd 0x65409c40858112) (w 0xfe12e803e8113 0xa0204dc4a90341 0x1a403740a5827a 0x1a142c681d70662)) (q (w 0x117c2c7845b0b36 0x1a405b859880d3 0x6bc31d40698b1e 0x5d406bc231045a) (w 0xc2a042c11f010a 0x2b4064801f012a 0x10e0218008812b 0xd3406cc0ab0b05))))) (q (q (q (q (w 0x38e17a80090dea 0x1a5207dc45b0b31 0x1a408a80e30092 0xbd4011818e81c7) (w 0x1fc071411b80d2 0x6b404e84b481c7 0x1a417a825902d6 0x5b2095c115045a)) (q (w 0x4ac1a6804902d6 0x8543a780cd045a 0x22405281c1002e 0x1a417a811501c6) (w 0x5e2cc81ab0236 0x872044c45101cd 0x1632070c0e1025a 0x8fa071c0690092))) (q (q (w 0x1a414385bd0e82 0x46c18485988237 0x1a414880e30dd6 0xc242e1411b8b36) (w 0xa44071811b0bba 0x38e37580690b36 0x166208dc6eb0169 0x1a43a0812b826e)) (q (w 0x16b41898026825b 0x153408d80f506be 0x1bac09b80e90aba 0x1644096859900d2) (w 0x38c22d80e30b2e 0x91430e80d4804f 0x6bc03f811f009e 0x4407040d581ce)))) (q (q (q (w 0x7ca008c11f0356 0x1cc14980db03ba 0x2437a834b0686 0x6bc06a8011014a) (w 0x24425a80e700fe 0x460138085023e 0x4402b81410b19 0x1662008c069004e)) (q (w 0x77c07340278d46 0x1a417a86f5018e 0x9a02bc0110252 0x4402b833d0692) (w 0x18740b380d28023 0x7a410a874f0012 0x6ac044812f009e 0x10a027c3990022))) (q (q (w 0xaa021c0d90696 0x33c252859b014a 0x454073811b035e 0x6ac0278011002e) (w 0x85c0a8807280af 0x2ac062801909aa 0x10c08d80570012 0x13c00b84a50b36)) (q (w 0x39c0d78167019e 0x1a417a8011022a 0x35a008c1ab0122 0x166c07d80e7095e) (w 0x5e00881ab0136 0x1a742cc804909e5 0x22407d859b0952 0x130200cc0690022))))))) (q (q (q (q (q (q (w 0x24c2c8855f00c2 0x6b4188822b041e 0x12bc08d81af08f6 0x47c08a801901ce) (w 0x1a417a801701de 0x39a00bc0110dd6 0x4a425980cf035e 0x460d58011002e)) (q (w 0xbea00bc1290471 0x1a2419e8157011e 0xe6400b84b1004e 0x2c40ab858c8033) (w 0x65417a815b0742 0x9c0c48222804f 0x1a437a80cd018e 0x6431286c70252))) (q (q (w 0x5e00880170732 0x1b1c00b833d0b19 0x116c14340178c4a 0x69427a85f90746) (w 0x153c296826b06fa 0x9e00b85908033 0x166c07d841d0b19 0x1a142cd84650d0a)) (q (w 0x1a1434840438022 0xc6413e404f8022 0x5cc119858b0582 0xa41ab812102aa) (w 0x334152813b0012 0x8c1a185670dea 0xbd4013855f044e 0x109c25a800f00d2)))) (q (q (q (w 0x443428043002e 0x44342859b0986 0x165c2578598804f 0x166c22d8043004e) (w 0x14a013c0110d0a 0xd437a80cd011e 0x44113834303de 0x170a029c043004e)) (q (w 0x6601a84650032 0x1a7c14381470b59 0x1a400c834b08ca 0x166c02184af001e) (w 0x1664029814b0d0a 0x660088027009e 0x89c388808d08b9 0x9c0f480110086))) (q (q (w 0x240998164806b 0xaa027c0a70182 0x314020800903fe 0x8c0f48035009e) (w 0x5c342859b0032 0x440218227044a 0x189c00b8591004e 0x159a008c06903e2)) (q (w 0x11ac00840178072 0x166c252841c8033 0x4200cc0190b1a 0x162a00cc01908ce) (w 0xe62011c593004a 0x1184008402781da 0x14ea015c0190b32 0x163a01ac31501fe))))) (q (q (q (q (w 0x41c2b340398496 0x13e04e82608087 0xa42029c38b015d 0xf740b0405788ce) (w 0x1a607c828a80c3 0x159a039c12f0acd 0x6c42b3407f833a 0x2260d98566810b)) (q (w 0x159a046c19f0acd 0x12c2b34047808e 0x13602685668097 0x159a020c0410acd) (w 0x4cc2b3403d807a 0x2460a48566811f 0x159a049c14d0acd 0x5742b3409b82be))) (q (q (w 0x2ae0b18566814b 0x1692057c2570c69 0x2c6007853d0032 0xe00183410285) (w 0x11f4104844701a1 0x9340c540c18486 0x5140c980aa818b 0x33e33c82048157)) (q (w 0x7e00d801f0df9 0x140b386790319 0x5bc0398076800b 0x29200ec091003a) (w 0x99c04882e7003e 0x11440d780090926 0x8440d581870132 0x7e0428685006e)))) (q (q (q (w 0x2200ec01d0135 0x10b200bc0170082 0x29c00b40418336 0x1ac00a4073819a) (w 0x16240088532802b 0x123404a806e814f 0x1be19881fb03ae 0x11f2049c09304d1)) (q (w 0x125204ac58b00b2 0x16c14b40d188a2 0x110c21e844d0842 0x154c045853c80b7) (w 0x1ba4200805a81a7 0x3561e4855880b7 0x214374848100b5 0x127a028c051032e))) (q (q (w 0x642c4405b8666 0x206040801681af 0x32c063807d002d 0x1664197858c80fb) (w 0x137c17140d988d6 0x166406c849e81b7 0x724376853481b3 0x2405682b081c3)) (q (w 0x38e0e780b0815b 0x1de04d815300ed 0x1c62ac80710b35 0x8b4117807f0a2d) (w 0x95c1f386628137 0xc601882c301cf 0xd7c30b40e98216 0xd7c1e340ed820a)))))) (q (q (q (q (q (w 0x3e63a0858a81eb 0x169c2d287410b39 0x163c007874281f7 0x162c2cb859901b2) (w 0x26c032868081ff 0x26e07f859080cb 0x184a07fc0d90b1d 0x72c2cc8589094a)) (q (w 0x1662cc859b00b2 0x149c020828f0a15 0xc2fd80cb0226 0x2840e48559009a) (w 0x64011858907b2 0x16542c685330832 0x3c06c80590c0e 0x26c07f829104e6))) (q (q (w 0x16aa001c5970b32 0x167a020c5430032 0xa026c5390032 0x12dc075400388ce) (w 0x1644001854880b3 0x26e258875a8007 0x26c050c1f10b19 0xc07f85990b12)) (q (w 0x31a065c1cb0137 0x179c2fd86030102 0x11c0554081822e 0x3cc29380f10346) (w 0x15641c480690426 0x79c29980b50102 0x1632023c33b026e 0x1664010804700ae)))) (q (q (q (w 0x32c2c7809b0006 0x862cb858b01b2 0x8413980270b31 0x6a2001c5490006) (w 0xdf42b080a305f2 0xb0418e84a50086 0x16d42ed80b10b4a 0x862c7800f0b92)) (q (w 0x163c013c7410b21 0x48c01f80c28087 0xdd425280e501de 0x14dc18e837d0406) (w 0x163c02185b10b76 0x168a010c0210032 0x3c010804381f6 0x3642cc80030b1e))) (q (q (w 0x11fc252859a8043 0x112438d4047867e 0x84023858880af 0x163c148858d0b32) (w 0x1664071802181b2 0x163c013858a808f 0x82013c04701b2 0x11140704047839e)) (q (w 0x11c02084a50a1e 0xcfc01080030032 0x662c48599004e 0xa4400c809d0b8d) (w 0x662cb80d90b1e 0xb0418c820b0ac1 0x195c06685b5021a 0x1c6c2068449002e))))) (q (q (q (q (w 0x72c29e80d30686 0x37400785c90bb6 0x9e0e580188043 0xb041ce80af09e9) (w 0x15c04a40418632 0xa443a086070a66 0x1664001858f0042 0x6406c80270b22)) (q (w 0x434039807c808f 0x1a602c854280af 0xdfc03480410b75 0xd0c02b856501fa) (w 0x164402385430116 0x163c0018021004e 0x6410d80d90b32 0x1632010c0190392))) (q (q (w 0x3642c780418522 0xfc10540218042 0x158c2db811d0632 0x15c00b8657019a) (w 0x1c6c22481c90116 0x9c29f8385081a 0x842e585df0b86 0x163c14880030032)) (q (w 0x1632001c0d90b32 0xa4400180178302 0x119c2cc80d90b1e 0x6601185328007) (w 0x16aa010c11900c9 0x1b5a013c4a1095e 0x86201fc59f069e 0x19742c982770802)))) (q (q (w 0x2ec33184f907ba 0xbe080802f0586 0x14420b85110b25 0xaec1ab8507017e) (w 0x98c275802d09e2 0x149c01085590a96 0x143c2a48101005e 0x1114223837d04ae)) (q (w 0x2142cd85910b2a 0xc8400781e508f2 0x1664001802701fe 0x2cc06c8273007e) (w 0x10c5990006 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17282053273581863058021672397073285145),(1,16107110453),(2,65289853472966674903105576),(3,132506520821961),(5,959364588171845684),(6,8892393607403165581487),(7,2040039),(8,12953264180),(9,8449577176790337634356),(10,69218825493248063675998260),(11,136904298168404),(12,117104699834392),(14,6862981519123384008744),(15,5192923329040419722055532677595176),(16,4543566796618590919513578443964441),(17,117108256833608),(18,125908377215129),(19,1157562009606127680),(21,1581209),(23,2821372337368615821384877211278273321432719377),(24,2089328377956747197193958306611217),(26,1008892088639037473),(27,959370085729984564),(28,16980295801),(29,4169428083102863400985),(30,110510113611816),(32,14228095063),(33,72544035688067937455497280),(34,1139516820543406132),(36,139102516093015),(37,110510650499112),(38,1121512861085466648),(39,1753300),(41,972895730904850567),(42,1121506265894813760),(43,7969709598505209856040),(44,76171514195257414724878489),(45,16711950551),(46,508963389520461894),(47,900803494868099159),(48,33249260523598381459365961),(49,12885893145),(51,116558702321757),(53,124807187562548),(54,125908376657972),(55,77682819070744941636558900),(56,1134993974026051637),(58,1121528811319713949),(59,1035924682996744232),(60,140754200207384),(61,15385021453371428806681),(63,106114751782952),(65,136905372737689),(67,117107988783156),(68,132503030603816),(70,132503030849576),(71,90718635196456),(72,96218475716648),(73,9076838540038265430056),(75,117108525670452),(76,117107988668468),(78,16980295892),(80,1736791),(82,792724804889280552),(83,4295393304),(84,61147003104704681136616215439278194764),(86,609131789255712106652380577924),(91,16711868569),(92,279805582297411222430007156758),(94,1736805),(95,9335174030111373131952),(96,623997044287571267672088322100),(97,34155954870293305160761376),(98,8449577176787116400692),(103,9187509990130280988712),(104,1139540462862303411),(106,47756739302862604598902809),(107,16711360576),(108,14429388853),(109,2109598406346506572403574967533576),(111,135805055565988),(115,17115778072221673039444449237940830216),(116,2089328377956747197193959917297681),(117,140754200109209),(118,309514329740854973940325949469),(122,20771479603945371022320401523513991176),(124,900782054794076247),(129,136905708413121),(135,9335174030110769184968),(146,436899747295928351),(147,121510330744989),(149,983142),(155,2039910),(158,125905155432500),(160,139102516387892),(163,495452590369857609),(165,106115556941876),(179,12013690932),(180,86867928932439),(184,1139547611097391305),(187,139103053717710),(188,97868145918004),(189,16711868629),(191,1135039063399170237),(194,534854480019500388186961190964),(195,103366039732276),(198,97867541938228),(200,106115557187636),(204,9445818439364976550033),(211,4058720595963397005341),(213,103365100077108),(215,12550823988),(219,103916399468596),(220,139100905775156),(221,8117540287063797211188),(222,8117540287063797243956),(223,103915527053364),(226,1153060604707446836),(227,77380587620358628872519732),(233,8449626716382547722292),(235,117108257234996),(240,1135037413527888044),(241,8449586183988720205876),(246,959364588843016244),(251,1135012671898640540),(253,990910129816936500),(254,136902150586440),(264,135802303840308),(266,106115691282591),(272,9335174003719872446516),(283,1139547609687924788),(286,9113723013288842002484),(295,8322490455),(296,77380550699842283129634927),(306,9187437930889862127668),(310,16712130662),(311,117110606028852),(314,116009483796532),(317,139104932864213),(328,8322211925),(330,135800693096500),(337,1867897),(339,76473745654667422102921429),(340,16711868617),(391,74357129229057799958372487),(395,7969714103204348854404),(402,1108016365720846471),(404,106389641527147772021833753),(439,626473226044032464684051505287),(469,1121464484453056536),(481,1080990362527146057),(482,4169428084752130842656),(521,136905372737752),(526,140754200207513),(556,9224480049372071608498),(606,9335178527112722612397),(609,1736829),(612,3579082729849721765920),(613,139104932995288),(614,864776896871931929),(618,1867901),(622,85772108210197),(631,725163654659670032),(646,3481969),(745,786473),(746,16711852118),(756,2064469),(758,1153027619291390109),(765,87421443301508),(771,977347095474798616),(774,4058720597063177535520),(776,279807698175895012607900786705),(778,2292184664666116030829683314130976),(795,1139547609352544449),(800,16644571177),(811,136905708183753),(815,68916741670855888258367620),(828,125905154768936),(834,139101174472756),(837,12885237785),(843,139104933036273),(844,139104933036225),(849,1736825),(866,140754200223897),(867,2031701),(868,972888033719287889),(875,136905372664001),(876,140754200207561),(885,135802303709236),(891,129757876101284),(925,2064612),(928,508963389251969097),(929,1035890043212456009),(931,1080990360916385865),(937,1121522208880844897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2691861,get4 s2691861 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2691861 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x7f42ce86d90b3d 0xc01384270042 0x119c2cc80170b32 0xc742c8401788d6) (w 0x73c0e580168043 0x111c153847e802f 0x22c02b402788f2 0x1664250859a805b)) (q (w 0x12bc03c403f8006 0x5c2cc80030a6a 0x166400b804d01ae 0x13600b8532808f) (w 0x1341a1802d0a91 0xfc12b837d01da 0x166400b80790b1e 0x11c2c6812b01b2))) (q (q (w 0x163403c84a100e2 0x5c0018599008e 0x166406b804c805b 0xfc0e4802c807f) (w 0xc265859a805b 0x181c01fc4670b32 0xa016c017005a 0x16642c8833b0826)) (q (w 0x20c29c4047805a 0x11c0018599002e 0xe235802d0b22 0xe0018311007d) (w 0xa00bc0390b35 0xa54056400388c2 0x940eb8679000a 0xc06282db0662)))) (q (q (q (w 0x140088640800b 0x1ba002c1fb02ee 0x1400186c508de 0x163a002c59b0006) (w 0x46002859b0092 0x1664012c003019d 0x1664250841c805b 0x3c3a380228073)) (q (w 0x163c1da80390b32 0x14008802d0ba6 0xf414440058b36 0x90c009832d04be) (w 0x12a400f40118006 0xdc24484588027 0x74a00fc00302ce 0xec437b801f0126))) (q (q (w 0xb6c33c83c308e2 0xb9c029401f8006 0x21c04c800902ee 0xc00940238006) (w 0xb600285328027 0x2941bc801b061d 0xfe403f80910c2a 0x84425e80d102de)) (q (w 0x1a140c381af08a2 0x156200dc0030cf2 0x6c1ab8023034e 0x7c0a0854905b6) (w 0x9bc0d580990012 0x442c582c10d0a 0xc33c80130b2e 0x106419285948037))))) (q (q (q (q (w 0x1644080801b082e 0x264228800906de 0x1ac10881870b2e 0x1a14009826f0356) (w 0x162c03185490656 0xb40ed86790022 0xc2cd8141000a 0x12840134011802e)) (q (w 0x90c06f86568027 0x166200bc0030cf2 0x84434c40118022 0x165a00dc0030d0a) (w 0x164401a8595078a 0x6c007858b0086 0x5ec00980170b1e 0x9ec0a080050cf2))) (q (q (w 0x1600180110b36 0xb2009c6370b11 0x165a00fc0050d16 0x16542c5803b004e) (w 0x754009858f001e 0x11fc19f8005005a 0x442cd801f094a 0x163c13d859106fa)) (q (w 0x1401681d50026 0x2e2002c0110b36 0x59c005401181fa 0x116c002400b8006) (w 0x40412b84c88027 0x4c2cc401f86be 0x5fc21a80768027 0xeec04b824903ee)))) (q (q (q (w 0x11fc223829501be 0x121433c847d0422 0xc009800f000a 0x8940c8801c8047) (w 0xc23e847f0422 0x6dc046801c804f 0x3b42a48003037e 0x95c3a0837d0b2e)) (q (w 0x13bc18b8558803b 0x61407480ed024a 0x1644224837d0632 0x14209847d00da) (w 0xed400c825703ae 0x14cc1a1800f0b2a 0x39a016c0030026 0xa4077810d02d2))) (q (q (w 0xd618c80c9018e 0x2c00480270045 0xc009806d0cf2 0x121419f80c08047) (w 0x3e40018013000a 0x175400940278b2e 0x165400e858a806f 0x78c036805f0012)) (q (w 0x9400b80230016 0x3c01b80050cf2 0x1562004c0030026 0x2e04f85fb0022) (w 0xa407780f50a91 0xc6406480c7006a 0x46160825707ce 0x4f4126827504c9)))))) (q (q (q (q (q (w 0x75c1a180110016 0x165401685330b2e 0xdc00481d50032 0x4c0078005076a) (w 0xc05380098006 0x25c0a586ea8017 0x40c02a801f0a92 0xc740028427000e)) (q (w 0x4c0078595006e 0xc004800b0b12 0x3c01b8595004e 0xcec2c840058026) (w 0x174c00280130046 0x16643518005800a 0x1194002858c800f 0x166c0b8809c8013))) (q (q (w 0x6aa005c007000a 0x43c2cd4011802a 0x2400380050016 0x1400840098b2e) (w 0x2e00186790006 0x1405b809d00b1 0x1c0048427072a 0xc053821b0a66)) (q (w 0x14cc05b80068023 0x4c3a0858e8027 0x3c2ca80110b16 0x163a008c009000e) (w 0x5623280138522 0x1c002858d0552 0x8cc03d84f6802f 0x152403383bf0652)))) (q (q (q (w 0x42400481b90916 0x2c2c5858d0022 0x5c33c823d08f2 0x17a40018007000a) (w 0x440ea80050b1a 0x17b40e282148017 0xc08884a50442 0x19e400d85e8802f)) (q (w 0x2c2c480050b1a 0x35200cc003000e 0x3c2ca859b002e 0x162c23282c1064e) (w 0x142c680150552 0x1c00585890012 0x1194054400b8022 0xe041bd84fb0a1a))) (q (q (w 0x36c3068329046a 0x152403384dd0202 0x162c16080330016 0xed43a980150552) (w 0x142c683270166 0x2400c83e30022 0x1e003800f0b2a 0x25a004c0030319)) (q (w 0xc04c400b8006 0x5600186848023 0x5e200bc0030375 0xc0e340198006) (w 0x7600181ec8037 0x8da011c0030dd5 0xc0a040258006 0xa600181bc804f))))) (q (q (q (q (w 0x52a016c00303ad 0xc02240338006 0xde001808e806b 0x1b1a001c003014d) (w 0x1644002858d00b6 0x16002804f000e 0x1e00880370011 0x1664004c0050545)) (q (w 0xe10d80028023 0x2f401bc0050b25 0xe62c7801102f6 0x162a01dc0050e75) (w 0x93c2cc403d8cae 0x123400b403f8072 0x195c07584490046 0x166c2508078802f))) (q (q (w 0x105c03040238b2e 0xaec2938089017e 0xf7412b8001005e 0x1b642c985490b16) (w 0x1a5c25084cd04da 0xecc1be859b004e 0x1401c8021001e 0xbd400983ab0b2e)) (q (w 0x4c2c680390022 0x32000c03905ea 0x23409381e10596 0x7401480190cbe) (w 0x1e00280070016 0x51a006c00509a9 0x162c23a808d04a2 0x9b4003801d0032)))) (q (q (q (w 0x2c24284490896 0x340004007800a 0x75401186410003 0x28400685890002) (w 0x10401c40018072 0x9417380348017 0x40c36b844b0b36 0xbd4009858d0b2e)) (q (w 0x4e01c80010022 0x9b4003801f0a91 0x165c18c82730206 0xc2003c00303fa) (w 0x6642ac852701ee 0x7c2a4803300ea 0xc64007837d0b2a 0x7f40018007095e))) (q (q (w 0x11a42e840038b2e 0xac1a7858d0dae 0x1417a81fd04e6 0x400880130006) (w 0xb400b40018072 0x1e02586c88007 0x14cc30380030b15 0x3c3a182e108e6)) (q (w 0x1c06140038b36 0x1d04308858b0a4e 0x174129841907b2 0x162a003c37d006e) (w 0x4dc3a08007067e 0x9c26680210b12 0x400880030b36 0x1a2c00140078072))))))) (q (q (w 0x440008039000e 0x1e0058003801a 0xe00380030985 0x54252801b0079) (w 0x3c3a180050b36 0x42138039007e 0x34005800d0006 0x9ec2cc40018b22)) (w 0x601d80010012 0x1400080bd0b25 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h58 h63 h64 h91 h116 h122
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have good : Claims4 f s2691861 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1541,Z2790,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z489,Z1859,(R u121 Z3137 121),Z489⟩,⟨Z790,Z2201,Z3764,Z790⟩,⟨(R u21 Z1142 21),(R u63 Z2390 63),Z4041,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z125 65),(R Z1630 u64 64),Z2842,(R u65 Z125 65)⟩,⟨Z516,(R u101 Z1937 101),Z3301,Z516⟩,⟨Z816,Z2232,Z3886,Z816⟩,⟨Z1216,Z2471,Z4069,Z1216⟩⟩,⟨⟨Z181,Z1750,(R Z2910 u116 116),Z181⟩,⟨Z600,Z2028,Z3325,Z600⟩,⟨(R Z932 u81 81),Z2264,Z3937,(R Z932 u81 81)⟩,⟨(R (R Z1337 u92 92) u122 122),Z2594,Z4117,(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨Z331,Z1801,(R u58 (R u57 Z2950 57) 58),Z331⟩,⟨Z718,Z2117,Z3654,Z718⟩,⟨(R (R Z1039 u92 92) u116 116),Z2356,Z3974,(R (R Z1039 u92 92) u116 116)⟩,⟨(R u85 Z1488 85),Z2653,Z4165,(R u85 Z1488 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1545,Z2794,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z497,(R Z1868 u116 116),Z3193,Z497⟩,⟨Z796,Z2219,Z3816,Z796⟩,⟨(R u85 Z1166 85),(R u63 Z2401 63),(R (R Z4050 u27 27) u91 91),(R u85 Z1166 85)⟩⟩,⟨⟨Z141,(R Z1653 u92 92),Z2863,Z141⟩,⟨Z542,Z1983,Z3305,Z542⟩,⟨Z822,Z2241,Z3903,Z822⟩,⟨Z1221,Z2483,Z4076,Z1221⟩⟩,⟨⟨Z185,Z1755,(R u121 Z2937 121),Z185⟩,⟨(R Z615 u92 92),Z2042,Z3341,(R Z615 u92 92)⟩,⟨Z968,Z2268,(R (R Z3945 u27 27) u91 91),Z968⟩,⟨(R u28 Z1405 28),(R Z2619 u59 59),Z4134,(R u28 Z1405 28)⟩⟩,⟨⟨Z400,Z1811,(R u58 (R u57 Z2954 57) 58),Z400⟩,⟨Z772,Z2158,Z3680,Z772⟩,⟨(R u85 Z1060 85),Z2366,Z4019,(R u85 Z1060 85)⟩,⟨Z1513,Z2658,Z1513,Z1513⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u63 Z1557 63),(R Z2802 u117 117),(R u65 Z67 65)⟩,⟨Z501,(R u101 Z1889 101),(R Z3206 u122 122),Z501⟩,⟨Z806,Z2223,Z3831,Z806⟩,⟨(R u85 Z1171 85),(R Z2433 u127 127),(R (R Z4056 u27 27) u91 91),(R u85 Z1171 85)⟩⟩,⟨⟨Z160,(R Z1658 u92 92),Z2887,Z160⟩,⟨(R Z564 u91 91),(R u101 Z1995 101),Z3309,(R Z564 u91 91)⟩,⟨Z922,Z2253,Z3918,Z922⟩,⟨Z1226,(R u121 Z2516 121),Z4105,Z1226⟩⟩,⟨⟨Z189,(R Z1761 u97 97),(R u121 Z2941 121),Z189⟩,⟨Z647,Z2048,Z3505,Z647⟩,⟨(R (R Z983 u81 81) u91 91),(R u101 Z2304 101),Z3952,(R (R Z983 u81 81) u91 91)⟩,⟨(R u28 Z1409 28),(R Z2643 u116 116),Z4144,(R u28 Z1409 28)⟩⟩,⟨⟨Z404,(R Z1817 u97 97),(R u121 Z3039 121),Z404⟩,⟨Z778,(R Z2168 u122 122),Z3721,Z778⟩,⟨(R u21 Z1080 21),Z2372,Z4026,(R u21 Z1080 21)⟩,⟨Z1530,Z2664,Z1530,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1601 u91 91) u127 127),(R u63 Z2811 63),(R u65 Z115 65)⟩,⟨Z505,(R u101 Z1932 101),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z505⟩,⟨Z811,Z2228,Z3881,Z811⟩,⟨Z1201,(R Z2458 u64 64),(R (R Z4062 u27 27) u91 91),Z1201⟩⟩,⟨⟨Z175,Z1726,Z2905,Z175⟩,⟨(R u28 Z582 28),Z2009,(R Z3315 u127 127),(R u28 Z582 28)⟩,⟨Z926,Z2260,Z3929,Z926⟩,⟨(R u121 Z1268 121),(R (R Z2588 u116 116) u122 122),Z4111,(R u121 Z1268 121)⟩⟩,⟨⟨Z284,Z1797,(R (R u121 Z2945 121) u122 122),Z284⟩,⟨(R Z669 u69 69),Z2061,Z3620,(R Z669 u69 69)⟩,⟨Z1018,Z2333,(R (R Z3965 u27 27) u91 91),Z1018⟩,⟨(R u28 Z1413 28),Z2648,Z4151,(R u28 Z1413 28)⟩⟩,⟨⟨Z459,Z1842,(R (R (R Z3100 u92 92) u116 116) u122 122),Z459⟩,⟨Z785,(R (R Z2193 u41 41) u59 59),Z3760,Z785⟩,⟨(R u85 Z1107 85),Z2382,(R (R Z4034 u27 27) u91 91),(R u85 Z1107 85)⟩,⟨Z1537,Z2753,Z1537,Z1537⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1542,Z2791,(R u65 Z19 65)⟩,⟨Z491,(R Z1865 u116 116),(R u121 Z3138 121),Z491⟩,⟨Z792,Z2205,Z3784,Z792⟩,⟨(R u85 Z1156 85),(R u63 Z2392 63),Z4042,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1646,Z2851,(R u65 Z128 65)⟩,⟨Z519,(R u101 Z1939 101),Z3302,Z519⟩,⟨Z817,Z2233,Z3896,Z817⟩,⟨Z1217,Z2474,Z4070,Z1217⟩⟩,⟨⟨Z182,Z1752,(R Z2911 u116 116),Z182⟩,⟨Z609,Z2029,Z3327,Z609⟩,⟨(R Z934 u81 81),Z2265,Z3938,(R Z934 u81 81)⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R Z2615 u49 49) u59 59),Z4120,(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨Z333,Z1808,(R u58 (R u57 Z2951 57) 58),Z333⟩,⟨Z720,(R Z2139 u41 41),Z3656,Z720⟩,⟨(R (R Z1040 u92 92) u116 116),Z2358,Z3977,(R (R Z1040 u92 92) u116 116)⟩,⟨Z1496,Z2654,Z1496,Z1496⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1546,Z2796,(R u65 Z63 65)⟩,⟨Z498,(R Z1869 u116 116),Z3199,Z498⟩,⟨Z797,Z2220,Z3826,Z797⟩,⟨(R u85 Z1167 85),Z2426,(R (R Z4053 u27 27) u91 91),(R u85 Z1167 85)⟩⟩,⟨⟨Z150,(R Z1654 u92 92),(R Z2880 u64 64),Z150⟩,⟨Z543,(R u101 Z1985 101),Z3306,Z543⟩,⟨Z823,Z2243,Z3906,Z823⟩,⟨Z1222,Z2484,Z4077,Z1222⟩⟩,⟨⟨Z186,Z1756,(R u121 Z2938 121),Z186⟩,⟨(R Z616 u92 92),Z2043,Z3432,(R Z616 u92 92)⟩,⟨Z969,Z2269,Z3946,Z969⟩,⟨(R u28 Z1406 28),Z2636,Z4137,(R u28 Z1406 28)⟩⟩,⟨⟨Z401,(R Z1813 u97 97),(R u58 (R u57 Z2956 57) 58),Z401⟩,⟨Z774,(R Z2164 u122 122),Z3708,Z774⟩,⟨(R u85 Z1062 85),Z2367,Z4022,(R u85 Z1062 85)⟩,⟨Z1516,Z2659,Z1516,Z1516⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u63 Z1563 63),(R Z2803 u117 117),(R u65 Z69 65)⟩,⟨Z502,(R u101 Z1891 101),(R Z3207 u122 122),Z502⟩,⟨Z808,Z2224,Z3861,Z808⟩,⟨Z1182,(R Z2434 u127 127),(R (R Z4057 u27 27) u91 91),Z1182⟩⟩,⟨⟨Z161,Z1712,Z2899,Z161⟩,⟨Z565,(R u101 Z1996 101),Z3310,Z565⟩,⟨Z923,Z2255,(R (R Z3924 u27 27) u91 91),Z923⟩,⟨Z1227,(R (R (R Z2537 u81 81) u97 97) u117 117),Z4106,Z1227⟩⟩,⟨⟨Z190,Z1765,(R u121 Z2942 121),Z190⟩,⟨Z656,Z2049,Z3525,Z656⟩,⟨(R (R Z988 u81 81) u91 91),(R u101 Z2311 101),Z3954,(R (R Z988 u81 81) u91 91)⟩,⟨(R u28 Z1410 28),(R Z2644 u116 116),Z4145,(R u28 Z1410 28)⟩⟩,⟨⟨Z406,Z1818,Z3052,Z406⟩,⟨Z780,(R Z2169 u122 122),Z3756,Z780⟩,⟨(R u85 Z1103 85),Z2373,Z4027,(R u85 Z1103 85)⟩,⟨Z1532,Z2665,Z1532,Z1532⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1606,(R u63 Z2814 63),(R u65 Z116 65)⟩,⟨Z506,(R u101 Z1933 101),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z506⟩,⟨Z813,Z2229,Z3883,Z813⟩,⟨Z1202,(R Z2459 u64 64),(R (R Z4063 u27 27) u91 91),Z1202⟩⟩,⟨⟨Z176,Z1728,(R Z2906 u116 116),Z176⟩,⟨Z587,Z2011,Z3316,Z587⟩,⟨Z927,Z2261,Z3931,Z927⟩,⟨(R u121 Z1271 121),(R (R Z2589 u116 116) u122 122),Z4112,(R u121 Z1271 121)⟩⟩,⟨⟨Z287,Z1798,(R u58 (R u57 Z2947 57) 58),Z287⟩,⟨(R Z670 u69 69),(R u121 Z2093 121),Z3632,(R Z670 u69 69)⟩,⟨Z1027,Z2341,Z3966,Z1027⟩,⟨(R u28 Z1414 28),Z2649,Z4152,(R u28 Z1414 28)⟩⟩,⟨⟨Z472,Z1843,(R (R Z3101 u92 92) u122 122),Z472⟩,⟨Z786,(R (R Z2194 u41 41) u59 59),Z3761,Z786⟩,⟨(R u85 Z1108 85),(R u63 Z2385 63),Z4035,(R u85 Z1108 85)⟩,⟨Z1538,Z2765,Z1538,Z1538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1543,Z2792,(R u65 Z21 65)⟩,⟨Z492,Z1866,Z3158,Z492⟩,⟨Z793,Z2217,Z3787,Z793⟩,⟨(R u85 Z1157 85),(R u63 Z2394 63),Z4046,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1647,(R (R Z2856 u117 117) u127 127),(R u65 Z129 65)⟩,⟨Z521,(R u101 Z1940 101),Z3303,Z521⟩,⟨Z820,Z2234,Z3897,Z820⟩,⟨Z1219,Z2477,Z4072,Z1219⟩⟩,⟨⟨Z183,Z1753,(R u121 Z2935 121),Z183⟩,⟨(R Z612 u92 92),Z2030,Z3328,(R Z612 u92 92)⟩,⟨Z936,Z2266,Z3940,Z936⟩,⟨(R Z1339 u122 122),(R (R Z2616 u49 49) u59 59),Z4121,(R Z1339 u122 122)⟩⟩,⟨⟨Z336,Z1809,(R u58 (R u57 Z2952 57) 58),Z336⟩,⟨Z723,Z2154,Z3668,Z723⟩,⟨(R (R Z1041 u92 92) u116 116),Z2361,Z3979,(R (R Z1041 u92 92) u116 116)⟩,⟨Z1500,Z2655,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1550,Z2797,(R u65 Z64 65)⟩,⟨Z499,(R Z1870 u116 116),Z3200,Z499⟩,⟨Z804,Z2221,Z3829,Z804⟩,⟨(R u85 Z1168 85),(R Z2429 u127 127),(R (R Z4054 u27 27) u91 91),(R u85 Z1168 85)⟩⟩,⟨⟨Z156,(R Z1655 u92 92),(R Z2884 u64 64),Z156⟩,⟨Z547,(R u101 Z1986 101),Z3307,Z547⟩,⟨Z825,Z2251,Z3907,Z825⟩,⟨Z1223,Z2486,Z4103,Z1223⟩⟩,⟨⟨Z187,Z1758,(R u121 Z2939 121),Z187⟩,⟨(R Z617 u92 92),Z2045,Z3436,(R Z617 u92 92)⟩,⟨Z972,Z2270,Z3949,Z972⟩,⟨(R u28 Z1407 28),(R Z2641 u116 116),Z4138,(R u28 Z1407 28)⟩⟩,⟨⟨Z402,(R Z1814 u97 97),(R u121 Z3027 121),Z402⟩,⟨Z775,(R Z2166 u122 122),Z3716,Z775⟩,⟨(R u85 Z1066 85),Z2369,Z4024,(R u85 Z1066 85)⟩,⟨Z1527,Z2661,Z1527,Z1527⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1582,(R Z2804 u117 117),(R u65 Z70 65)⟩,⟨Z503,(R u101 Z1895 101),(R Z3209 u122 122),Z503⟩,⟨Z809,Z2225,Z3875,Z809⟩,⟨Z1191,Z2435,(R (R Z4058 u27 27) u91 91),Z1191⟩⟩,⟨⟨Z172,Z1723,Z2900,Z172⟩,⟨(R u28 Z571 28),(R u101 Z1997 101),(R Z3311 u127 127),(R u28 Z571 28)⟩,⟨Z924,Z2257,Z3925,Z924⟩,⟨Z1228,Z2541,Z4107,Z1228⟩⟩,⟨⟨Z258,Z1770,(R u121 Z2943 121),Z258⟩,⟨Z657,Z2051,Z3614,Z657⟩,⟨Z989,(R u101 Z2317 101),Z3958,Z989⟩,⟨(R u28 Z1411 28),(R Z2645 u116 116),Z4146,(R u28 Z1411 28)⟩⟩,⟨⟨(R u65 Z446 65),Z1839,Z3084,(R u65 Z446 65)⟩,⟨Z781,Z2170,Z3758,Z781⟩,⟨(R u85 Z1104 85),Z2374,Z4030,(R u85 Z1104 85)⟩,⟨Z1533,Z2666,Z1533,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u28 Z1611 28),Z2838,(R u65 Z117 65)⟩,⟨Z507,(R u101 Z1934 101),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z507⟩,⟨Z814,Z2230,Z3884,Z814⟩,⟨Z1213,(R Z2460 u64 64),Z4067,Z1213⟩⟩,⟨⟨Z177,(R Z1735 u33 33),(R Z2907 u116 116),Z177⟩,⟨Z593,Z2017,Z3317,Z593⟩,⟨Z929,Z2262,Z3933,Z929⟩,⟨Z1288,(R (R Z2591 u116 116) u122 122),Z4115,Z1288⟩⟩,⟨⟨(R Z296 u69 69),Z1799,(R u58 (R u57 Z2948 57) 58),(R Z296 u69 69)⟩,⟨Z671,(R u121 Z2096 121),Z3652,Z671⟩,⟨(R Z1036 u92 92),Z2342,Z3969,(R Z1036 u92 92)⟩,⟨(R u85 Z1482 85),Z2650,Z4162,(R u85 Z1482 85)⟩⟩,⟨⟨Z486,Z1844,(R (R (R Z3102 u92 92) u116 116) u122 122),Z486⟩,⟨Z787,(R Z2195 u59 59),Z3762,Z787⟩,⟨(R u85 Z1109 85),(R u63 Z2388 63),Z4038,(R u85 Z1109 85)⟩,⟨Z1539,Z2766,Z1539,Z1539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1544,Z2793,(R u65 Z25 65)⟩,⟨Z495,(R Z1867 u116 116),Z3188,Z495⟩,⟨Z795,Z2218,Z3789,Z795⟩,⟨(R u85 Z1159 85),(R u63 Z2399 63),Z4047,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1648,Z2859,(R u65 Z130 65)⟩,⟨Z539,(R u37 Z1971 37),Z3304,Z539⟩,⟨Z821,Z2236,(R (R Z3902 u27 27) u91 91),Z821⟩,⟨Z1220,Z2482,Z4075,Z1220⟩⟩,⟨⟨Z184,Z1754,(R u121 Z2936 121),Z184⟩,⟨(R Z614 u92 92),Z2031,Z3333,(R Z614 u92 92)⟩,⟨(R (R Z957 u17 17) u27 27),Z2267,Z3944,(R (R Z957 u17 17) u27 27)⟩,⟨(R (R Z1340 u92 92) u122 122),(R (R Z2618 u49 49) u59 59),Z4122,(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨Z399,Z1810,(R u58 (R u57 Z2953 57) 58),Z399⟩,⟨Z771,Z2156,Z3670,Z771⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2362,(R (R Z4018 u27 27) u91 91),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1512,Z2657,Z1512,Z1512⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1553,Z2799,(R u65 Z65 65)⟩,⟨Z500,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z3205 u122 122),Z500⟩,⟨Z805,Z2222,Z3830,Z805⟩,⟨(R u85 Z1170 85),(R Z2431 u127 127),(R (R Z4055 u27 27) u91 91),(R u85 Z1170 85)⟩⟩,⟨⟨Z159,(R Z1657 u92 92),(R Z2885 u64 64),Z159⟩,⟨Z556,(R u101 Z1987 101),Z3308,Z556⟩,⟨Z920,Z2252,Z3914,Z920⟩,⟨Z1225,Z2487,Z4104,Z1225⟩⟩,⟨⟨Z188,(R Z1760 u97 97),(R u121 Z2940 121),Z188⟩,⟨Z645,Z2046,Z3458,Z645⟩,⟨Z981,Z2271,Z3950,Z981⟩,⟨(R u28 Z1408 28),(R Z2642 u116 116),Z4141,(R u28 Z1408 28)⟩⟩,⟨⟨Z403,(R Z1815 u97 97),(R u121 Z3028 121),Z403⟩,⟨Z777,(R Z2167 u122 122),Z3719,Z777⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2371,Z4025,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1529,Z2662,Z1529,Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1587,Z2806,(R u65 Z71 65)⟩,⟨Z504,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z3210 u122 122),Z504⟩,⟨Z810,Z2227,Z3880,Z810⟩,⟨Z1200,(R Z2456 u64 64),(R (R Z4061 u27 27) u91 91),Z1200⟩⟩,⟨⟨Z173,Z1724,Z2901,Z173⟩,⟨(R u28 Z573 28),(R u101 Z2000 101),(R Z3314 u127 127),(R u28 Z573 28)⟩,⟨Z925,Z2259,Z3928,Z925⟩,⟨Z1231,Z2586,Z4110,Z1231⟩⟩,⟨⟨Z262,Z1773,(R u121 Z2944 121),Z262⟩,⟨(R Z668 u69 69),Z2054,Z3619,(R Z668 u69 69)⟩,⟨Z1016,Z2329,Z3959,Z1016⟩,⟨(R u28 Z1412 28),Z2646,Z4150,(R u28 Z1412 28)⟩⟩,⟨⟨Z455,Z1840,(R (R Z3099 u116 116) u122 122),Z455⟩,⟨Z784,(R (R Z2191 u41 41) u59 59),Z3759,Z784⟩,⟨(R u85 Z1106 85),Z2379,Z4031,(R u85 Z1106 85)⟩,⟨Z1536,Z2667,Z1536,Z1536⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u28 Z1612 28),Z2839,(R u65 Z118 65)⟩,⟨Z512,(R u101 Z1936 101),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z512⟩,⟨Z815,Z2231,Z3885,Z815⟩,⟨Z1215,(R Z2461 u64 64),Z4068,Z1215⟩⟩,⟨⟨Z178,Z1749,(R Z2908 u116 116),Z178⟩,⟨Z598,Z2023,Z3318,Z598⟩,⟨(R Z930 u81 81),Z2263,Z3936,(R Z930 u81 81)⟩,⟨(R (R Z1336 u92 92) u122 122),(R (R Z2593 u116 116) u122 122),Z4116,(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨(R Z298 u69 69),Z1800,(R u58 (R u57 Z2949 57) 58),(R Z298 u69 69)⟩,⟨Z697,(R u121 Z2100 121),Z3653,Z697⟩,⟨(R (R Z1037 u92 92) u116 116),Z2345,Z3971,(R (R Z1037 u92 92) u116 116)⟩,⟨(R u85 Z1487 85),Z2652,Z4163,(R u85 Z1487 85)⟩⟩,⟨⟨Z488,Z1851,(R (R (R Z3104 u92 92) u116 116) u122 122),Z488⟩,⟨Z789,Z2198,Z3763,Z789⟩,⟨(R u85 Z1111 85),Z2389,Z4039,(R u85 Z1111 85)⟩,⟨Z1540,(R Z2778 u53 53),Z1540,Z1540⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
