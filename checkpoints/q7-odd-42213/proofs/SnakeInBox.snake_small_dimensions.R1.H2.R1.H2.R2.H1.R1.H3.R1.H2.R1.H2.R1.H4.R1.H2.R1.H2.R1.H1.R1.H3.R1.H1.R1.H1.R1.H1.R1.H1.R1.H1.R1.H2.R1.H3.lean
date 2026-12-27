import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2727590 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 12684992677) (lf 53332287348761) (lf 3342663)) (node (lf 7674566190327676371080) (lf 101717107875993) (lf 141302345490641) (lf 125354795368476)) (node (lf 10330573015638421454868) (lf 106115691307167) (lf 139654017433774) (lf 139654889193596)) (node (lf 106113677893785) (lf 14631420108) (lf 141304358887615) (lf 106113677893785))) (node (node (lf 1105927) (lf 35737416622121) (lf 15101305051) (lf 3514795)) (node (lf 15944596496389) (lf 9150449853405299277976) (lf 1044961022799544484) (lf 105564391079976)) (node (lf 981886983818403986) (lf 106115557105825) (lf 1024053) (lf 981886983818403986)) (node (lf 125905424130181) (lf 7449731087) (lf 141304224555201) (lf 125905424130181))) (node (node (lf 22541666164743) (lf 1387141674136010772) (lf 69825498701915) (lf 3219847)) (node (lf 12147925125) (lf 68723839311901) (lf 8781695141208057757862) (lf 105565330604086)) (node (lf 8191075032088930599054) (lf 13758931077) (lf 1153058410315186360) (lf 8191075032088930599054)) (node (lf 100617059360903) (lf 15101206673) (lf 3383707) (lf 100617059360903))) (node (node (lf 11342585993) (lf 101717107957927) (lf 140202833862815) (lf 85772107743256)) (node (lf 100615985488019) (lf 1564735) (lf 136904835899561) (lf 1835104)) (node (lf 53328528777233) (lf 1035945575865442438) (lf 141304224653501) (lf 53328528777233)) (node (lf 6789194545579406164104) (lf 14765555860) (lf 3244331) (lf 6789194545579406164104)))) (node (node (node (lf 1409359877) (lf 1433647) (lf 14967087323) (lf 3293515)) (node (lf 7674638256168252833928) (lf 106115288703129) (lf 1013431976714698912) (lf 92369580261406)) (node (lf 720660063086346376) (lf 140200551866551) (lf 2023603) (lf 720660063086346376)) (node (lf 106113677861009) (lf 14832771277) (lf 9445881521099733975230) (lf 106113677861009))) (node (node (lf 4765048839) (lf 106114751783081) (lf 15101305037) (lf 3211631)) (node (lf 99516071190675) (lf 16845873339) (lf 57731273252903) (lf 136350717116456)) (node (lf 51129505521685) (lf 7121298999747529801888) (lf 16712130775) (lf 51129505521685)) (node (lf 810742502202318980) (lf 14966972615) (lf 1157564758855778496) (lf 810742502202318980))) (node (node (lf 84122371432583) (lf 101716973625493) (lf 69825498701903) (lf 3441023)) (node (lf 30238650343447) (lf 139100906021045) (lf 1908841) (lf 139650191573046)) (node (lf 1318945) (lf 56630687948871) (lf 17114833147) (lf 1318945)) (node (lf 819750800968704134) (lf 1728659) (lf 3408153) (lf 819750800968704134))) (node (node (lf 95118293082253) (lf 9076653869361651925158) (lf 140202699579599) (lf 105563317338136)) (node (lf 118208171532423) (lf 35738356211743) (lf 139104127590573) (lf 1867876)) (node (lf 53330676293657) (lf 15638077639) (lf 1153060609606910140) (lf 53330676293657)) (node (lf 8560118009301034123400) (lf 1540282755513507862) (lf 3359031) (lf 8560118009301034123400)))) (node (node (node (lf 13221568645) (lf 11879702695) (lf 16846151899) (lf 3424599)) (node (lf 12013707411) (lf 136901614280857) (lf 1153045214430625952) (lf 117658348077086)) (node (lf 828750302635262088) (lf 140200551833759) (lf 1859795) (lf 828750302635262088)) (node (lf 8264866511433774596240) (lf 13758931085) (lf 141304359002361) (lf 8264866511433774596240))) (node (node (lf 13355786375) (lf 106114751766673) (lf 139103322218653) (lf 3482023)) (node (lf 12147925139) (lf 16845856923) (lf 13208364209916567142438) (lf 105565196386356)) (node (lf 121506572181645) (lf 9445602263833815416992) (lf 17114783927) (lf 121506572181645)) (node (lf 56628540137479) (lf 8781650092566125265038) (lf 3252619) (lf 56628540137479))) (node (node (lf 10268778631) (lf 846776247694688404) (lf 123710025195735) (lf 92368640737296)) (node (lf 47832447049751) (lf 139101174472885) (lf 66527500738601) (lf 136352327729216)) (node (lf 53328528793629) (lf 15503843527) (lf 17114816699) (lf 53328528793629)) (node (lf 57727649128487) (lf 14832787653) (lf 3522841) (lf 57727649128487))) (node (node (lf 87420906365063) (lf 9076653868811560468630) (lf 8265145767599913156766) (lf 138548666662936)) (node (lf 7895918115861830975622) (lf 69823216705591) (lf 1648378493358686254) (lf 1884262)) (node (lf 106113677910173) (lf 1044949476048404616) (lf 2089087) (lf 106113677910173)) (node (lf 1532077) (lf 118211661586583) (lf 3522871) (lf 1532077)))) (node (node (node (lf 11074183301) (lf 16040452263) (lf 53332555816989) (lf 3318163)) (node (lf 14161207443) (lf 136901614182553) (lf 130307766132933) (lf 136350046027806)) (node (lf 120407060603027) (lf 1441187619047702560) (lf 1024121) (lf 120407060603027)) (node (lf 99517413531813) (lf 1695823) (lf 141304358969537) (lf 99517413531813))) (node (node (lf 13355901063) (lf 12148170899) (lf 139103053652125) (lf 3449251)) (node (lf 12147957909) (lf 35738222026781) (lf 127008828350631) (lf 1474612)) (node (lf 86441664369572614550798358) (lf 1876165) (lf 2039929) (lf 86441664369572614550798358)) (node (lf 127005338443943) (lf 15101206735) (lf 3350935) (lf 127005338443943))) (node (node (lf 92919001325701) (lf 170428463505446) (lf 140202833862871) (lf 123154966773776)) (node (lf 87421443301511) (lf 139100905971885) (lf 16712016103) (lf 125358687682646)) (node (lf 53328528793617) (lf 15503777927) (lf 141304224768237) (lf 53328528793617)) (node (lf 101716168335525) (lf 14765670596) (lf 3424553) (lf 101716168335525))) (node (node (lf 113811198713999) (lf 136901614297269) (lf 12986944728738600452128) (lf 100066027552796)) (node (lf 7896026205551422750854) (lf 140200686117051) (lf 131407143362735) (lf 2064508)) (node (lf 123705863954585) (lf 181425459019852) (lf 1720444884026638398) (lf 123705863954585)) (node (lf 4094042157) (lf 1108007568553951382) (lf 3522881) (lf 4094042157))))) (node (node (node (node (lf 1106053) (lf 15906218149) (lf 66526426882073) (lf 3162443)) (node (lf 7674638247921714299016) (lf 136901614297257) (lf 141302345490593) (lf 1277980)) (node (lf 10330573011789929414664) (lf 140200686117039) (lf 2056439) (lf 10330573011789929414664)) (node (lf 123705863938201) (lf 1679437) (lf 140204578824383) (lf 123705863938201))) (node (node (lf 1006706695) (lf 35737416605737) (lf 139103322218715) (lf 3539297)) (node (lf 29139004497941) (lf 4094124059) (lf 1062975421309026468) (lf 117659019165736)) (node (lf 1286173) (lf 141300197728417) (lf 827445) (lf 1286173)) (node (lf 125906229502117) (lf 14027448519) (lf 141303956119745) (lf 125906229502117))) (node (node (lf 22541666164741) (lf 99517816152213) (lf 53332690001999) (lf 3416479)) (node (lf 6641530511650192507012) (lf 106115557187765) (lf 9076843046387410583718) (lf 123157516910646)) (node (lf 8191210140627843104910) (lf 125907840311429) (lf 140754200477880) (lf 8191210140627843104910)) (node (lf 127005875364007) (lf 1008921229322190992) (lf 3211529) (lf 127005875364007))) (node (node (lf 11342651529) (lf 101717107957911) (lf 140202699612375) (lf 86871619387416)) (node (lf 118208171532435) (lf 35738356244535) (lf 15638241449) (lf 136354475212896)) (node (lf 53330676293661) (lf 14027382981) (lf 141304224522429) (lf 53330676293661)) (node (lf 8560118009301034123428) (lf 1761367) (lf 3309867) (lf 8560118009301034123428)))) (node (node (node (lf 2483200005) (lf 4228259887) (lf 14832853203) (lf 3342667)) (node (lf 1812111379) (lf 136902151184565) (lf 1153045214564941984) (lf 98966650126366)) (node (lf 828750302635278484) (lf 140200551866527) (lf 2056419) (lf 828750302635278484)) (node (lf 123708011454617) (lf 15906513101) (lf 9445881521099197104318) (lf 123708011454617))) (node (node (lf 9597689991) (lf 97318524493969) (lf 16980386013) (lf 3244399)) (node (lf 10268876947) (lf 12819325083) (lf 61029808136231) (lf 138549740404776)) (node (lf 51131384602653) (lf 9445602264933595545776) (lf 16712130743) (lf 51131384602653)) (node (lf 1026915284316102788) (lf 16040714439) (lf 1157563659344150720) (lf 1026915284316102788))) (node (node (lf 92918464454791) (lf 846777897163571364) (lf 69825498701855) (lf 3539327)) (node (lf 47830836387863) (lf 139100906021021) (lf 66527500755045) (lf 123158187999296)) (node (lf 18144022470681) (lf 56630687883271) (lf 16980599003) (lf 18144022470681)) (node (lf 1035923583082487942) (lf 14698602707) (lf 3424537) (lf 1035923583082487942))) (node (node (lf 112710479126669) (lf 9076653869361651925142) (lf 122609976598687) (lf 125354526933016)) (node (lf 118209782210711) (lf 69823350956087) (lf 130307430383788) (lf 136354743648356)) (node (lf 53330676293649) (lf 15638077637) (lf 1153060609606779068) (lf 53330676293649)) (node (lf 8560118009301034107016) (lf 1540279456911376406) (lf 3424567) (lf 8560118009301034107016)))) (node (node (node (lf 10000375941) (lf 12819243183) (lf 14967070875) (lf 3473751)) (node (lf 14161191059) (lf 106115288604825) (lf 15504023779) (lf 123155906297886)) (node (lf 87421711769747) (lf 140200551768223) (lf 1859763) (lf 87421711769747)) (node (lf 8265006124671624773776) (lf 15906611405) (lf 141304359002337) (lf 8265006124671624773776))) (node (node (lf 10134610055) (lf 106114751733905) (lf 16980353229) (lf 3252619)) (node (lf 10537345173) (lf 9224227824150620029082) (lf 128108608413863) (lf 117659824472116)) (node (lf 6936696433977169445004) (lf 1679557) (lf 16577781975) (lf 6936696433977169445004)) (node (lf 10847144907794660253702) (lf 1712209) (lf 3260675) (lf 10847144907794660253702))) (node (node (lf 11342520455) (lf 846777897163456660) (lf 140202833862875) (lf 98965710602256)) (node (lf 47832446984199) (lf 139101174472877) (lf 136904835916005) (lf 138551351017536)) (node (lf 18144022437905) (lf 13893165191) (lf 16846119099) (lf 18144022437905)) (node (lf 57727112241161) (lf 14832787605) (lf 3490079) (lf 57727112241161))) (node (node (lf 113809185431687) (lf 106115288719541) (lf 1843297) (lf 86871887822876)) (node (lf 7896026205551489900690) (lf 69823216672799) (lf 1648386740299874350) (lf 136354877866086)) (node (lf 123705863954589) (lf 127556637982856) (lf 210015244632158) (lf 123705863954589)) (node (lf 1532079) (lf 135804653068439) (lf 3375425) (lf 1532079)))) (node (node (node (lf 13221666949) (lf 16040583343) (lf 53332555702301) (lf 3375457)) (node (lf 7748434236364146507923) (lf 7084382990303170461848) (lf 130307766132901) (lf 138549069316126)) (node (lf 120407194820755) (lf 1441187619047604256) (lf 991333) (lf 120407194820755)) (node (lf 125905692598437) (lf 5436465223) (lf 141304358772929) (lf 125905692598437))) (node (node (lf 13356032135) (lf 12550856883) (lf 9298167940976811278492) (lf 3506553)) (node (lf 99516339626117) (lf 35738221977645) (lf 131407143297191) (lf 136351522422836)) (node (lf 86441664369572614550765582) (lf 1613957) (lf 206716307046488) (lf 86441664369572614550765582)) (node (lf 100616656707719) (lf 14027448465) (lf 3449251) (lf 100616656707719))) (node (node (lf 10268778629) (lf 170428463505430) (lf 123710025162911) (lf 1179664)) (node (lf 100615985504407) (lf 139100905971869) (lf 136904835915945) (lf 1753174)) (node (lf 53330676293663) (lf 127008023109831) (lf 141304224768221) (lf 53330676293663)) (node (lf 92919941079177) (lf 14765670548) (lf 3457321) (lf 92919941079177))) (node (node (lf 113811198828687) (lf 106115288719529) (lf 12986944728738332016672) (lf 105563585773596)) (node (lf 1253401) (lf 106115691372719) (lf 140203773255855) (lf 2080894)) (node (lf 106113677910161) (lf 1695949) (lf 141304358985967) (lf 106113677910161)) (node (lf 11879686309) (lf 1108003719927611542) (lf 3547567) (lf 11879686309))))) (node (node (node (node (lf 1204359) (lf 15906349229) (lf 66526963769369) (lf 3244363)) (node (lf 7674638256168252850316) (lf 136901614297241) (lf 141302345375905) (lf 136349911810076)) (node (lf 10330573015638421454856) (lf 140200686117023) (lf 2023651) (lf 10330573015638421454856)) (node (lf 106113677893777) (lf 6241787981) (lf 9445881521099734106334) (lf 106113677893777))) (node (node (lf 2617319431) (lf 35737416605713) (lf 16980353243) (lf 3359079)) (node (lf 29138736029701) (lf 12819341499) (lf 1062977070777794724) (lf 123156577386536)) (node (lf 33537051025429) (lf 141300197695665) (lf 17114800375) (lf 33537051025429)) (node (lf 125905692565637) (lf 14966989007) (lf 1157564759124410560) (lf 125905692565637))) (node (node (lf 22541666230281) (lf 103916265447589) (lf 69825498701911) (lf 3359103)) (node (lf 1237015) (lf 139101174472891) (lf 9076870068535266164902) (lf 125356540198966)) (node (lf 8191210140627843072142) (lf 15369543813) (lf 136905708339384) (lf 8191210140627843072142)) (node (lf 127005338427527) (lf 1761491) (lf 3277077) (lf 127005338427527))) (node (node (lf 6198790635083801870468) (lf 101717107859607) (lf 122610245099679) (lf 98966247473176)) (node (lf 118209782145171) (lf 69823350956091) (lf 16712016041) (lf 139653010145376)) (node (lf 35736342700049) (lf 15637995717) (lf 139104127525053) (lf 35736342700049)) (node (lf 8560081976655523119240) (lf 52232641372183) (lf 3326251) (lf 8560081976655523119240)))) (node (node (node (lf 10000343173) (lf 7449485359) (lf 16846135515) (lf 3178833)) (node (lf 10134659219) (lf 101716973658265) (lf 9445746397716005126304) (lf 100066161770526)) (node (lf 828746454143238280) (lf 105015642808479) (lf 2056403) (lf 828746454143238280)) (node (lf 123708011454609) (lf 14832738501) (lf 9445881518900173848766) (lf 123708011454609))) (node (node (lf 10134560903) (lf 106114751783057) (lf 15101304989) (lf 3285391)) (node (lf 99516339626131) (lf 16845889723) (lf 1612349146718330918) (lf 139649252048936)) (node (lf 51131384569877) (lf 9445602264933595545760) (lf 17114783975) (lf 51131384569877)) (node (lf 1368103) (lf 16040845519) (lf 3195139) (lf 1368103))) (node (node (lf 9731907719) (lf 846777897163571348) (lf 52232909938719) (lf 85771570872336)) (node (lf 47830433718279) (lf 106115557138605) (lf 57731273498665) (lf 125357211287616)) (node (lf 18144022470673) (lf 1468229558850871302) (lf 16980598971) (lf 18144022470673)) (node (lf 1384489) (lf 14430134419) (lf 3473689) (lf 1384489))) (node (node (lf 918828891648401540) (lf 9076626847213796245654) (lf 140202699579551) (lf 126454038577176)) (node (lf 118209782145159) (lf 69823350956079) (lf 138554371571884) (lf 138553766936676)) (node (lf 88521357631641) (lf 127557309087940) (lf 1139548160517701820) (lf 88521357631641)) (node (lf 163831125229612) (lf 12617996333166656798742) (lf 3473719) (lf 163831125229612)))) (node (node (node (lf 11074117765) (lf 16040468655) (lf 9224371956933029675162) (lf 3490135)) (node (lf 10403111059) (lf 136902151184553) (lf 15436906723) (lf 125354929586206)) (node (lf 102815008792731) (lf 9371810785588751548590) (lf 1728691) (lf 102815008792731)) (node (lf 8265006124671490523280) (lf 14832738445) (lf 141304359002305) (lf 8265006124671490523280))) (node (node (lf 11208351879) (lf 12282405043) (lf 14832738461) (lf 3375481)) (node (lf 99516071190661) (lf 1548349) (lf 131407143526599) (lf 123157382692916)) (node (lf 8117414157133615939732) (lf 15369609413) (lf 16577781943) (lf 8117414157133615939732)) (node (lf 100617059377319) (lf 53331750395921) (lf 3293443) (lf 100617059377319))) (node (node (lf 84122371432581) (lf 1499191) (lf 123710025195679) (lf 100065222246416)) (node (lf 87421443301523) (lf 139101174472861) (lf 15638257893) (lf 139650862661696)) (node (lf 35736342749209) (lf 15503909063) (lf 1144052860663316666) (lf 35736342749209)) (node (lf 10920940892388331929608) (lf 14161584277) (lf 3522847) (lf 10920940892388331929608))) (node (node (lf 96217938927759) (lf 101717107974313) (lf 12986944728738600517712) (lf 92369446043676)) (node (lf 7896026202252887867526) (lf 106115691405495) (lf 140203773452495) (lf 139653412798566)) (node (lf 88521357598865) (lf 127557309087880) (lf 210015244632126) (lf 88521357598865)) (node (lf 12483674284) (lf 1108007568553951430) (lf 3440961) (lf 12483674284)))) (node (node (node (lf 13221798021) (lf 16040452239) (lf 68725987057693) (lf 3440993)) (node (lf 1220629) (lf 9150449853405433594008) (lf 1062977070778040516) (lf 139648580960286)) (node (lf 120409073901723) (lf 1441187618913386528) (lf 991285) (lf 120409073901723)) (node (lf 99517145063557) (lf 7449747535) (lf 141304224751841) (lf 99517145063557))) (node (node (lf 7305658333200028598407) (lf 12282388627) (lf 1826911) (lf 3539321)) (node (lf 10537312389) (lf 35738221977629) (lf 9076870068535266394310) (lf 138550545711156)) (node (lf 105014166282391) (lf 15369543813) (lf 141303956185273) (lf 105014166282391)) (node (lf 127005875314855) (lf 15101206733) (lf 3514795) (lf 127005875314855))) (node (node (lf 11342520453) (lf 170427993604118) (lf 140202833862863) (lf 136349106503696)) (node (lf 100615582834823) (lf 139100905906333) (lf 15638257833) (lf 139652339056726)) (node (lf 35736342732825) (lf 127007486173319) (lf 139105067180253) (lf 35736342732825)) (node (lf 97318121808009) (lf 14094467220) (lf 3522857) (lf 97318121808009))) (node (node (lf 927837190414786694) (lf 106115288719513) (lf 12986944727638820388896) (lf 117658213859356)) (node (lf 18143619768341) (lf 106115691372703) (lf 139654017630382) (lf 138555109113976)) (node (lf 123705863954577) (lf 1794253) (lf 141304358953199) (lf 123705863954577)) (node (lf 11879686285) (lf 1108007568553853078) (lf 3227975) (lf 11879686285))))) (node (node (node (node (lf 9798992004) (lf 15906218125) (lf 1794139) (lf 3260747)) (node (lf 7674638256168252850312) (lf 106115288703145) (lf 1153045214564942032) (lf 139648446742556)) (node (lf 10330573015638421438472) (lf 105015911309471) (lf 2023635) (lf 10330573015638421438472)) (node (lf 123708011454621) (lf 14027432133) (lf 9445881521099734106302) (lf 123708011454621))) (node (node (lf 4764803079) (lf 35737416572945) (lf 14832853149) (lf 3457383)) (node (lf 10182836931262867980292) (lf 12685107355) (lf 1892455) (lf 1376296)) (node (lf 51131384569883) (lf 141300197695649) (lf 16712130791) (lf 51131384569883)) (node (lf 125906229436549) (lf 16040730831) (lf 1157564759124213952) (lf 125906229436549))) (node (node (lf 9740061023700435124228) (lf 103916265447573) (lf 53332690001951) (lf 3383707)) (node (lf 47830433718291) (lf 103916399665309) (lf 9076870067985174806694) (lf 1490998)) (node (lf 8191210140077751713934) (lf 1630279) (lf 140754200363192) (lf 8191210140077751713934)) (node (lf 127005875298439) (lf 1794259) (lf 3375385) (lf 127005875298439))) (node (node (lf 86321394720901) (lf 7010591510958326464662) (lf 140202699612319) (lf 100065759117336)) (node (lf 100615985488007) (lf 35738356211759) (lf 139104127590605) (lf 126459138850916)) (node (lf 53328528744465) (lf 13356277897) (lf 1153060609606910172) (lf 53328528744465)) (node (lf 8560118005452542083208) (lf 1540282755513507910) (lf 3391797) (lf 8560118005452542083208)))) (node (node (node (lf 11074084997) (lf 7449468967) (lf 14832853147) (lf 3359063)) (node (lf 10403094675) (lf 136901614280873) (lf 1153045214564843680) (lf 105563719991326)) (node (lf 828750302635278472) (lf 140200551833775) (lf 2056371) (lf 828750302635278472)) (node (lf 7084274890716363292816) (lf 15906480325) (lf 9408965512754617893054) (lf 7084274890716363292816))) (node (node (lf 11208302727) (lf 106114751766697) (lf 139103322218701) (lf 3342703)) (node (lf 10537312403) (lf 12550824091) (lf 1612345848116068390) (lf 100067638165556)) (node (lf 103914654638229) (lf 9445602264933595480224) (lf 17114783959) (lf 103914654638229)) (node (lf 56628540153895) (lf 16040714383) (lf 3227907) (lf 56628540153895))) (node (node (lf 92919001325703) (lf 828761849185206420) (lf 69825364418591) (lf 86871082516496)) (node (lf 47832447000599) (lf 106115557138589) (lf 66527500754985) (lf 1572928)) (node (lf 35736342749213) (lf 14430101703) (lf 17114816731) (lf 35736342749213)) (node (lf 26940786663433) (lf 14698569875) (lf 3490073) (lf 26940786663433))) (node (node (lf 918828892453707908) (lf 9076653869361651826838) (lf 140202699514015) (lf 1245208)) (node (lf 6715326495144419672198) (lf 69823350956063) (lf 1957999) (lf 139653278580836)) (node (lf 88521357631633) (lf 114362498449544) (lf 1153060608667254972) (lf 88521357631633)) (node (lf 1433773) (lf 1540282755446259734) (lf 3506487) (lf 1433773)))) (node (node (node (lf 13221601413) (lf 12819226791) (lf 1810525) (lf 3277149)) (node (lf 12013723795) (lf 136902151184537) (lf 130307497681093) (lf 1294366)) (node (lf 120407194837147) (lf 1581121) (lf 1126035161941164210) (lf 120407194837147)) (node (lf 29139809902597) (lf 8707854109071898083468) (lf 141304358969569) (lf 29139809902597))) (node (node (lf 11208417415) (lf 12550840499) (lf 16980353181) (lf 3424633)) (node (lf 10268876933) (lf 35738222026805) (lf 131407143526567) (lf 125356405981236)) (node (lf 8117414157133615890572) (lf 13758931077) (lf 16577650871) (lf 8117414157133615890572)) (node (lf 96218610196615) (lf 1513254010252525584) (lf 3326211) (lf 96218610196615))) (node (node (lf 9731907717) (lf 1396149973036613654) (lf 123710025162959) (lf 105562780467216)) (node (lf 118207768879251) (lf 103915996946589) (lf 128108608659625) (lf 123159664394326)) (node (lf 53328528793625) (lf 14430036103) (lf 2072701) (lf 53328528793625)) (node (lf 10920940892388331913224) (lf 14832672917) (lf 3227943) (lf 10920940892388331913224))) (node (node (lf 113810124972175) (lf 101717107974297) (lf 12986944728738600517664) (lf 98966515908636)) (node (lf 7896026205551489900678) (lf 106115691405471) (lf 140203773452463) (lf 2031736)) (node (lf 106113677910169) (lf 127557309071496) (lf 210015244501054) (lf 106113677910169)) (node (lf 3288703013) (lf 999917328870719638) (lf 3506497) (lf 3288703013)))) (node (node (node (lf 7231862348606289805445) (lf 1450033) (lf 12839492372788972978204) (lf 3490145)) (node (lf 15944596496403) (lf 9150449853405433495704) (lf 1062977070778040484) (lf 100066832859176)) (node (lf 837756402579759250) (lf 106115691389089) (lf 1024101) (lf 837756402579759250)) (node (lf 125906229469349) (lf 7449731143) (lf 141304224751809) (lf 125906229469349))) (node (node (lf 1122313) (lf 1482805) (lf 53332690034775) (lf 3187075)) (node (lf 12147990677) (lf 35738221912093) (lf 9076870068535266394278) (lf 139650057355316)) (node (lf 105014031999119) (lf 15369609413) (lf 140754200477928) (lf 105014031999119)) (node (lf 127004935774343) (lf 14027432081) (lf 3547567) (lf 127004935774343))) (node (node (lf 10268844169) (lf 1396149973036613654) (lf 123710025097375) (lf 139647641436176)) (node (lf 118207768879239) (lf 9298023808194401632412) (lf 16712016101) (lf 125359358771296)) (node (lf 53328528777241) (lf 127008023044231) (lf 141304224653533) (lf 53328528777241)) (node (lf 128104447385737) (lf 120960373522580) (lf 3195179) (lf 128104447385737))) (node (node (lf 44533509398537) (lf 136902151184567) (lf 141302345490653) (lf 123155772080156)) (node (lf 10330320810210796666888) (lf 140200686117047) (lf 131407076245678) (lf 139654620758136)) (node (lf 123708011454623) (lf 1794255) (lf 141304358887647) (lf 123708011454623)) (node (lf 15906250925) (lf 66526963769431) (lf 3293511) (lf 15906250925))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c0e0a782e90631 0x99e133850904dd 0x9be2e586390c39 0x94a382c23504d5) (w 0x15da05dc0bb033a 0xc0c0fa470785e6 0x16c00342f985f2 0x183c1f6470980a2)) (q (w 0x1c2e08285c70b82 0x932386c4470802 0x11a41fa470f8512 0x191c30747118a5e) (w 0x1c5632385e88e27 0x1c6612d87178b8e 0x1f238dc44b0e0d 0x664275407d843a))) (q (q (w 0xf541c78251033e 0x1cc041471d8a2a 0x171a041c38100de 0x15da38fc3e90e26) (w 0x16ee30885bb0c92 0x117c390c4550701 0x6c05780068e47 0xf6a392c3d907b6)) (q (w 0x1ca62b387278a1a 0x159a395c0d104b5 0x191c322472d8a92 0x1cc606c80068e5f) (w 0x141c1fe473381aa 0x115c1a783f787ee 0x30419d83dc8e6b 0x8f411d81208e6f)))) (q (q (q (w 0xbdc18081f48e73 0x1cee0bb810e85ef 0x1cf62a485950ad5 0x1bea39fc0b907b5) (w 0x1b4a3a0c5430a4a 0x1b523a1c5990b22 0x1c063a187010b3e 0x1cf23a1c5490ad5)) (q (w 0x191c30d474585a2 0x15123a4c6450e8f 0x11ea3a5c4d90a4e 0xb642b5474d87fe) (w 0x14fa3a7c5930a92 0x149c26c87518b22 0x1bfc2ca86d08ea7 0x184a380c7010dfa))) (q (q (w 0x151a309c6270c62 0xc44135475589ca 0x138c24e47578a62 0x1a8414086c08eb3) (w 0x9f4149869e8eb7 0x188430f475b8eb6 0xfea3aec5f70c3f 0xccc1ec475f86aa)) (q (w 0x1d8e2a485688ec3 0x14bc236835707f9 0x1d961ab83f687fb 0x1d523b3c2eb0aed) (w 0x191c2f94769851e 0x1d0e2c987428ed7 0x9323b6c7150be5 0x8bc0fa476f8a12))))) (q (q (q (q (w 0x1dc619983e0845f 0x18223b9c0b90d71 0x7b41bc85e30c32 0x1dde29485428eeb) (w 0x9323bcc52b0a85 0x1df6058877b8472 0x15123bfc0b1000d 0xd5c003478189ca)) (q (w 0x1e160cc82528f07 0x17923c3c2d10ad5 0xf6a2f2c1ed0b72 0x14c41354789878a) (w 0xbf40dd82668f17 0x66417c832a8f1b 0xb6c2b5432b85a2 0x1e462a681f48f1f))) (q (q (w 0xe023c9c43707b5 0xdd23cac427086a 0x7d23cbc373070e 0x190c2f341fb83f6) (w 0x1e6e1ab83fa8f33 0xccc21a80af07c1 0x10dc2a4878e8f3b 0x1e860da82668f3f)) (q (w 0x1912184c30903e9 0x14541ef46458ed6 0x1dae0cf833904a2 0x1e8e29285910a81) (w 0x17d431bc6390c6d 0x189632386248f4b 0x150a2f1c5e303d9 0x10ac3a146478a4a)))) (q (q (q (w 0x13740df81e88f4f 0xf3c08c84148f53 0x170430783e88233 0xc623d6c61b0f57) (w 0x17a412e47af8eda 0x1e5439247b18b82 0x1ece060877e8e4b 0xf841e383930701)) (q (w 0x80c0d4801907ba 0xce424e84a103b2 0x151435985230db2 0x3c12846b38a4e) (w 0x10cc1c482df06ee 0xe04003833307c2 0xb7e28a83c70792 0x8e43dac40d0a2d))) (q (q (w 0xcec19980070702 0x1ecc16f83dd07b6 0x7240f781f305bf 0x1acc145828f04f2) (w 0x1ace29385450246 0x10d419980bd07c1 0xf1c1e48381000e 0x1acc33e87b78e4a)) (q (w 0x12cc01d835106aa 0x10d43b847b98972 0x1ef61e383810f77 0xccc1bb838907c1) (w 0xf1c1e483810e12 0x10342c785a68f7f 0xccc1c08409084a 0x1efe3df83dd07b6)))))) (q (q (q (q (q (w 0x1f0605b80ab000d 0x17c08447bf8f7e 0xecc01f83768f87 0x1f1e02f810e8f8b) (w 0x199a12bc76d04ad 0x1aba3b6c66504f2 0x1abe3b682850522 0x9623b6c2eb04b1)) (q (w 0x17d23e4c2eb0f5e 0x1efa2ecc5d90c72 0x12ec259803b06a2 0xa6425dc1c9042e) (w 0xec2398297050a 0x12cc293853f0a8a 0x1ee63dc84010cde 0xe023dfc3390941))) (q (q (w 0x2fc3de47cb878e 0x7bc0f982df0e4a 0x2f400342df8392 0x10d41e483e10f7b) (w 0x9e416f47258e4a 0xb7e2a2828b051e 0x17bc2de861507cd 0x16f6175844504b2)) (q (w 0x1924308c6390c21 0x16162a485848f9b 0x17ae32486390bd5 0x13b23e7c57704b2) (w 0x1f4624e84a10406 0xf7a3e9c2d903e9 0xb243e947d5882e 0x17a63a385e88fa7)))) (q (q (q (w 0x93a3a3c3450fa1 0x11141f347d7846a 0x1f6e273849c8fb3 0xb2e16582dd03e9) (w 0xc5216ec7490aed 0xaae0a281410556 0x26a18ac5b90b6d 0x188430a45b78472)) (q (w 0xdda30ac5ef0b73 0x2b43bd47dd80ae 0x1f7e2a585168ef7 0x1f8623b875d0631) (w 0x12cc3f1c5270a7d 0x15462a881f48fcb 0xfb43f3c61504b9 0x32c38647e9819e))) (q (q (w 0x1fa63f486c08e1b 0x22e8c5bf0ba1 0x4122d7c5b10b5e 0x31408045b1808a) (w 0x1fb611a824a8fd7 0x17c22eec5bf0bb9 0x6e40fa45bf8b7e 0x1f5e13c87d68be3)) (q (w 0x163a2f0c5e103d9 0x18141bc47ef85c2 0x1fc616181f48c0b 0xb1e16b82c703e9) (w 0xb5e37685910ddd 0x1bec3f9c5910df1 0x45e08b84148feb 0x179e2f386430b91))))) (q (q (q (q (w 0x1fb2100c2010499 0x9e4382464384f2 0x1fe6274849e8fef 0x19ea3fdc0c904bd) (w 0x1fea3fec16902be 0xbf419447ff85e6 0x173431885da9003 0x176e0af84768b9b)) (q (w 0x1c32401c7e707d5 0x18e42e5470d82ae 0x97a31cc5f50b97 0x15242c3480585d2) (w 0x2026170825e900f 0x1bea405c0a30d05 0x183c3ec480d888a 0x19f6359867c8c1f))) (q (q (w 0x1ace22283550db5 0x152c2ad87610701 0x1f1423d455b8a2e 0xf843fe809d020e) (w 0x186c2e384330e4a 0x156e3e5855a8e4b 0x156a392c59f0e4a 0x183a2adc7250666)) (q (w 0xd4436d855b0b82 0xd1c2a2826106aa 0x12e4259803b0a4e 0x19bc3f286b30f72) (w 0x1fa42de86c684c3 0xd443db867d068e 0x12cc01d81ad06aa 0x167c35987b90972)))) (q (q (q (w 0x1fd433787e504c2 0xb7a130c7e50aae 0x12cc01d852706a2 0x186c23b42df8972) (w 0x156e1a284a08973 0x16f618e86390209 0x163a2e0c2790a89 0x44c09a460f8622)) (q (w 0x1ace29086f88cfb 0xd141f0472584c2 0xf2411e85168f6f 0x148416f86b88f73) (w 0x1f1439286bc8f8b 0x1512130c26105be 0x12cc13082df850a 0xa5c25d46bd8a4e))) (q (q (w 0x149c2a2853f0532 0x98423984b30076 0xf141fc42618d7a 0xac415785168967) (w 0xac60318110855f 0x151225dc2270639 0xa4435c46bd8522 0x1f1616687f08e4b)) (q (w 0x150212bc2570635 0xf141ee47e984f2 0x1bec2cb86e08fe3 0x15da3f2c2610fca) (w 0x92a407c44f05de 0x140c28485690936 0xbe2408c5470a86 0xb442b4832d09d2))))))) (q (q (q (q (q (q (w 0x54c32a48138a92 0x134c24984c28cab 0x168c3bb48158a4e 0x206622b83f4902f) (w 0x206e1e5845107e9 0x14dc07283cd07f5 0x207e0728006903b 0x208601c803b04d9)) (q (w 0x12fa411c3ab0a01 0x113c38348258926 0x10bc1de84908e0f 0x189e3188626904f) (w 0x18c629384d30a89 0x7d2414c1c304d1 0x454159482b85ea 0x20b608a81348567))) (q (q (w 0x130a0fdc21303f5 0x8dc0fd482f8062 0x7ee198824d04a6 0x92a418c0b907b9) (w 0xe2c24848338a26 0xc5618a8000906b 0x1ba241bc45107ed 0x34434b44d189a2)) (q (w 0xc3c18448398d8e 0x20ee0d3824e8613 0x161c41ec21904d1 0xc3e2988549061e) (w 0x8d4382821704d9 0x140c2a681f5107f 0x210e29a87049083 0x93a422c35906e9)))) (q (q (q (w 0x89c32d42018402 0x17e62fd85f8908f 0xfa200ac015026d 0xec23e6c80f0f9a) (w 0xc3c3e9484980ee 0xce40d5430f846a 0x213612783dd1097 0x3ce07b800501e5)) (q (w 0xf6a07bc03704d1 0xb140fa484f8856 0x17ec2ea485185a6 0x17ee24c85668bab) (w 0x1d5e11a80db0ead 0x15440fa830b0b11 0xb440fd832c90a7 0x162c281858c83f7))) (q (q (w 0x1f61d7807c8b17 0x14fa2c6c52b0fed 0x14ac3f447f78a52 0x1d5e13b87568fd3) (w 0xff23c6c0e70f19 0x14c3d443fd81d2 0x201606888048f53 0x22dac5b50001)) (q (w 0x16cc00045ad8b5a 0x7b62ef81ec8003 0xde22d9c60306f1 0x18241bc45df8c0e) (w 0xde630583788c07 0x174a2e7c6210b9d 0x18fc2d945d38c42 0x16b632085ac8b67))))) (q (q (q (q (w 0x175a0f6c64103d9 0x18cc2fe45d78c66 0x631680008bfb 0x17fa2efc62d0bbd) (w 0x18642da45ff8c32 0x180e30c86028b6b 0xcaa303c27b0f19 0x1654409432b850e)) (q (w 0x20e00180828c13 0xf24305c33b000d 0x10ac1ed83e10c33 0x18b6174872a8c43) (w 0x96a319c5350985 0xe0231fc64b0b7e 0x15aa229c45308ba 0x1cae2758641840a))) (q (q (w 0xf6c1f0838f0a1a 0x1e2a3c6c42b0e52 0x1e9418c478b8612 0x21560ce824e9027) (w 0x132c3784857846a 0x1cae39585668997 0x1bb628c851b0dd9 0x1cfc42cc3c9000d)) (q (w 0x146c28e86b690b7 0xf641c7872a8d6f 0x2176215872d0a92 0xcb411682311055) (w 0x80c275482b8662 0x15ac125839310bf 0x218628185090ad2 0x15bc2b581ff0f21)))) (q (q (q (w 0x1e462a4858883ff 0x93400c82030355 0x15bc2b5850f0496 0x8c411681f490c7) (w 0x219622085768463 0x41a433c50d07f5 0x6bc25648698142 0x21b611b82b290d7)) (q (w 0x1fb2220c44108ed 0x15342b5486f84e6 0x600085c490e3 0x1ba220c4190881) (w 0x2fc1ed43918722 0xdba439c4370b8b 0xe4c2b5487586a6 0x1c461a7871090ef))) (q (q (w 0xf6a43cc4330ec1 0x27c2da487b8182 0x19c02b808890fb 0x2206139826a90ff) (w 0x1d923eac09d0fa9 0x73c082476581d2 0x221639785769107 0x207a074c0e90f35)) (q (w 0x8342bc479b81da 0x8d414f420b8416 0x1832106c25304a2 0xfd240fc3b70b66) (w 0x932443c53306aa 0x1a1a444c23504e6 0xc443c8488b90e6 0x600080a6911b)))))) (q (q (q (q (q (w 0x18f2053c2d11111 0x27c20f488f8ba2 0x18142ef85af0c2e 0x944287856a9123) (w 0xb942bb489385a2 0x225e2ca86ce912b 0x226e37c88998df6 0x12f2447c88f0a75)) (q (w 0xe742b9489d86aa 0x17121cec44908f6 0x8d44404449878a 0x227e00e80069103) (w 0x1a450c51b0dd1 0xf1407680e50e6e 0x220629b88809147 0x15da452c0c1000d))) (q (q (w 0x1e9429d48a785c2 0xe3421d47a5863a 0x18bc27848a987ba 0x22ae1d983748c5f) (w 0x22b611082230bc5 0x752457c51507b5 0x21322ecc31b0bb2 0x1cdc11c80b10402)) (q (w 0xd5c07683fa909b 0x147c37548b18a6e 0x18e631c81069167 0x191618d86450af1) (w 0x222245ac71504b5 0x12ba45bc2cf017e 0x6bc266886b073e 0x22ee19983dc9173)))) (q (q (q (w 0x1c6a443c3c5110d 0x1bda45ec7ff0bd6 0x73c3ff48bf9142 0x73e2fc85bf0636) (w 0x97a31cc6390635 0x1ffe08287178e2e 0x3fa3aec75d08ed 0x1d8a460c5ef0b9e)) (q (w 0x173408248c38b22 0x9bc23d41d583aa 0xd3c1c045cd820e 0xccc2138380918b) (w 0xf1405f83dd0f12 0x231e1e287110d06 0x11cc463888b0b4d 0x21cc341488b878a))) (q (q (w 0xf1444585710b4e 0x49407f488b88e6 0x3242ea81cf0272 0x192c3b3412585e6) (w 0x171c2f98703024a 0x147c3f94125916a 0x15fc26241cf8dd2 0x492463c355110e)) (q (w 0xba406486fb0896 0x73c36386cf024b 0x22fc445869704f2 0x232e1e287369193) (w 0xcde1df833706ed 0x12cc46580e3000d 0x23121fec46d07fa 0x12cc1fd84130666))))) (q (q (q (q (w 0x2c4071809b07ba 0x1a04dc3c50472 0xf14465809b01d2 0x104e02683748137) (w 0x22fc04dc5290135 0xbac45a446d9192 0x12f410c81c89193 0x15c19b48cd8986)) (q (w 0xdd43cb83c2866f 0x22f60d788bc919f 0xf72468c81d000d 0x22c446883650efe) (w 0x151436388cb078a 0xd9645f852908da 0x22c4236c84d000d 0x73436388cb078a))) (q (q (w 0x11b6074846c91a3 0x1a5a469c1af04ad 0xf72092c6cf024a 0x49444548d58162) (w 0x1762092c09b039e 0x4941b241cf835e 0xa8c0f64125917e 0x13cc21e86290272)) (q (w 0xd1c110822307ea 0x21ac257831b0632 0x189c2e985f31172 0x97c2f685ef0e2a) (w 0x1bc406482e9035e 0x132429486e90d2e 0x1b3c1e2857109b2 0x9e4363852907fa)))) (q (q (q (w 0x7b6294853f0a86 0xdba151c8771185 0x4940f64365805a 0x22f434b41ed917e) (w 0x26c1fec6fb0de2 0x9e40f684d90d8e 0x14a4092853f0a86 0x10342aa4125917e)) (q (w 0x13ce1e6800683db 0x155623b87490ae5 0x22fc092828b11a1 0x73423683fc8bb3) (w 0x150c2cc88cb078a 0x14a4145854509b2 0x49645f81250bb2 0x4940ab809b0d2d))) (q (q (w 0xc344144125917e 0x11b6064869087fb 0x1b6a2ecc3a70a01 0xba412d4125824a) (w 0x89418e46298192 0x1d260da8268844b 0x12fa414c46307e9 0x14942b884bd0fca)) (q (w 0x21ae30f863a8fcb 0x117c43bc3b9091d 0x22e62cb86469117 0x4c1ca813100dd) (w 0x4e040808703fa 0x1be02d80b50221 0xf82098c531100d 0x126439548bd8856)))))))) (q (q (q (q (q (q (q (w 0x20be017882e91a3 0x4322ccc5990c8d 0x1aaa323c26d005e 0x1eb423b46ab883a) (w 0x235e2cf85428f5b 0x151246cc051000d 0x36408748db89be 0x126024817511bb)) (q (w 0x237e01f80c50219 0x2386085802d0221 0x6aa425c33b1095 0x1502471c24f0402) (w 0x98425f45418a4e 0x124c24e4261897a 0x86c41e48e589a6 0x239e1e283fa907b))) (q (q (w 0x2052425c84b07c1 0x3dc2c648e9838e 0x1cf207bc2350a56 0x982475c2d5086e) (w 0x23b629384d30926 0xf62257c613095d 0x14943c84613878a 0x5ec118832891df)) (q (w 0x8c619c83d882f7 0xfaa478c84b049d 0x10ac2b748f38e26 0x49e093813891eb) (w 0xfaa076c0ed11cd 0x124c28b48f7819e 0x23ee19d83d891f3 0x94c1268239113d)))) (q (q (q (w 0x23fe051810091fb 0x16ea480c1690201 0x512481c44505d6 0xf82482c58b043a) (w 0x12f2483c0bd0676 0x242629684f506a2 0xee4244490b8926 0x14cc44e490d88ae)) (q (w 0x117622e858a913b 0xf72487c5151061 0x80c0d449118672 0x1d7e299875e9227) (w 0xdca48ac2d50ad5 0x10dc2b6491786aa 0x152416985689233 0xa643c0456989d2))) (q (q (w 0x24761a783fa9237 0x9323e1c1750f85 0x10dc3c4491f8516 0x23be2c888ee9243) (w 0xf6a491c4d90fc5 0x134c3f148a99152 0x165c292853e924b 0xfd401c83f88b2f)) (q (w 0x24a61c784ea924f 0xba409c85d30bdd 0xe0209cc0c90c52 0xfec1fb83a50796) (w 0xdc29483750f2e 0xfea3cbc4c3005e 0x126429f492b806e 0x24b639488bd0a0e))))) (q (q (q (q (w 0x1fc2497c42b0461 0xf1443c49318672 0x24d6286856a9267 0x4e249bc46b0ec9) (w 0x20d42b7413982aa 0x116e22d8764906b 0x8c249cc1550631 0xce41f0493b878a)) (q (w 0x244249fc0b9127b 0x124c25049418792 0x1e1e2d087869287 0x159a4a2c3870921) (w 0xbac12d49478a1a 0x252e26d85449293 0xd5429487971199 0x2536249879789b2))) (q (q (w 0xc624a7c33906d9 0x111c23b495182c6 0x25561e2871092a7 0xfe23c4c0b90f11) (w 0x244c24e49578796 0x2502489c5110942 0x14408749418156 0x191a4adc0dd12b3)) (q (w 0x10ac1ec40dd81ba 0x10ac2c9872c8c8f 0x257e0de826c92bb 0xb7a4b0c52b05bd) (w 0x93a16fc52b09be 0x43a4b1c19f0152 0x14c4307496580c6 0x14c418882708c1f)))) (q (q (q (w 0x25a613a824c92cf 0x21b24b5c05706dd 0xd7c279486d8616 0x13ce29983f707f2) (w 0x92a4b6c2150a01 0x8ba125c19f046e 0x14d413442298452 0x25be00e81a8845f)) (q (w 0x21224b8c2db0cf5 0x2c42db48498776 0xef41c049738792 0xc2409849758772) (w 0x25de067825a8263 0xa940fa49798e2a 0xa962b58567040a 0x25ee05184370d05))) (q (q (w 0x23fa4bec3ff08ed 0x1efc268497f8296 0xf2c41449818992 0x10a43b048298a5e) (w 0x13fa4c1c5110ec3 0xfa210ec21d075e 0x1cbc40744ff888a 0x100c3e649858be6)) (q (w 0x89c31c47cd889e 0x30442a4639808a 0x261e10981e290ab 0x20923e6c0cb0f99) (w 0x17f431548258386 0x18ae02281068bfb 0x12b62f686270959 0xfa22f6c515049d)))))) (q (q (q (q (q (w 0x141c4884627887a 0x262e0d187f89313 0x150a3bbc2910eed 0xac24c6c5290b4e) (w 0x21324c7c18b0172 0xb0c125484d8792 0xce41ef4991850e 0x26560ab89529327)) (q (w 0x265e0df83590985 0x12724ccc38b06ed 0xa0c2a2499b8716 0xe94248499d8a56) (w 0x26861c2841e933f 0x268e222816912f9 0xaca412c5351049 0x3141f442b38476))) (q (q (w 0x10be2178834934b 0x15a207bc27901ed 0x9d442b45698b2a 0x9862938260906b) (w 0x23e21fec53507f9 0x14dc07648578a4e 0x23e6146896281db 0xcaa151c5490545)) (q (w 0x164c42e432b8b2a 0x231e29988c690bb 0x23c231cc1650c71 0x141426248f18402) (w 0x8e447c44c18982 0xa8e2c882a2898b 0x1aa635480610cb9 0x1e3a43ec0a110f9)))) (q (q (q (w 0x1c9e21b80bf0e4e 0x15ba3c7c5930b09 0x9e43bc48f9871e 0x258e1e084908ef3) (w 0x22324d3c2910a8d 0x33c081488d8a62 0x152429885169353 0x26b606383e89357)) (q (w 0x42a4d7c7b307b5 0x1cda4d8c0d70152 0x26ce14488550a2a 0x26d623784670701) (w 0x1b7622584470db9 0x1b7434884450d39 0x15f42bd85168d23 0x1b7627b858e8afb))) (q (q (w 0x1b6434a80d10f59 0xfa234ac51b0d8a 0x78236cc0d1089e 0x35400341e1836e) (w 0xc8e1918768936f 0x934284891b0ded 0x1bda3b4c2890172 0x2e40ef81110646)) (q (w 0x4420efc7690512 0x7a20eec32103ba 0x2e414481dd00c6 0xdfc1b088ce83bb) (w 0xf2406b81b91152 0x62401b800703ea 0x7740ed8111021a 0xb3414480b903be))))) (q (q (q (q (w 0x1da416782c305a2 0x7840fa40d79366 0x8e4003804f0452 0xb0c06b824f03b7) (w 0xa2405c8769059a 0xb0c0ed40d79366 0x2e4129824f059a 0x1a5a0edc9b30512)) (q (w 0x1b6c1ff8695088e 0x67c39f84170dc2 0x37c47081770292 0x1454003804f021a) (w 0x26cc144824d0472 0x35c05c888903b6 0x35c16886ec83bb 0x35e0ed81dd033e))) (q (q (w 0x76e32781610ce5 0x76c0a881590c99 0x7764cf848a83b7 0x8920efc23512d1) (w 0xc41fb41e182ca 0xd5440d4225805a 0x34412f424f8a66 0xcec4b542c385e6)) (q (w 0x32c22683e8859b 0x1136300834c8647 0x412300c5931119 0xe1423b469582aa) (w 0xbbc49c438588f6 0x1386270899c8ed3 0x206e177844b0aed 0x26842efc5df0c2d)))) (q (q (q (w 0x246e26d899c8c2f 0x24e632585f90631 0x206e0ad82ef1036 0xc6418e82e31159) (w 0x25ae1ff87d892d3 0x20fa1c6c38d11f1 0x9d43f6483f84ee 0x6fc1af84c291f3)) (q (w 0x10fc302499d8a66 0x9dc41d499f8886 0x14d44af40b5816a 0xcec05b83e09077) (w 0x268613a885492bf 0x4424d9c5270a85 0x1fea4dcc10f011a 0x14a446d47fb835e))) (q (q (w 0x26f626f85469377 0x1ec24c7c98f01ad 0x33c1f649bf819e 0x113618a844c9383) (w 0x25be24f896f0939 0x6e00d808f000d 0x23e222890307d9 0xc6c442c8850be5)) (q (w 0x112621684489387 0x16602c819d03cd 0x16fc0cec1af0ed9 0x314138476d8c7a) (w 0x5a418d49c585c2 0xee01d892a938f 0x15e23d7c7af12ed 0x111406782eb0c7e))))))) (q (q (q (q (q (q (w 0x23c25587ce9257 0xbac4958401088a 0x1d7418e49c9819e 0x33c31f87668ebb) (w 0xbac0e749cb85d6 0x273600c81a8839f 0x22b24e0c4451381 0x33418a49cf8b6a)) (q (w 0x6bc12f49d1818e 0x1c1613a870493a7 0x9722edc41d0bb5 0x178a4eac0cf004a) (w 0x1eda4ebc2ed05ca 0x6b412f47b7817a 0x204e409853a93b3 0x40a4edc3b306dd))) (q (q (w 0x275a4eec041019a 0x118430049df857e 0xc541a583ea8c03 0xe7c2b9431593a2) (w 0x5f424849e187ce 0x25c6168897082fb 0x1b0434786010da9 0x168443149e38d96)) (q (w 0x8d44b3486385a2 0x279e0e3800693cb 0x1d5e36387570d2d 0x9aa4f4c1c70985) (w 0x7d2453c503114e 0x75a17ac2f505f6 0xcb2005c0090016 0x1c401e41d785fa)))) (q (q (q (w 0xbf62a58380807b 0x1b924f5c88d0d2d 0x164c36549ed8b42 0x27b436a49ef8b2a) (w 0x183c34749ed93de 0x27be2a485950d82 0x1e3e29684f70f1d 0xc624f8c4e90351)) (q (w 0x99a094c12d0252 0x5c4341412d81ce 0x166c37049f38d9e 0x27d61a383ea8b37) (w 0x27de17b82290651 0x93419582370451 0x250a195c2d104a6 0xaec2f1494389ae))) (q (q (w 0x8740a242b7856e 0x7d4296830b0b16 0xc4c482421d90a6 0x2416189858a8617) (w 0x1b7629683130db9 0x250a10ec30b0439 0xc243a4430b833e 0x1a408a81f48e93)) (q (w 0x27e61658137026a 0x23e24fdc17f0d19 0xc1c0fa49fd833e 0xfc4ed4307861a) (w 0x201c1d6847093b7 0x1f4c2b544718f22 0x20ee11a883a93ff 0x20b6165882d03e9))))) (q (q (q (q (w 0x4d44fbc11513ed 0xe54119806c9403 0xbdc50081330652 0x27ec361406d93ee) (w 0x39c07080068653 0x6d41868267072b 0x99e41a81df0fa6 0x7aa096c1bb0259)) (q (w 0x67c4c884e30452 0x150626d85408377 0x1b241ac19b0ff1 0x1b616780bb0f0a) (w 0x1e160fa855110d9 0x402257c4af11ed 0xe2c246486d819e 0x164c230872b0ace))) (q (q (w 0x13a40fa448d8a92 0x20cc3fc81f493ef 0x7ac10887d30496 0x18c27181e783ce) (w 0x67c0f34211833e 0x1fe6293894a83cf 0x94c11b819903e9 0xb543584253849a)) (q (w 0x13ec2c7494b8cee 0x13e027800693f7 0xd82500c34707cd 0x280e1b983770746) (w 0x1a502c5050941 0xfc45548219042 0x281e0aa81009157 0x201a400c2331001)))) (q (q (q (w 0x201e29684f70626 0x1d8a093c12b024d 0x1840f5412b89d2 0x281e0658a0683d7) (w 0x7fa3f3c7e707d1 0xd1c4014a098426 0x200e25f84bd035a 0xaaa505c4f90701)) (q (w 0xebe27c83ad075e 0x1e42506c56905f1 0x161e2a48587075a 0x18aa2d8c1670b61) (w 0x108c1c0462b82ce 0x1a34413848b1116 0x222c3464a0f8652 0x1c8450743298652))) (q (q (w 0x209c194c68d0652 0x20262df88088e43 0x214a507c4df0a7d 0x1e4418987d30256) (w 0x75e0bb81d68257 0x214e24e89f10941 0x27c619e81a70941 0x1a9a508c0370985)) (q (w 0x102423844d189a2 0x14b4506873d0f22 0x283627b84be8e7b 0x20d411485f103c5) (w 0x284e2498991033e 0xcf619e81a11285 0xdba256c4ad04b9 0x179c1204943807e)))))) (q (q (q (q (q (w 0x7d42f88a0c8bcf 0xcd43ed45f18a5a 0xace15981f48fb7 0x6a2446c9b51119) (w 0x10c43a14a0d8006 0x14ac1428542942b 0x4c250bc66f0d8e 0x117c243413189ee)) (q (w 0x36c0874a198772 0x111c4f54285850a 0x15344fb49eb887a 0x13a418382b293ef) (w 0x10408242b38ada 0x15ac40382ca9437 0x287e1c5872a943b 0xb2c2b589f70add))) (q (q (w 0x287e50f856693ef 0x2092510c9790b8d 0x1ac1cb4a2389ee 0x139c19a8439077e) (w 0x5e00b8390866b 0x2d21c8c2351341 0x9d441d40b5846a 0x20ee144898e8873)) (q (w 0xcaa02cc28d00b1 0x10044ca432b850e 0x265620189a8931f 0x6ea4d0c4011381) (w 0xb1c3c241bb850e 0x84614682108f0b 0xeba036c28700d9 0x135c50943af89ea)))) (q (q (q (w 0x143e28788a69353 0x932194c4730651 0xb6c05f8437115e 0xe3c4688546914f) (w 0x10ac2b3850707b2 0x22be2ce85430a06 0x1b2133c27504cd 0xa1c4d4406d82e2)) (q (w 0xca62d083289353 0x248a159c2cb0565 0xa443a542cb8b3a 0x1e443c782a49383) (w 0x97425483ea8f1f 0x13c62fe84f08f23 0x1d0c3a781310fa5 0x17f60ae81008263))) (q (q (w 0xdc6082803f06e1 0x1d3e237831313f5 0x124c26984f50fc9 0x17a62f4847c93f7) (w 0x94a3a8c5250ea1 0x133c3534a138fa6 0x289e1ac8006944b 0x15e208ec11d0829)) (q (w 0x144c277827105c2 0xd1c06284c30982 0x1c4c39787d907d2 0x7d23ecc4450a6a) (w 0x1ba2438c7d310e2 0x8ec2f844cb8996 0x6f4184822f0a26 0x17fe2ff834c8477))))) (q (q (q (q (w 0x21c40da898704d1 0x129450285610aca 0xb6413a8235033e 0x18c33741b593fa) (w 0x1bfc3fa853e930f 0x28ae29186ea9453 0x11ec220839b103d 0x1c7c0804a2d870a)) (q (w 0x1ba2518c0c7145f 0x28d635c8a338a46 0xad415e8a150d09 0x28de2ce853e942b) (w 0x1b7a51cc6f70dc2 0x2872375c6eb146e 0x1caa50ec5490b22 0x644254a3b8a96))) (q (q (w 0x127442982030abe 0x28f619c87bf0a7e 0x28d426985270926 0x214c00c88bc947f) (w 0x124c26a83390f7e 0x28fe51f86f69483 0x290e05783c90f25 0x39c522c04d0079)) (q (w 0x235a523c1c706b2 0xbfc2c34a4984fe 0x9be137810085ff 0x1efc42980190029) (w 0x124c21b84d50672 0x292e00c83e0802b 0x122a526c3450ab6 0x7fa527c8270e46)))) (q (q (q (w 0x1bea0ffc32f045a 0x111428749eb93d6 0x223e44781068a1f 0x19062a486410e59) (w 0x1ae2528c51d0d61 0x28fe51f8a538a3a 0x291252ac4451135 0x5f2522c1c706b2)) (q (w 0x1a7432f842b0782 0x2f409b417d8dca 0x13543df406780ce 0xe9404340bd8926) (w 0xcc209bc077028a 0xe02196c32d1412 0x1bda198c4250866 0x28e234eca3f1236))) (q (q (w 0x1a74363491b89b6 0x1da64c287688d3b 0x23ec1bb83c712e9 0x28da4c2c33b00ba) (w 0x1502504c52709b6 0x1a1a2a0c2950b3e 0x105c21b867f1346 0x28fe3ec861a9473)) (q (w 0x5742fe89c50631 0x124c0d0855a938b 0x156e529869c8343 0x178e15c82bf0bc5) (w 0x14b42c984610f1d 0x195439044618a92 0x10ac2d0847312c6 0x245406146558292))))))))) (q (q (q (q (q (q (q (q (w 0x8c41f0850d0792 0x1a7619c85a10856 0x1c33ec0af0cf9 0x136c26b8a2a8e43) (w 0x24562938a368f1f 0x200a4b1ca090da1 0x15d437584ef0926 0x192c29384db0a46)) (q (w 0x240417585bf0dc6 0x1eaa375c0cf1292 0x123437f4a57819e 0x123626d84d70d32) (w 0x296634c84610dfd 0x281c215848d122a 0x2962246c1010292 0x18b448ac42b1412))) (q (q (w 0x258c24685c70e2a 0x10dc50e448d819e 0x19fc37186930dca 0x33c50385fd1202) (w 0x189e31388ee8dcb 0xaec12081f70639 0xddc199872283ef 0x19743c783c10912)) (q (w 0x906165842b0d32 0xfc5038a530dd6 0x4040b281490206 0x1b92081c55b019e) (w 0x156c5298103091a 0x6cc01488f68207 0x5a40fb85e10bae 0x1e640e684a70dc6)))) (q (q (q (w 0x173c2fb87130b92 0x9744bb82e705c6 0x171c38a8949091a 0x156c52980cf0206) (w 0x25242ab8a288053 0x149c26d8627019e 0x1c4c4bb82e10052 0x33c08185c70e2a)) (q (w 0x2052014c55b14a6 0x1b340d6833d144e 0x295a081c5230fce 0x290c08141b3888a) (w 0x6cc2e381010ffa 0x1b2c3f18701088a 0xa4368896309b6 0x156c52980cf0aae))) (q (q (w 0xa42a086f68053 0x1aa4120402994a6 0x1b440e6814902ca 0x5cc39041038dc6) (w 0xaf410f86850f52 0x40c3d7831b056a 0x261412a829d0d32 0x100437184dd0856)) (q (w 0x1c542f982eb0052 0x33c52986d11292 0x17fc15b41038ab6 0x82c01183a107de) (w 0x4ec07f831b0af2 0x40c0aa8769089e 0x174c2dc85f30c96 0x17bc38a85bf0b9e))))) (q (q (q (q (w 0x33c253894905d6 0x8e52986d10ab6 0x285417481550f5d 0x1b8c01186ff122a) (w 0x1004529855b0da2 0x149c48d40238052 0xa42008a530046 0x261434e8a2a8047)) (q (w 0x1504371842b09ba 0x294c01484010046 0x6cc3a886be8047 0x1ad420089010b8e) (w 0x136c2a08a370d62 0x33c01186bb0a4e 0x1bda011ca530ab6 0x156c12a829b0e96))) (q (q (w 0x1bda011c02314a6 0x167c491402994a6 0x19bc01180290207 0x10ac49e878c8047) (w 0x5ce28682308277 0x1bda0fbc33f0701 0x5a440942418a3a 0xade3e68696853b)) (q (w 0xaee222840307d1 0x45a171c0cd1435 0x45e21b854b078e 0xcfe067840109fd) (w 0xe86521860b07c1 0x1e321f7c4450971 0x1b84246c59d124a 0x12e60148023013a)))) (q (q (q (w 0x274341897b0741 0x13643ec81c70146 0xf6c1ac86188743 0x150626c837506ee) (w 0x11ec01f84170766 0x2740b4810508ee 0x1114367861b0b8e 0x20bc003455b8742)) (q (w 0xf8400885110792 0x149c26c854107b6 0x11ec20b83b30a83 0x186c2ad80fd08ee) (w 0x1b1c222809d0742 0x40c25c80290046 0x279c26140fd8052 0xf8428883630676))) (q (q (w 0x290c3c9853d0a82 0x1b0c33f8923086e 0x1004293848d0e96 0x28c014809d01fa) (w 0x13e42ec40fd8046 0xf1c19984bd0702 0x1e4c1f083630a22 0x149c33d84370a82)) (q (w 0x111448183e88743 0x40c26c83a08ab7 0x15c404e84b90ab6 0x33c01180a30052) (w 0x6fc00343a181fa 0xa6c19d83630986 0x167c1f085410a22 0x14f421b8a430f26)))))) (q (q (q (q (q (w 0x12343a5867f1246 0x9541d084010a4e 0x8c04e80a301fa 0xc040ff40238052) (w 0x3f62e381048053 0x19ca011c0230d71 0x19e4343867f0c02 0xe86230867283ff)) (q (w 0x1bea246c0c513e9 0x8e12087530046 0x1ae2230c42b08c1 0x27e225cc66f0046) (w 0x211c353453d82de 0x174e2d086ce8b93 0xe022ebc0710101 0x18ba1c3c387074e))) (q (q (w 0x14c417f45e58bca 0x10941e383d885ff 0x18060d787b08bff 0x25fa051c0a3145d) (w 0x1802305c0cb0e3e 0x146c362460181a2 0x189e28d86e68c33 0x1b32317c1af0fcd)) (q (w 0x5dc337465d8a36 0x12b406280cf043a 0x26443538a25035e 0x146c374856903ea) (w 0x14b427784fb0de2 0x11bc2c386c70b16 0x10942198381111a 0x15a618286b90e8a)))) (q (q (q (w 0x18b2342c0cf0b61 0x2e40fd46998e2a 0x145a0fdc1770512 0x22c09c469d878e) (w 0x4e627383808117 0x1aa62a483130549 0xf622f3c5e7020d 0x113c30546b58a1a)) (q (w 0x128c4e683de8c17 0x1b0e28d86de8d77 0x1c3a368c0cb0201 0x146c37746e38172) (w 0x182e201860a8dcb 0x12ba181c30308b9 0xf1c118445d835e 0x257421581390dcf))) (q (q (w 0x1bbe17e872a8dd7 0x1aea373c42b0dcd 0xb4c168850b0a1a 0x7dc27388f50ace) (w 0x1aee21586e70702 0x1a5a373c18b03b9 0x13ec18146ff9432 0xc0e215874310a2)) (q (w 0x5140a180950241 0x5fc22f82f700f6 0x1a0c35c860b0d2e 0xb5416882c510a2) (w 0x15aa03dc37f05a6 0x131a04ac42b02e6 0x48627c81c506ba 0x19bc37d807b0129))))) (q (q (q (q (w 0x121a03dc42b0dce 0x23406140958772 0x5ce1de84868187 0xb16295827f0a85) (w 0x28da169c50d0c8d 0x24b442742f78a06 0x17ec2ff435d8856 0x1264169437f8a96)) (q (w 0xb4e21588f50ad6 0x7dc09c89470c8d 0xb4c17b41398856 0x281a169c42b0ad6) (w 0x23da17bc2e91442 0x171c2608713068e 0x33c3ff8105035a 0x117e2f18968877b))) (q (q (w 0xc6a24cc41b08f9 0x117c17382218442 0x28605089d085cf 0xf6c08483c911b1) (w 0x257c399810992be 0x286050862a88bf 0xbcc06885bb07d1 0x16c451689a0898f)) (q (w 0x18ec2e887130c3e 0x33c222863d0c6a 0x6cc0e980fc8b77 0x1a7423840fd8fce) (w 0x74e2a48531046a 0xd322fdc15b12a5 0x12ac107839f09e2 0x34c2bc825912d6)))) (q (q (q (w 0x34e22284ff05d6 0x207c3ba82bf03c1 0x10dc22f41e1873a 0x186c2fd420f8166) (w 0x1cbc06942598d32 0x1f3a069c7150e26 0x34c31a853b03a2 0x34e22282eb1386)) (q (w 0x1d341c2844103c1 0x18f431d85f90c3e 0x746222872f112a 0x21b20f0c2ed0441) (w 0x57c337422182be 0xd36500836e85db 0xe7e36782d114a5 0x1bc222fc9711295))) (q (q (w 0x1cf436384470c5e 0x15a417f86971072 0xffc1f186cf0702 0x22843b184e70d4e) (w 0xe7c2a4856b084a 0x1a17fc6fb0a3a 0x257c13e818912b6 0x1a3432786631282)) (q (w 0xce448786e289e3 0x18aa27fc51d0d72 0x29c1ce881f013a 0x1b1c23d83850882) (w 0x16ec2e8872f0c3e 0xffc31e86350c76 0x33c07e4569888a 0x9a22ddc44501fb))))))) (q (q (q (q (q (q (w 0x14d417a80b113ce 0x9cc053823504d3 0x262c4f885bb0d8e 0x132451286f10926) (w 0x1c9c34185690a76 0x13fc337851d0d72 0xbfc1cf86a707fe 0x10dc0ed40a79142)) (q (w 0x9f4196882b03ae 0x7ec35c41d78292 0x1b1c263851d0d2e 0x75e22283ff03ae) (w 0x196c21b802913ed 0x57c0b386970d06 0x5240eb866f02ae 0x75e35a856a8053))) (q (q (w 0x2282090c1210701 0x29c1cf82ff0052 0x24fc35c40298d9e 0x22840fdc51d014f) (w 0xbfe51286f084fb 0x161c31b852d0a76 0x1f841c0861d05c2 0x105c212843312fa)) (q (w 0xad401483ff04fa 0x3140ba821c84fb 0x6bc3d284ad108e 0x14b427786f1144a) (w 0x190435485890b16 0x241210ec5490d4e 0x147435c87d309f6 0x87421284330702)))) (q (q (q (w 0x111c4f586970d8e 0xa41ff827d087a 0x294a10ec6fb056a 0x9f60b186830f3e) (w 0x17443d888830639 0x33c31e86350bf2 0x14b427b8802865b 0x132451286f10926)) (q (w 0xffc067832d0a76 0xf1c24b83de865b 0x2234238824703a6 0x1b1c2988309061e) (w 0x139c52987d3065a 0x1a9c1f186410e5a 0x1bec13e821d0cde 0x74e4508029056a))) (q (q (w 0x1f4c298832d0d8d 0xe0452982e10b0e 0x105c21284330fc2 0x19bc35383ff03a6) (w 0xad437d827d043a 0x12b20e9c8a10052 0x1bc42778a25035e 0x1f4c18988070b16)) (q (w 0x1a5c36380cf14a6 0x74c21e844713d6 0x1bec13e821d0cde 0x34a0e9c6a70052) (w 0xe74301421d87fe 0x1cbc30f83850882 0x88c4eb86350c76 0xffc3d288130a76))))) (q (q (q (q (w 0x374003427d888a 0x1dcc05a82771282 0x20f205ac6b9046a 0x14d44128981048a) (w 0x132451286f10926 0x1f4c11a868304fa 0x1b1c28e86b90e4e 0x37635382b5043a)) (q (w 0x58c341872714a5 0xa445081d301ba 0x1dcc4c4812a81bb 0x1dba0e9c51d0d72) (w 0x294c110812b013a 0x1b1c0e9866f053e 0x25f434b843d13d6 0x18ec2e8861f0bf6))) (q (q (w 0xffc29c853b0c7a 0x1a0c0b18417062e 0x1bec2a4856b086e 0x289448586f083a7) (w 0x10941c081d30992 0x15243b1856b09ce 0x20fc52941d38df6 0x203c34b850301b6)) (q (w 0x18d439787670d8e 0x8761ff84450a76 0x31439382a10a1d 0x19bc0e882bb0d06) (w 0x1d9c0fa86c7043a 0x15bc2b584e90a9a 0x14e40f08477082e 0x74c22286a7062e)))) (q (q (q (w 0x18f42fc88a101ba 0x187c31a872f0e26 0xa41ff853b0c76 0x1a5c1078682843b) (w 0x5a40ad81630cde 0x876014821d0292 0x209205ac51d0169 0x15ac438854b1416)) (q (w 0x1ee44f38a3e848b 0x91420b855d1346 0x2d433784b913e2 0xffc06986c70a6a) (w 0x127405e82030fb6 0x5205ac3390926 0x5240b186830e4e 0x132451286f1016a))) (q (q (w 0x228435381d3043a 0x5637080dd0052 0x21c00983250221 0x1e944ef89c68053) (w 0x177c20f40b582c6 0xaec050881e81a7 0xe1423d839d06f2 0x11141ff815f0882)) (q (w 0x3764d281088143 0x28644d80a10cdd 0x2820e9c04310d1 0x1c4c31e85d10aae) (w 0x18ec30f86350e5e 0x2cc06e40a18a76 0x9163ab86b8843b 0x1a0c34b816d041d)))))) (q (q (q (q (q (w 0x1924308896a82db 0xffc3a6839d0736 0x1cbc4f0427d888a 0xffc13e861b0e26) (w 0x88c18e427d888a 0x257c42942a1857e 0xf6215dc339127e 0xd32192c95f1226)) (q (w 0x2504196c00700a2 0x18d4389833912be 0x11ec1d98477082e 0xffc29d863b0c3e) (w 0xe7e26a8376869b 0xd362ab8a550699 0x2861a683ff0141 0x27c02083150899))) (q (q (w 0x27441f58101020a 0x17440e986350e26 0x42218ac3790c7a 0x294a084c0b30302) (w 0x19bc06786c7116e 0xfa406286830212 0x105c44c85710b52 0x18d4389853908ee)) (q (w 0xffc29d863b0c3e 0x5445086a70142 0x85442440a188e6 0xfc1a3853d010e) (w 0x40408283eb013a 0x18d4389863d0ba2 0x2954050410980ee 0x28623980150aae)))) (q (q (q (w 0xaea084c3bb0211 0xce4249849d0abe 0x9a20c0c4c90de2 0x9a6444823504e6) (w 0x262c13480fd0d8d 0x12e433782d113e2 0x1b3c37881810926 0x1324267889b088a)) (q (w 0xffc2ab86a70142 0x2864508473002a 0x1dca07ec23702f5 0x1c4c06e817b8a3a) (w 0x11141ff853b0c6a 0x1dc01440dd9136 0x10cc23a83810766 0x1a5c02f80dd082e))) (q (q (w 0x5240b081510cb6 0xffc29d863b0c3e 0x17fc2ab889b088a 0x10dc10e40298672) (w 0x1c4c0a480290d06 0x11141ff853b0c6a 0x5436785571136 0xa605088a108e6)) (q (w 0xefc06ec3bb0701 0xe04062813684d3 0xf1c180822d07d2 0x4de21b83df0a7a) (w 0x13409b80bf14a5 0x19c33e8335000e 0x10dc16a86970cb6 0x1a0c222815702ce))))) (q (q (q (q (w 0xffc2ab889b0cde 0xce423980150292 0x18d4389802905da 0x228405083ff0a76) (w 0x27bc27d82b2826f 0xe042a4868f0d82 0x10dc34789b5022e 0x2942116c3350b52)) (q (w 0x8b412a829f114e 0x55c0b387fd0cae 0x14e401481370cd2 0x2844508473002a) (w 0xf1c09080068053 0x2fc1ef882d0a0e 0x1a0c34b855f0cfa 0x1f6c168898b13e2))) (q (q (w 0x12e40af8157093a 0x1bc419c866f0926 0x11cc00a8a250302 0xa436784c90292) (w 0x25f2014c8a10142 0xcb2050c43f0832 0x11ec20b83b312be 0x18d438983ff12fa)) (q (w 0x250419c863b0c3e 0xb9c28e8244826f 0x1f0a116c6a70c06 0x1dc009836f091a) (w 0xed432d805f02ea 0x11f41c083b3045a 0x1a5c0fd84170866 0x18d4389863d0bf2)))) (q (q (q (w 0x17fc31d861f0142 0x4dc22384430672 0x228401483ff0a76 0x4c18b85a88027) (w 0xa423980150a72 0x4dc223816c8027 0xffc29d88a10026 0x207c4e885b08027)) (q (w 0xe6c1f3413786f2 0x19bc0e9813703f7 0x28431e85d10d4e 0x18d4389838508f6) (w 0xffc29d863b0c3e 0xf941b8422d8026 0xc5429d4245868e 0x126c10642ed87fe))) (q (q (w 0xe043a787d30ada 0x264c35c8507078e 0x9142fe809d1016 0xce409183ff07ca) (w 0x111c34b866f1142 0xa418b85a90a92 0x83623980150a72 0x12c435c81ad13c9)) (q (w 0x31430784ef0a3a 0x83447b83eb0d8e 0x10f431a86250e26 0x16a42a484470d2e) (w 0x18f42e88539062e 0x106c23e83b30706 0x4c353866f05da 0x8b42218473002a)))))))) (q (q (q (q (q (q (q (w 0x18ec30f80290142 0x412106c3ff0a76 0xffc1a383e51286 0x19bc45083390ba2) (w 0x51c39c8966848b 0x23cc25880c5035a 0x1b1c188860f09de 0xe0403b824508ba)) (q (w 0x189431e820d084a 0x1a5c21e81230c6a 0xc5c2d48549088e 0x196c1d983830a72) (w 0xbb420d847d076a 0x28422186a70cde 0xffc29d863b0c3e 0x540148013045a))) (q (q (w 0xf1c08e407788e6 0x12741c081f50abe 0x12e436e89090346 0x1bc424980bd09aa) (w 0x1524176838300ee 0x16a4353866f0d2e 0x10f422184470672 0x11cc00a8539045a)) (q (w 0x28400983171142 0xffc29d863b0c3e 0x211c18e40778052 0xe5c48c806b056a) (w 0x1d3c1c081f709ce 0x33c36385310566 0x101c19183e90d2e 0x19bc2a481fb0c2e)))) (q (q (q (w 0x155c35385a90d06 0x228423980150a72 0x4c31e85f9062e 0x18d4389838500ee) (w 0xecc014897d082e 0x14ec31d861f08f6 0x2c315411d87fe 0x11f41db8137044e)) (q (w 0x2e2d980d30c1a 0x16c432d816f0211 0xaca084c63d0ba2 0x33c36385310e9e) (w 0x2c1c183810212 0x1a5c2a48437022e 0x155c2d486830cde 0x174418b84730a72))) (q (q (w 0x18ec30f863d0bba 0x110c21e83ff0a76 0x4743538447087e 0x11cc00a801300ee) (w 0x5b2005c0291142 0x2c009c16302b6 0x2c0b4866f0052 0x2cc49e400b8052)) (q (w 0x54512818080ef 0x42600588a108e6 0x1f2c28b82431325 0x1f6c24e89090abe) (w 0x124c29680bd0972 0x16a437883390a92 0x5429c8109144a 0xa418b88a108e6))))) (q (q (q (q (w 0x1cca005c00b0992 0xac4346810f016e 0x52433c815100c6 0x4261468a128053) (w 0x256c4dc80b7000d 0x1d6c36080630562 0x874339411d839a 0x51e1078678826f)) (q (w 0x51c14080db12c9 0x1ae43b9810881b7 0x216c06c810c8213 0x1ae43b9895f051a) (w 0x4320a3c0fb130e 0x1b3a0b6c063134a 0x3441f4418182c6 0x1a3c107867a81a3))) (q (q (w 0xce4271837683f7 0xecc106c0fb130e 0x876005847b041f 0xffc29d863b0c3e) (w 0x124003422d9142 0x1a2c329894112be 0x11d2121c4170a3a 0xa4c121820f841e)) (q (w 0x5440b0818101ae 0x187c0058473045a 0x22841ff853b0c76 0x8761ff821c8303) (w 0x18c4af87310e75 0x90e09b82931282 0x372107c417041d 0xce410683bf0bfe)))) (q (q (q (w 0x5ac03bc0770c9a 0x344107824303f6 0x2c0c0821d0292 0x18ec30f86350e26) (w 0x34645083ff0a76 0x13c40b686070f81 0x4740e6875b01f6 0x5440b08029041e)) (q (w 0x5240e6875b0246 0x90c0ac80768053 0x52408e8029041e 0x83c06d81368053) (w 0x524014815b02c6 0x187c45080d1045a 0x14ec31a863b0e26 0x1b32014c00b07fe))) (q (q (w 0x1de35b851b01ae 0x2152068c86b0a75 0x3643a780070a12 0x10cc086838101aa) (w 0x1dcc084828d084a 0x18c2a486b9028e 0xa4223800b0d2e 0xa422286fb0a3a)) (q (w 0x57c47586728053 0x23fa06ac6630d1e 0x106444840d7819e 0x11dc1c283ed0736) (w 0xed424c40d988f6 0x170c02380d9133e 0x2404f85af0b5a 0xcac4758676808f)))))) (q (q (q (q (q (w 0x1ac444b872681b3 0x275402380d90cf6 0x155c0808105013a 0x193206cc0cf039a) (w 0x1654475832f0466 0x1c741f040db860a 0x246405f843710e6 0x36c33d86b10213)) (q (w 0x55c0b3845f01aa 0x187c06c814902be 0x18ec2df85d10e26 0x19bc29d863d0c6a) (w 0xa400583ff0a3a 0xa433740d58a92 0x7342ab804681b3 0x187c31a87130016))) (q (q (w 0x18f42e881050c76 0x42206dc3ff0a76 0x1ae4341810985b6 0x16fc4ea854901b6) (w 0x18f42e88901020a 0x36406783ff0a76 0x36e00580d50a3a 0x58c33281090cc1)) (q (w 0x35428e80db02d2 0xa6014800b0a92 0x8a4170889b065d 0x5c409a811512ee) (w 0x11c343843705aa 0xfa422286910daa 0x404082809d13aa 0x16fc2e887130c3e)))) (q (q (q (w 0x14ec31e86350c76 0xf8c2ab80d9019e 0xa400581cd07fe 0x33c1ff83e881ab) (w 0x1b605f806c81b7 0x14ec31a871301b5 0x21a06dc3ff01b2 0x1c025807104d2)) (q (w 0x19f408b823300ce 0x1a1c32f82d5086e 0x10f422286910daa 0x3640af816701b6) (w 0x2c1f180d50292 0x1dac372404b8052 0x1a1c28e86bf05b6 0x2744ea80471472))) (q (q (w 0x33c480833f020a 0x1c4c30f80d902d2 0x18d431d85bf0ba2 0xa4025853b0c7a) (w 0x7341ff84730aae 0x146c33540298016 0xb643a487d2808f 0x12e298823504ea)) (q (w 0x176029805d000d 0x744301820b0169 0x1cbc31e85f90142 0x18ec30f83850c6a) (w 0x19e13e83ff0a76 0x15ac1e984951355 0x8d4025824d13fa 0x152444b86c704ea))))) (q (q (q (q (w 0xc4429887048143 0x31406586970d8e 0x14ec31a871307d2 0x364005802914a6) (w 0xa436340b587fe 0x14ec3d5863481ab 0x27f445040db87fe 0x35400586cf05a2)) (q (w 0x1dac30c410994a6 0x19c33c80bf05b6 0x11dc20b80290d92 0x42429d863b0c3e) (w 0x2c52980b507fe 0x1e843e9406781b2 0x9d415a829d05c2 0x21042d4856a822b))) (q (q (w 0x9d408a87ed0332 0x19c18b84730a72 0x11dc06d8417018a 0x42429d863b0c3e) (w 0x36400583ff016a 0x181c3bf406794a6 0x1b2436a839104ce 0x1efa050c0a10d22)) (q (w 0x1fac3c540b589c6 0x77c3f6809d0332 0x12e13a82350096 0x14ec31e85d101aa) (w 0xffc06c800b14a6 0x1c183812c81b7 0x77c3f680b10332 0x9d41c88395022a)))) (q (q (q (w 0x28406d86910d92 0xffc1f18067088a 0x294c06c80290016 0x17440254029894e) (w 0x10e2025c53b0c7a 0x12c34886f5072a 0x3541c88067088a 0x36400583ff07c6)) (q (w 0x196a014c02914a6 0xb5413d86971002 0x2c36781490d06 0x59c0ab815f02d2) (w 0xa606a80d90052 0x250419c8a2706e5 0x156a025c1a100c6 0x20cc05a4067819e))) (q (q (w 0x1b3c0cf82d1050e 0x26a436740a18996 0x2c45080d58142 0x26da06cca530052) (w 0x8ac260819306b2 0x6e402c81e9042a 0xac44538a13021a 0x16605c828d00c6)) (q (w 0x1c4c3d884a907d9 0x24043ea897c80c7 0xffc03185c70c36 0x1c4c3c84063819e) (w 0x36e1ff85c70e2a 0x274095856104a1 0x36c22289010df6 0x18c21e84470d2e))))))) (q (q (q (q (q (q (w 0xce450284a507fe 0x33c28885130992 0x67c05a82110cde 0x228437880290016) (w 0x131402781e680c7 0x13e264866f051a 0xb2411b871d0a2d 0x1bec2a4852d0be2)) (q (w 0x262c24f804f00ce 0x18c18584930342 0x2c1ff88a1033e 0x36436380290992) (w 0x284529404f94a6 0x1da031c0290016 0x229a033c00b08e6 0x146c3668681050e))) (q (q (w 0x19c25c866f02be 0x19e031804f0016 0x19c06a804b0971 0xa4264800b00c6) (w 0x19bc027801300c7 0x4e027806302d2 0x13e1e480b107b5 0x132c19c81b514a5)) (q (w 0x4c01484c90016 0x11cc02c8a5280c7 0xa403184c90016 0x1f4a02cc0d9062e) (w 0x9d447c81e30426 0xc1c15b86fa80cf 0x8bc03381990476 0x12e43378275046a)))) (q (q (q (w 0xa426480d900b2 0x2c0098063037a 0x12c0cf84b88017 0x2c3614013817a) (w 0x16d406381008053 0xc7417288ad10fa 0x17442fc815d1026 0x12e201853b0c7a)) (q (w 0x1b8202cc5b50bc5 0xc0c37540638016 0x19c03d86ba80cf 0x19ba033c5d30d9e) (w 0x1de215893d02f6 0xe0203dc8a100c6 0x174450380a18dfe 0x1ec201853b0c7a))) (q (q (w 0x17fc512856709ce 0x274118850d0672 0x2284033842b127a 0x39c138407b80c6) (w 0xacc003830d0382 0x16402540d58f6e 0x17f40e981e1018e 0x1b1c06a868302ba)) (q (w 0x17e437d86970eda 0x18f42e88a0713ba 0x164c03b84030a76 0xf2404e806700f6) (w 0x24f4283850d0a2a 0x18c21588a10462 0x1663788a250d4e 0x21b2033c44f098d))))) (q (q (q (q (w 0x144405a40778806 0x10ac35c819f0462 0x164450851d00c6 0x141c26e899680b3) (w 0x164c37d407b8a22 0x15b442f825081ab 0x188409087d281b3 0x14441e3833301b2)) (q (w 0x22f4283850d0a2a 0x16405c873f01b7 0x39e01486b70856 0x91c4e283fd0ce5) (w 0x8d429a809d056a 0xe341ef41098386 0x15bc101850d09d6 0x168416888930f0e))) (q (q (w 0x118435641158856 0xe8434341178d12 0x1ab42c98130823b 0x77437741218d3e) (w 0x1d140be4123904e 0x484065804513c6 0x52403b8101020e 0x27b43c6809d0246)) (q (w 0xa421580590016 0xa7c47841218806 0x10ac42781150a2a 0x1a242d08a4e822b) (w 0x48e0a4842b0d42 0x1e1c248854b12e9 0x5a095c42b0b42 0x21c040836f03fa)))) (q (q (q (w 0x195c1ac83c100e2 0x11409580070d1e 0x1dc01f81490246 0x2c406080bf132a) (w 0x95436c8115013a 0x100c01480590a72 0x36c42740178242 0x1b4419440718856)) (q (w 0x75c1c682730caa 0x10ac2d082d110c6 0x5c038809d0cba 0x18f431a85d10e26) (w 0x16402384030a76 0x5e01480e70d6e 0x33c2fe88c90239 0x1f4a023c403140e))) (q (q (w 0x10ac0be87430212 0x11436380d5017e 0x45c0ff815d020e 0x2fc2fc80590016) (w 0x1744014809d140e 0x178c025400b8806 0x19cc522864c8097 0x16d402587b30cf2)) (q (w 0x11402180c5018e 0x17e40f081070202 0x2744ee8a07017e 0x100c29d863d0ba2) (w 0x19cc523864c8097 0x5740b287b30cf2 0x11c00586a70096 0x1c404e80bf140e)))))) (q (q (q (q (q (w 0x14ec31e86350ba2 0x10ac02c866f0806 0x5c01480e70d6e 0x213c03d86208017) (w 0x1ea412481e4802f 0x13041dc885d12da 0x6fc029807b06ea 0x2c4060800706b2)) (q (w 0x2c00bc4dd002e 0x2e01480590d6e 0x1adc005801709a1 0x128a005c0590052) (w 0x5200bc1a7068a 0x12e452082bb0abe 0x4c2498339093a 0x56005805909aa))) (q (q (w 0x1c4ba835906d9 0x10ac42585ff0162 0x13a400a81a700c6 0xce426a849d0026) (w 0x1640058493017a 0x1041a5870a8017 0xbac34f4013819a 0xe3c06c40158d5a)) (q (w 0xf8428685151232 0x10dc05f82db10e6 0x42c02a89b68053 0x5d402487c10222) (w 0x11e17885768083 0x230c151849b10bd 0x1263f4830f0c86 0x1c92025c3c507e9)))) (q (q (q (w 0x108424440558d66 0x14143e8405988aa 0x152c1188a1e80c7 0x12fa038c3c70846) (w 0x1c4243407784ca 0x55432740718846 0x54c32b407b82ca 0x1c203dc07b0d1e)) (q (w 0xd3c1fa407188a2 0x31e22b80948103 0x21da040c4570101 0x140c43340d588ae) (w 0x414004810081b3 0x6c41a584ae8013 0x124c26984bc81b7 0x221418c40e78a4e))) (q (q (w 0x42615e881a820f 0x3c208ac4d30941 0x59425d40f1811a 0xa1c3e28252822f) (w 0x48609286a2823b 0x1d52091c2eb0ae9 0x4b62d1812b852a 0x1fda098c42d07c1)) (q (w 0x86428041358b22 0x233209bc4c3097a 0x1a4099414789b2 0x54e26f87d08267) (w 0x51a0aac42d07b1 0x115c49341478a4e 0x5b6228892682d7 0xdb40b8c99b0fa1))))) (q (q (q (q (w 0x2de05b83dc82f7 0x175a05cc0b90499 0xd743c6417d809a 0xe3c468853e8303) (w 0xf8439485070a1a 0x24c4092419387b6 0x68600e8a4a8333 0x6c648883391225)) (q (w 0xf720dac4010441 0x761e2801d0032 0x7da00cc01910a5 0x13cc1fd84090752) (w 0xfd20dcc533078a 0x6f629984bd075a 0x6fe1d583ad07ed 0x20620e0ca111199))) (q (q (w 0x1d820e8c53306b6 0xf2446a41d7878a 0x78e43e82e683bf 0x4520f2c45112ad) (w 0xcec05b41158926 0x79e21383da816f 0xd82098c0b30261 0x16e001805b073e)) (q (w 0x21620fdc8af0df1 0x238408883db0022 0x460c1842d0262 0x263a088c4df129d) (w 0xfea098c9790c36 0x12cc2328183918a 0x3ae07583c51266 0x15da0fec09d01fd)))) (q (w 0x104428b41ff8c7e 0x246046809107f2 0x10340dc80970a2d 0xf1404883db07ba) (w 0x48c4930a66 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1918587496001439842308),(4,10330573015638421454853),(5,16979533911),(8,1013411081765462164),(9,255044061096568073097423560711),(10,9371765736939972976680),(11,1062975421308903557),(12,5132024103121443017769539025019029),(13,108312298430598),(14,14429757573),(17,76473081297118850762317849),(20,139103523217565),(29,1108003719927357575),(30,59847953106111429574983815),(32,101165741318289),(35,1720444882952609847),(36,77380661434361466324443317),(37,135254830145734),(39,14765432979),(42,138555176722585),(44,1013430326641557663),(45,567041223198826934165619024005),(46,11342594185),(49,9298271529816292950212),(51,572005537026596895),(54,869294245227520157),(55,828761847977156741),(56,1153060607929049303),(59,609138438975003871658649247895),(61,864777999537676313),(62,131401304367238),(64,1108009217821393103),(65,4422080338314117699579800034803847),(69,28412155085388391460806675),(71,314466089676631053209595994134),(72,8523427206779433541764),(74,1153045214564942031),(77,136903627546783),(80,9445746396616359247902),(81,232759326963655190722723913750),(83,125908846583860),(90,125909249368228),(91,14094114949),(92,846777897163571353),(93,6936804533563372576901),(94,15504023716),(97,6641530511650326749316),(99,1153045214430683343),(104,194071923327064),(105,4575211414528572620828),(106,1153045214095073440),(107,693273021577825671729526317081),(108,138003139313814),(109,31435871735624142365597703),(110,119860794851473),(115,1121527164602982598),(116,1108003719927292039),(117,1139545960084856991),(118,118210789040263),(120,7895918115861831000198),(121,963870386419859607),(123,1121500773102297223),(126,477902286077393014560904175761),(129,139104932913345),(131,4685896368825488080928),(132,4685909879623765975069),(136,136904567292102),(138,1121523316177797284),(139,11806208974137992618001),(140,9224371956933029240979),(142,869294245563146388),(144,68916667739741308687400985),(145,1720444884026400823),(146,8412530502476195242009),(147,708130115659372115451963482134),(148,11806335077677747380245),(149,140754200043689),(150,136904298733737),(152,29319845718411576177057817),(153,56825896815999337094086801),(154,1148557009912398039),(155,76775866388575340004491462),(156,9445872502354197823694),(157,140754468741268),(163,75264155684695099590377606),(169,9298280535366078922948),(170,123709152592029),(181,9076811512392852299911),(182,9076811514592211124359),(184,9298203974172413665476),(185,1153045214564942029),(189,9298203974172413575364),(190,7674566198024459092103),(192,1153060609539711124),(193,9076779987195460681878),(201,1153060609539670164),(204,64986441192227077934620697),(206,11437553339481809412137),(208,14765301893),(216,8560320673483221794948),(217,124826276785102732720005145),(218,84628386433217747979804692),(221,1031430429688012936),(222,70126220951342273326080198),(223,131406069620886),(224,609136625549358428175966994583),(231,2576123542324171682469133957726216),(232,1040455223410835663),(233,84628054184646193965113349),(234,2109588490735310590562870363340808),(235,15101255885),(237,711654512695975969),(238,1153045214430617760),(239,13154820243),(240,11806488200064071442464),(241,6490532021997884431945185305468934),(242,1108009218089869462),(243,120410617389204),(245,8560118009301034107025),(246,1144052860663341242),(251,125908712800453),(253,136904298659964),(254,10330847735215691055112),(255,572008833883758614),(256,828761849185280148),(274,122060220211335),(276,106115355779241),(280,15369732306),(288,2031669),(293,8449455565305607004329),(295,127008694296791),(299,19647332212727234408218646),(300,29319845722928920371060767),(304,9187550532977523703905),(308,14631444625),(311,13023797650400015990804),(322,9187302795410767290504),(336,11806208965891655467037),(337,1148557009912176828),(338,9445872513898734149806),(341,5152281742740121736583994464714894),(343,1108009767241474203),(353,11437553330685045162015),(354,140754200043703),(355,103915996954781),(357,139104932913377),(358,114362498031749),(361,9445872513349582594236),(363,9482747975546707083364),(366,194072325898302),(367,136904567087257),(369,84628054391816724827807751),(371,122113313990048935858929693),(378,106115691372716),(379,26599578057754881734942740),(380,140200686117036),(382,139105066926284),(383,126455112474729),(388,140200551833772),(402,70126147137333933349601433),(408,16980353230),(411,127557107327109),(414,127008962322565),(430,9445872513349582594196),(434,936857587298787463),(447,9445872504553489531099),(450,12986944728738331992096),(451,131406270963909),(454,1153060606586691772),(462,115465402853035462605004832),(471,591805161882311353947127013526),(478,39549238965584192134316546891953938440),(503,124524045330201274516955168),(507,122060220711062),(521,1044949476047986823),(535,9445872500153832145056),(548,123709488013469),(553,140202833862860),(557,123709487833223),(558,257522661258232982507327135769),(566,7895918079571503816727),(601,135254830145686),(604,1139537711398584407),(608,1071984270166769830),(624,136904567087273),(672,1121523315573915796),(680,140204578291884),(682,38387453493361539474456608),(702,9482775003198496850098),(706,9445881522749001547998),(707,9445881522749001294014),(710,1121500773102297238),(715,140204444549345),(716,140204444229816),(717,141304358510688),(727,218254266122244),(728,84628386437713650757320721),(731,7748447747163028619411),(732,3514711),(734,217897094172621145327458762760),(735,3547447),(736,1121531562716225717),(738,120960373399709),(740,92368640942129),(741,3449113),(742,240188780625111979652970348552),(743,3514649),(744,3547417),(746,3547423),(747,62870046294216368882516103),(748,139654017458350),(749,106390084249006641569308697),(752,217707194990636),(754,4095636594410358423596),(755,217895582757038166813528195080),(756,11474311713594637156384),(757,3137847),(758,950360688592978068),(764,3547457),(767,16980336836),(768,15237474523478155927583),(769,222657145061452),(770,217709342736460),(772,77078356084364336810074272),(777,14765711556),(778,2810167),(783,3514721),(787,126459139006566),(788,1396151622303997977),(789,84628386437713650757304337),(790,1396163717603188767),(792,136904701681848),(793,8560329705973257527462),(796,26598766387497142648471569),(802,38387453479834795660148768),(834,693275741697957409080779939857),(842,84628054292732034997731336),(844,1860034479222349855),(853,9297915671219567656989),(855,1121498015665127448),(857,2064437),(862,1121531562716209305),(865,125359358943328),(886,16913301625),(897,11806208974138932191261),(899,1720444882482815007),(900,10268852361),(902,3579060201952221798408),(904,140202162667727),(905,3383639),(906,3383607),(907,1265545583842869270),(908,154485544902678),(909,1720444883153903647),(914,136901614051380),(917,9445872513899271258316),(919,3383679),(921,87421443301508),(922,123709488226454),(923,14094344325),(927,120960373399705),(928,140754199969918),(930,1148557007965921461),(931,9298203974172413624453),(933,16711999672),(936,140204713124072),(938,140754199969961),(940,1062975421309026473),(942,240188780772721979183956623392),(943,127008023134358),(944,15101214925),(946,122060220391559),(947,1720444882952658999),(951,1112492474403037332),(952,14765629588),(953,10268876852),(955,1153058408234393753),(956,140754199961781),(957,846777897163399315),(958,103366442524819),(960,136905707946153),(961,118210855846020),(962,9408654724793481027741),(964,120960708944025),(970,14832746653),(971,9187519004480523124904),(973,118209782145156),(974,13758603411),(977,1148557009912398008),(979,140204712927420),(982,29319919527920164950769686),(984,227052842434582),(985,12147925126),(986,9076816019291618558130),(988,1126035161940942995),(989,13758603412),(990,86321663197318),(991,127558718603428),(992,10268876934),(994,106115557138606),(995,828750302635278481),(996,4685765761687045324832),(997,14161658060),(1000,9298203974172413624516),(1001,139100905971886),(1003,1121496924677243028),(1005,1139538264443338957),(1006,1044949475913769093),(1007,9335160511064878760114),(1008,240188780772721979184090939424),(1009,140754200363239),(1010,9408961004756541432034),(1015,9408965512754617892927),(1016,14430011540),(1017,141304358969468),(1018,141303955308668),(1019,140754200363223),(1020,136904701313193),(1021,93695551328666361425813529),(1022,864776896871931929),(1026,11437373174605322436639),(1028,1950163645703176214),(1030,139644487065687),(1031,1720444882482896927),(1032,77380587629359778128920757),(1034,1121523316177813670),(1035,1121520016703365304),(1038,118210789040275),(1039,405368501919383568),(1040,74356280539203979342659716),(1041,139654017376430),(1042,8781695141208258961583),(1044,140202431144134),(1047,9076843046387410083975),(1048,115461875736729),(1050,9335097462319832473769),(1051,1013430327111630998),(1052,100066162040855),(1053,106115020169369),(1057,8523251547150365401238),(1058,1044962121102721159),(1059,79169199677481),(1060,8781650092015765151889),(1062,101167217836179),(1067,9224493560170953719986),(1072,77380587620352029118365877),(1074,1720444883154198590),(1079,869298094457921700),(1081,139102315258013),(1082,936862535100989575),(1084,16980263117),(1085,120960373399685),(1086,1823973793681547270),(1087,7674638256169058181253),(1088,7932969250889076744342),(1091,15503966423),(1093,1153045213557817503),(1095,36573843362444225194131464),(1102,1071984270166999255),(1103,108312969494662),(1104,1867897),(1105,118209782390935),(1106,99515802730630),(1108,9298167939327006572692),(1109,127556637040649),(1111,139104932864184),(1112,118211594346631),(1113,136354743689336),(1114,227053312335894),(1116,140204444491960),(1117,14094540948),(1119,2031844),(1120,11474018942780788867080),(1122,119861197504711),(1123,9482774999350541738150),(1124,1860056469454905366),(1125,14429888645),(1127,8560298169780749336712),(1129,255035295425001063863829135382),(1131,1139547611432755384),(1133,136905708314808),(1134,6789122482486937452679),(1135,828746454007996425),(1136,828750302635262087),(1137,68915560935102388437680260),(1138,1121526065091354820),(1139,135254360244374),(1140,9187519006128649724039),(1142,1121527164602982497),(1149,14765670533),(1150,7268863942938726662278),(1152,84628386437726844896854036),(1155,14765236357),(1156,1148545463832297679),(1158,1013430876867518624),(1160,15369650324),(1163,1044962121572974728),(1166,1108003719927685270),(1167,9187347846801680384148),(1168,139102650605716),(1169,17181909223),(1170,140754200355045),(1171,1108007568553951367),(1172,130307430326444),(1173,38387453493357689371549721),(1175,139103590686930),(1176,15369691284),(1177,16980304077),(1178,1153060607593439420),(1179,118211392823431),(1180,1724914395572043808),(1181,15369732311),(1182,15369732244),(1184,15369183379),(1186,9445746396615486775456),(1190,9187519006129790566568),(1192,11806353092076257116189),(1194,17114521807),(1195,1108007568822427798),(1196,828750302635278471),(1199,14765203589),(1200,136904768413849),(1207,71335183677961894102401192),(1209,99516138307731),(1210,15101280465),(1217,15235555533),(1221,9335097462319832539309),(1222,76776087826061569155399864),(1228,1067480668794552456),(1230,8560329705974398263431),(1232,103367843486942513972305945),(1235,1153058409375244441),(1238,12617996333166656430099),(1239,120960373399686),(1240,7932928713543084351635),(1241,140754200355000),(1243,716156463525970052),(1245,136904567349432),(1246,140754200338616),(1247,1860034478551121945),(1248,136904701288601),(1252,38387195238940657437827097),(1253,4685896380920317272089),(1255,19647184611749197334495236),(1257,11437445230550092947478),(1259,1819524072808636460),(1260,1396207697866973206),(1261,108864805150729),(1268,74357498236005667501957255),(1272,1044961022799421573),(1273,88521356869660),(1277,1148554809681158351),(1279,9445872513898734067886),(1281,8560325195776425787526),(1286,810742502202318983),(1287,140754200477925),(1291,140754198904856),(1297,9408884439714383716527),(1299,127006948868228),(1303,28413003779731519931858964),(1304,28413003779731519931842579),(1305,1867829),(1306,1867956),(1307,1139547611433074913),(1309,9445872501804106473676),(1310,626472924587516475052981125288),(1313,16979828883),(1316,1139547611432755383),(1318,1044961022799741061)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2727590,get4 s2727590 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2727590 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11f204bc26f08f9 0x14a402540d181a2 0xce428881528097 0xba44e941539222) (w 0x112c17785788373 0xce4462836c8417 0x135c4ce420d9266 0x394136420f8926)) (q (w 0x1052108c537047a 0x161200dc3d90036 0x15242c482a50436 0x87610d85008427) (w 0x88624984d71069 0x5f2115c72f0739 0x2c37c417d877e 0x8be1e787b4845b))) (q (q (w 0x8d412682650b6d 0x209410d82708477 0x13b210dc5350386 0x90e250849f071e) (w 0x15443198823097d 0x124c11a83c90a2e 0x9160f881f30a6a 0x23442182490485)) (q (w 0xaa415682450476 0xf2428b82af0a9a 0x8d4249853503e2 0x81405882508477) (w 0x70c0fa81a3093e 0x70e11d82350926 0x9c428b85830439 0xeac11a808d0126)))) (q (q (q (w 0x124c0e184bf0c66 0x81412840938a6a 0xbf2102c1a3093e 0x7b44d7421d8fb6) (w 0x86c04c8517043a 0x24c10281f51446 0x70c31984bf0756 0x124c29a80050476)) (q (w 0x27c40034093846a 0x14d425f81c70133 0x12820e1c0930926 0x145c0d1820507aa) (w 0x9c441185830612 0x71c31980390436 0x24c11a84930132 0x27a2049c1c30a6a))) (q (q (w 0x1f7a0e1c53506be 0x135404941c78796 0x1b3c08b865a8127 0x68c43741178d4e) (w 0x19120d1c2f50f8a 0x16c0d441ed889e 0x74c17185ae80b7 0x86e2958a48840b)) (q (w 0x5ca10ec28b102d 0x16741ae41738852 0x90e2ce82d28477 0x6020b6c3cb02d9) (w 0xbec0d141818b3a 0x916212837e8347 0x6f2024c5910091 0x100434241bd86b6))))) (q (q (q (q (w 0x6ce20081b284a7 0x99e2cd82f90b11 0x9b6294828f0f01 0x554137c36b0921) (w 0x5562d18187085a 0x1f420c3c26f07b1 0x9be24983e10726 0x48a0bec06b02f9)) (q (w 0x9c60ae82eb1272 0x7b2139c28f0ff1 0xa442a141ed85de 0x5940ea42758d72) (w 0x108411841d5808a 0x188c115427b878e 0x162213ec5c70ba2 0x169a140c54f08ce))) (q (q (w 0x2384003428d8a4a 0x46c08988a88523 0x256208dc3c90b6e 0x67c0f5429381be) (w 0x6260c487c6833f 0x272a0f5c3590825 0xd041f0429d888a 0x17dc30f822a853f)) (q (w 0xe2c02d422b8be6 0x23943e8817b0406 0x32c1f6405b822a 0xa9600586ec8197) (w 0x5ae0b6816b0701 0xf620b6c40300cd 0x662154c429128a 0x40404e819987c6)))) (q (q (q (w 0x1eec3e583da855b 0xa5c2cc42af817e 0xa5c4de8a328563 0xad602888dc8567) (w 0xacc15bc59f0d65 0xaee15a89b68567 0x24c4470894101f1 0xaec28f87730dd2)) (q (w 0x3e614b86b900de 0xb442cf881110c1 0x3e408742bb91ae 0x1ae415d86f900a2) (w 0x42a087c2970566 0x43c00380a901f2 0x1ae415d86f900de 0x96a07cc2970566))) (q (q (w 0x1c6c32585bf05e6 0x96e28f86e8821f 0x43c41c86db1376 0x62c0bb86e10d2e) (w 0x1ae415d86f901f2 0x1bec14b86c70566 0xb7c12d40f98562 0x3e607c821b0df2)) (q (w 0x151437c84df04b5 0x43e295828b0436 0x9b44dd81250d4d 0x3f448f426d87c6) (w 0x176c34180bf059e 0x171c30d82530cb6 0x100414581af137e 0x26fc25589a081fb)))))) (q (q (q (q (q (w 0x176c2aa861b0e26 0x1b4341815f083a 0xb8434b80fd0d4e 0x100406781ff00ce) (w 0x1bc413686db088a 0x1be42cc86fb0e96 0x2302036c28b0576 0x1a5c01f82c30296)) (q (w 0x123c1d4888b06de 0x108404e89750702 0x61c471868307ae 0x6bc0aa87370552) (w 0x151c2838509019e 0x150c4de86db0d4e 0x1b8410e812d0b46 0x166437886fb00da))) (q (q (w 0x43c33786c70e96 0x3f607c86b90516 0x283c37c8507125d 0x52e29186e90a42) (w 0x3f20aac9230de1 0x28ca0c3c5a30296 0xa5e29481ff941e 0x24443df801902f5)) (q (w 0x1bec4d083470672 0x283c28285070a4a 0x148c2dc86e909be 0x8fc0d7825d0bde) (w 0x55400cc0cf0d4e 0xa5c36d82c50d8e 0xadc370812b0cde 0x3f607e80f9030e)))) (q (q (q (w 0x1b82095c4450f59 0x19ba096c12d00da 0x7f4471406d80da 0x1fec2f787370b9e) (w 0x141c28482f3008a 0x1d0434b865b0de2 0x6344de89b30a86 0x1b437085a302fe)) (q (w 0x524067812d0d4e 0xa2c07c866f01fa 0x87413686e080db 0x3e4337806d0db6) (w 0x43c363406d8516 0x86c359406d80da 0x1d52087c06d0d72 0x1b82096c295056e))) (q (q (w 0x8c37888af0032 0x1acc35c866f0b3e 0x1ae408786c7025a 0x1bc200cc0f900da) (w 0x97437c81af0046 0x35c2e387150a42 0x8e33780cf0d72 0x94c2e3860102a9)) (q (w 0x27cc0c286970cb6 0x1b8420080230d06 0xc5c00c83270296 0x1b1c09686a70292) (w 0x19bc03686b9021e 0x283a00cc0fd01f2 0x28cc29489bb064e 0x1b435c80190db6))))) (q (q (q (q (w 0x114447401981fa 0x24cc06383808047 0x1162d080710856 0xe02036c00b0db5) (w 0x1c603880d5085e 0x153c23181190f05 0x3562318380818f 0x35206bc0190481)) (q (w 0x24cc1e284b30e22 0x10a43b840d58a5e 0x26c4149800681fb 0x2134148410f80de) (w 0x62c03787731076 0x1be208cc6b90512 0x2e005812d8a32 0x4b416885a100e1))) (q (q (w 0x2c36d40718d72 0x1bdc06b80710297 0x27451740718032 0xccc0b983e1087a) (w 0xc7c10041558852 0x254133858907a6 0x166c0aa84530702 0x1b6c20180670df6)) (q (w 0x143428a83c5078e 0x3240a484730a0e 0x4b2033c17f0d2e 0x1d1437640958856) (w 0x4b204ac0950462 0x1bec0b686db008a 0x5fc34b8067012a 0x1c408c866f0d72)))) (q (q (q (w 0x11600c86f701ae 0x64033c14b0ded 0xa240bb810e80e3 0xe0449986f8812b) (w 0x1d9423584650a32 0x46635c88cb000e 0x1df407182d10235 0x1c435c81190162)) (q (w 0x11400c86f701ae 0x223c4ed80d08233 0x2f40af835705fe 0x92420b8683000e) (w 0x24ec04e80bf0162 0x49446581990672 0xf8c08c82870d4e 0x1ae404a866f080a))) (q (q (w 0x114370807101ae 0x43a04ac0190dee 0x23f43f840d18512 0x1bdc49888a0821f) (w 0x1be430486fa8233 0x146c28c82f30dd2 0x27408c411b8e32 0x324202811b0202)) (q (w 0x1b840ac80d10cde 0x124c0e041198dee 0x1bec06a853306aa 0xbcc37c84c905fe) (w 0x95438c85190a76 0x173c31d80c9080a 0x1a9c09285b101ab 0x10141f18119050e))))))) (q (q (q (q (q (q (w 0x19bc06486e10dee 0x274498411981a2 0x55c06484050202 0x1a5c03880d10cde) (w 0x1bdc02286e1012a 0x35406b86b90032 0x1a5c03880d10cde 0x1bdc02286e1012a)) (q (w 0x34606b86b90032 0xa1c11984e3033d 0x1a5c08c865b01a2 0x1ae40228071012a) (w 0x1bdc450801901ae 0x6ec45040d18032 0x1ae400c86f700c2 0x2fc08e406181ae))) (q (q (w 0x17400381e9036e 0x64416780bb0ef6 0x19ba02ec28701f6 0x254022805d1076) (w 0x18406b86b901a2 0x17427188a080bb 0x228202ec0190dee 0x17419082290496)) (q (w 0x1ae400c86f7050e 0xab202ec0d101ae 0x494064840501aa 0x1bdc0a483e30d4e) (w 0x19bc3b9893080c3 0x228435c86e100c2 0x25434b80d100ba 0x1bdc06b804500e2)))) (q (q (q (w 0x228c44040458032 0x228437b814b0346 0x1b1c00c86f70d72 0x6437b851d008a) (w 0xd3c22b83b0808b 0x20740f288c480bb 0x1a030c53701ca 0xe14069400d801a)) (q (w 0x25629b80ea80e3 0xce4124826f11c9 0x2ee31884d3017a 0x1d1c1a2839311c9) (w 0x3462698493149a 0x1ee40038a2711d1 0x9842bd852701a2 0x24942d384d30926))) (q (q (w 0x25ba068c31708e6 0x293400340d389da 0x25bc2ac855f0f72 0xf140de850103de) (w 0x24c27087f70386 0x356293849309a6 0x24c06884b90db5 0x35c09a80d481af)) (q (w 0x134c249826112c2 0x215a068c6c701a2 0x70c44f823d079a 0x1b3a06ac4d30926) (w 0x9fc31840d181a2 0x6a2068c0d10d8e 0x239408a8203003a 0x7bc069401d8126))))) (q (q (q (q (w 0xe042be81c71046 0x99440a835b07e2 0x149c492863104c6 0x1dc04984d30926) (w 0x149c3cd83430c62 0x1de00e84d30926 0x35e24984d31139 0x7bc06c857b1045)) (q (w 0x124c24f896f01aa 0x356492809309a6 0x34c09b81ef1045 0xe3c370859d0b2e) (w 0x35c49281bf01aa 0x124c293801d00ee 0x1b1c068809309a6 0x124c4cc87d0803b))) (q (q (w 0x80c0d4800f09a6 0x3e08a809311ca 0x1de25c859d0dad 0x249403b8339001d) (w 0x7404984d312c2 0x215a007c6c701a2 0x3a00ec5530816 0x812007c6c709c2)) (q (w 0x14440e04093935a 0xd6c22b81d107ee 0x34e29186b881a3 0x3c51a82790e95) (w 0x114367400f8d8e 0x35e09286b881ab 0xa1206cc5110ebd 0x1f7202fc05f02ea)))) (q (q (q (w 0x3ae0f580070676 0x1b32080c51f0d89 0x17641ba41158a3e 0x20540a38219005e) (w 0x466249800f04aa 0x15e02b804d000d 0x257c1f080c10535 0xe043ca829e8237)) (q (w 0x4b61c38374823b 0x4d63a582990cdd 0x167413a89251465 0x19bc37086b30a4e) (w 0x5564e086b88297 0x1ae20a5c66f0296 0x1af402d410f821e 0xce4249852709b2))) (q (q (w 0x64367405b93f6 0x5661e381e682af 0x148435c85570175 0x5520b6c51f0cd6) (w 0x21120aac16d0a42 0x3144ec416d905e 0x1e5a0b9c3fb0982 0x366007825501b2)) (q (w 0x3c12a894d0dd1 0x1d4402d4175826a 0x248a02dc4d3026a 0x5540ba805b05ae) (w 0x741c0405b8ae2 0x27fc0fa82a3046e 0x13dc14d898b0fa6 0x27ec2a485910f46)))))) (q (q (q (q (q (w 0x19c424984d311da 0x3c12a805b0cd6 0x55c18b814b026a 0x1f6c2d3401d82aa) (w 0x249408c83ab0702 0x11cc09a849311da 0x13640ab83170296 0x1f4200ec01d0dd2)) (q (w 0x1af41be8339147a 0x7433781350a4e 0x7637484d30926 0x34a02dc5910425) (w 0x149c26c866f0d7a 0xc4c0a1401d803a 0xb1c099407580ea 0x2b408980750f0a))) (q (q (w 0x136408c80e680eb 0x3444c18380815b 0x9542938797049e 0x11b2068c4d9001e) (w 0x174407f80d3819e 0x130427785730c96 0x16401f802f00f6 0xd640f5838106ea)) (q (w 0x13c1ed8007013a 0x10f423f84810906 0x95a02cc7370ec2 0x1b3c073c2eb0b92) (w 0xdd41e0807b01a6 0x140426081ad005e 0xd64002811f03e6 0xdd424282aa80f7)))) (q (q (q (w 0xdc01781c5006a 0xb0408b403586b2 0x48c32585f90d06 0x1b3a01bc3c10d9e) (w 0x34e2e3872f0246 0x44e07f80cf0db5 0xdd40a4803f01a6 0x130427780370912)) (q (w 0x27405f807b006a 0x108428583db082a 0x9541ac8381026e 0x9cc06880590ec2) (w 0xb2c37c85970df6 0x248c29385450516 0x3c00e86b909b2 0x13c2108380806b))) (q (q (w 0x1cdc3b08035000e 0x1e40e440358d72 0x9c201bc4c10762 0x16636786830582) (w 0x11fc216803709de 0x9540038065009e 0x9cc00e80fb001e 0x149c2a2828b1246)) (q (w 0x165c37d82cb0df2 0xd4426c83b906ea 0x13bc2168058806f 0x2740a4811280b3) (w 0x34c02c83db0912 0xbc26084ef075a 0xd441ba803f006e 0x7439b80350772))))) (q (q (q (q (w 0x1be429385450516 0x13642cb86fb0596 0x1ae413980d1001e 0x5b44528540806b) (w 0xf2428884d90a4e 0x10a41a88380806f 0x25d40b68037028e 0x149c01a8511078e)) (q (w 0x1ae4139800f04aa 0x1c3434b403589b2 0x1f40a286e10db6 0x1f9401f85810afe) (w 0xe242d3819506ee 0x4741c08433066e 0x51c07a834706a2 0x3ec0078255000e))) (q (q (w 0xa2c4918273003a 0x144429384d90a8a 0xf4c1e483c5078e 0x20bc1b9403787a2) (w 0xf4401b805986b2 0xde29384d90a22 0x1942032c7b307b9 0x87c03f8087108e)) (q (w 0x17cc30d831b08fa 0x4f409f88b5077a 0x23c37d858f05c2 0x7400785270802) (w 0x13641398121018a 0x95400e80fb01e6 0x743fe86cf001e 0x149c26c85450516)))) (q (q (q (w 0x1be428f86de80f3 0x103c25a897300f2 0x10942138409081a 0x1c11c8381045e) (w 0xccc19c836306ce 0xd441aa835900ca 0x1cdc20b8527068e 0x147c37c4065806e)) (q (w 0x179203dc42500f3 0x824105804703f2 0x72432582570f92 0x1bec26085bf035a) (w 0xe6438883ad02e6 0x1024344838105d2 0x221c06280e3087a 0x1a84351816901b2))) (q (q (w 0x3c12a84a7024a 0x15141458273003a 0xccc002852709b2 0x1fd2023c1df0672) (w 0x10040b4812b04b6 0x1f6007801d019e 0x187c08288ab08f9 0x1fe2fa85f70b96)) (q (w 0xce420b807d1245 0xa2c367407d83be 0x23e29384d90a8a 0x6cc1f7407d80fa) (w 0x1f402340d18802 0x11e03280370dc2 0x11f42c788090c45 0xbc1ba83b3074a)))))))) (q (q (q (q (q (q (q (w 0x13d428584c1035a 0xecc2f4407d9212 0xbc170837504be 0x34e260858f035a) (w 0x5b41d985e904b9 0x1a5a071c1ad096e 0x41401f88cf007a 0x1a5a01ec6230ba2)) (q (w 0xdd40ca802b0282 0xf423e83b303d6 0x34c07186cf04b2 0x109c204840d081e) (w 0x1f407d88bb0702 0x33c20080d10df6 0x3c26c8417003a 0x1341e1403d8a4e))) (q (q (w 0x34e1b683730712 0x240435381e30d05 0xecc23e86230ba2 0x109c01683750d9e) (w 0xccc1eb8381007a 0x1c010807d01a6 0x1004068807f0df6 0x9cc00e800f019e)) (q (w 0x1cdc20b85450516 0x13642938065006e 0x8635c8035008e 0x494351803b118d) (w 0x742c880070176 0x149c26c892304e6 0x4b448b403d8e6e 0xec01684090982)))) (q (q (q (w 0x1a8c00380d9110e 0x7401e80ad024a 0x1364293873704e6 0xe041dd81ea80fb) (w 0x2fc0ac84350cae 0x5a43fe8167000e 0xa2c00e807d0042 0x1cdc29384d90a8a)) (q (w 0xd40238065006e 0x37407540218d72 0x196405f8159086a 0x1f60ae81650cfe) (w 0x39c12b87ef0df5 0x1b5c28581ad019e 0x221c42384bd0982 0xe041d283bb074e))) (q (q (w 0x7400785270712 0xeba03fc6a509b2 0x7b421b8693032a 0x13bc27a86fb0b4e) (w 0x89c06c84c10dae 0x1964016802f0702 0xdb40f583750666 0x3ec007825500fe)) (q (w 0x1a9436584d9003a 0x1ec05d86de80ff 0x1c03e807f084a 0x19402380210d96) (w 0x9cc00e80370e6e 0x13642a2828b1246 0x8601a86b90a4e 0x150201bc33b0235))))) (q (q (q (q (w 0x2fc15786570776 0x740b487fd02ce 0x149c26c85450516 0x1a0c20e87f4808f) (w 0x17440d9862308fa 0x27405f89010b8e 0x74200800f019e 0xf1c1c384bc80cb)) (q (w 0x1ee1ed83e10a22 0x19600e80650249 0x1bec23e85910d55 0x171c2e881b30c46) (w 0x740078401036a 0x192c2ea812680fb 0x17cc2bc84790e06 0x5446484ef05ba))) (q (q (w 0x10f434484c10df6 0x3a401d803d018a 0x1a8c1e280d9110e 0x2f4032867500fa) (w 0x1ec04e8249017e 0x3c12a83b3011e 0x13c2a2892304e6 0x5626c8527008e)) (q (w 0x16f433982c10d35 0x160434c8847028a 0x1bec2e385910afe 0x33c200892b01fe) (w 0x7400786a7024a 0x65436784ef04e6 0xbc04e80bf0982 0x150401f802d0056)))) (q (q (q (w 0x5408881eb06ea 0xa2c491801d01f6 0x11c29384d90a8a 0xdc02780070dc2) (w 0x149c26c85450516 0x289c007825504e6 0xd4010804f006e 0x149c26c85450516)) (q (w 0x1ae4139800f04aa 0x3040d085ec802b 0x32434a402190f6 0x10fc20c87ac805f) (w 0x76450681c8806b 0x9541d584f9102a 0xde00a823f001e 0x1f8c2a184db0535))) (q (q (w 0x3ec00782550a4e 0xee00a823f003a 0x7da01ec5230029 0xcf430980070122) (w 0x6f414d8331041e 0xf1424984d30c62 0xec2ce80770dbe 0x7407d800f04aa)) (q (w 0xee0818015047e 0x1f6c01b85ff0701 0x134c24980bd0672 0x23b414d82210c62) (w 0xec08186e90c62 0x7407d800f04aa 0x3e01e8015047e 0x3c37c85210029)))))) (q (q (q (q (q (w 0x5614786b8801f 0x7611888790e55 0x1c1c32585bf0c59 0xc0d840378d2e) (w 0x141c38486bd1406 0xce426f800f07ba 0x6c1ed40039282 0x20201dc54b084a)) (q (w 0x28ea01ec529078a 0xc9201fc42506fa 0x112435c40478672 0x1de05f86b880cb) (w 0x1ae203dc58d0d71 0x93435c407d8472 0x20613c86b880ff 0x1ae2047c2510d71))) (q (q (w 0x2c435c40918152 0x2b612386b88153 0x1ae2058c0c10d71 0x8d435c40bb84ee) (w 0x2fe0d386b8817b 0x6a2060c23f0535 0x1cfc35c40c9847e 0x34e3eb86b881a3)) (q (w 0x1ae206cc8310d71 0x21cc35c40dd8402 0x39e3d986b881c7 0x1ae2074c0f70d71) (w 0x26c35c406f80de 0x3ae3bb86b88137 0x1ae2079c8cb0d71 0x26bc35c40f58f12)))) (q (q (q (w 0x3fe3c286b881ef 0x1ae2081c76f0d71 0x5c35c4105934e 0x12602486b8802f) (w 0x30a088c7790d71 0xa435c40c3847e 0x2e605c86b88053 0x1ae2027c04f0d71)) (q (w 0x26435c411383be 0x45e2f686b88133 0x1ae208cc5c10d71 0x8435c407580ea) (w 0x46e2e286b88043 0x1be2023c23f008d 0x164c09d411d8302 0x1bda08ec11d0dfa))) (q (q (w 0x3f408e855702a6 0x244207ec11d04b6 0xc407380990a22 0x266089836d06ee) (w 0x24a08ec1af0f91 0x17cc2fa87130b96 0x254415089d68127 0x58c30186050126)) (q (w 0x106c20c8401088a 0x16bc43e8a308127 0xb944eb85e105c6 0x254415081e103a6) (w 0x58c049822b04fa 0x28c2049c401088a 0x75c030409f813e 0x48629086fc80c3))))) (q (q (q (q (w 0x48e00383c511f5 0x18603083c51162 0x1bca092c24f0de1 0xf1401e81d10c4e) (w 0x4941c041279276 0x4961e28761024e 0xe02093c36511cd 0x23ec06187350036)) (q (w 0x6e0eb83c50a06 0x5ac07781e50305 0x1cd441b83808187 0xf040c740ef86ae) (w 0x1142d284870916 0x7c415389290ada 0x1140c7411f823e 0x13f40f782150106))) (q (q (w 0xe044ba890d00ba 0xb4019811f082a 0xf6400380ef07e6 0x140c294852f11f6) (w 0x18449d83c50186 0xce0eb8125094e 0xe04228801b12ad 0x14027808d0e6a)) (q (w 0x116c091401b83ae 0x3ba00dc01b0066 0x257c055800701be 0x14a4120403383ae) (w 0x13e019801b00ca 0x2bc027816b000d 0xf14019801b120e 0x6e1e283db03ae)))) (q (q (q (w 0x1bf404689311165 0xe0401e87350856 0x1bb400d84290842 0x1cd404689310856) (w 0x6c21484210702 0x13e37686f68067 0x24441b782250019 0x115c02783c50672)) (q (w 0xe044ba88c5007a 0x6c21484210856 0x1594276400d8066 0x128c103801e8037) (w 0x137c120401f834a 0x2504384833906ee 0x5c00d808e8067 0x24f400f8033017e))) (q (q (w 0xdec1a987c1000e 0x1c241b785110a2a 0x1bda00bc3391282 0x29c21986f90a32) (w 0x5c1e3838109be 0x2504384833906ee 0xce41bb84df0482 0x10ea00bc9410e12)) (q (w 0x137c37b401b8712 0x25d400d8047003f 0x13b2019c3c7002e 0x2d43ac819b0716) (w 0xf600b85110672 0xcc05980030ded 0xe02019c03d078a 0x1474019403d8746))))))) (q (q (q (q (q (q (w 0xdcc1c5803c8067 0x144419c84e30eb2 0x5c4a08709078e 0xdcc3ed803c808f) (w 0x1b437b403d8a22 0xcc01e84df078a 0xf1c00b87090672 0xc03340179282)) (q (w 0xf1402380170ee6 0x25d443a83808007 0x8c419c827b0852 0x2dc4a0800700a2) (w 0xeec43a40178006 0xc28e80d88067 0x283c090403d8672 0x13e02a8120808f))) (q (q (w 0x236c0c485ab008d 0xcc41e18063009e 0x3641b483a30072 0x2dc4a08007002e) (w 0x8c41c4803d0672 0x7c1b940178006 0x1c01e8051002e 0xce400180b71282)) (q (w 0x5c00f8376802f 0x25040038051007a 0xe00180b70672 0x1a00bc04d0065) (w 0x7e49880f30152 0x24e2019c0810091 0x16a01cc80f05de 0x14ac08c403d8a4a)))) (q (q (q (w 0x29402185e6808f 0x1c07080f08093 0x1fa027c0e900f6 0x43401883fb0a2a) (w 0x53432c403181be 0x1460ed86930cfe 0x2312008c0b30021 0xd5c1e289330076)) (q (w 0x58c0ad86728077 0x16e0b7817c80ab 0x151c02ec2990d4d 0x18e27286a680c3) (w 0x1a9a032c4e30d4d 0x14c35340678506 0x5600a86a680a7 0x6aa03dc1cd0395))) (q (q (w 0x7340644083839a 0x23e0e680c0811b 0x127425082030119 0x2f405d80b8811b) (w 0x2240158084814b 0x2163ca89068057 0x2144148427018d 0xb4473408992aa)) (q (w 0x542a2402d86ae 0x14140b840a780c6 0xce426f88db0132 0x208407680068153) (w 0x2be03185448157 0x1444046406780ce 0x248452187bc811b 0x9ac10b807a816b))))) (q (q (q (q (w 0x1ee11e80e50422 0xf62033c52b00cd 0x23626f8339011a 0x21c03580730701) (w 0x6e4334402b8056 0xc4087406b8cda 0xc607a87730ac6 0x2243c1879d1189)) (q (w 0x22a2039c955010a 0xec37c4085845e 0xee1e2852f07ea 0x3dc03e84950109) (w 0x1e0c00f807301ce 0x221c079892707ea 0xec2ab83c50a5e 0x1a3a01dc00d0a3a))) (q (q (w 0x15602a867b02a2 0x6c3c18127000d 0x22ec1ec811300ee 0x147407989330666) (w 0xe0422c83c50a5e 0x6e01d846908c6 0x1ea01dc7171201 0x16294800f000a)) (q (w 0x1ce34181090d2d 0x83446283a50095 0xce449d85ff0662 0x18c51983c510f2) (w 0x1ee29086f90dee 0x95404789bb1465 0x2d4039407d862e 0x1acc1e288b1012a)))) (q (q (q (w 0x1bdc03d807d0d8e 0x1b82039c6fb01aa 0x1aca039c073001a 0x28cc2948a0f0b22) (w 0x28cc00186f700e6 0x5a420080a280e7 0x1f617289ce80f7 0xe2042c2eb020d)) (q (w 0x1cc36d4039829e 0x1260cb8048810f 0x14fc28185070039 0x1b1c15e8084803b) (w 0x21c40680d50df6 0x19c407c86d2810b 0x2140b180d48113 0x2563f981fe810b))) (q (q (w 0x21604286f70a4a 0x1f2051c0670ded 0x27c3f0875d019a 0x1bec222809300f6) (w 0x35415e80a30092 0xc51940498802 0x126024807b8cde 0x1bdc024852b0129)) (q (w 0x19a402f86568093 0x584044821b00aa 0x214024815f02c6 0x182024c0870dee) (w 0x1484024405580c6 0x28ca024c6e10d06 0x1674215801d09be 0x148402486f70df2)))))) (q (q (q (q (q (w 0x76031801c8093 0x5e2ff80170701 0x11da02fc9070119 0x2740c9406180e2) (w 0x1fd401e843d145e 0x1bc44e480cf0df6 0x5a420086f9001e 0x1c603386c6807b)) (q (w 0x1be40248437007a 0x1cc36d80d50dc2 0x17c519403d8dee 0x1bdc02486f9086e) (w 0x23a01ec07b007a 0x7202fc255008a 0x4e200ec59d0862 0x90c122812f03ba))) (q (q (w 0x28dc519859d0862 0x7402f86c70a56 0x1be402488af0302 0x7607d803d0dee) (w 0x1be40c080b30cdd 0x12437b803d003a 0xa34057401d8a42 0x1b8201ec05d00aa)) (q (w 0x147400e40498802 0x1c026802a803b 0x1014370402b90fe 0xae134802a809b) (w 0x3ac39285290061 0x14c1b94031803a 0xce400f806506ae 0x14e37c806d003a)))) (q (q (q (w 0x193a001c0030cdd 0xcc400b89370c56 0x24ec19c801f013a 0x18a400e89311266) (w 0x14ec31e85bf0ba2 0x124c02c4055880a 0x1bc419c801f0a66 0x16600e84c9099e)) (q (w 0x15602c805501a9 0x24dc32c80510045 0x27403b8331002e 0x24ec19c801f009a) (w 0x7400689311266 0x1be4001805900aa 0x22c4363401780a6 0x5c00e83c5003e))) (q (q (w 0x5c03686f8802f 0x137c0168372802f 0x14a419c801f06ae 0x14055401f803a) (w 0x5e00b86f6800b 0x2b41214023803e 0xb600e823b115e 0x1b1a026c9c901a9)) (q (w 0x137c00e804d008e 0xb4370800f0de2 0x5c01186db0006 0x1d4437d40238df2) (w 0x5c37c802309be 0x9ec4ba8098802f 0xb040b1811c8047 0x11e28c8016805b))))) (q (q (q (q (w 0x1bda006c00d0db5 0x1b6c00f8047808e 0xce426f8022803f 0x8e370801d008e) (w 0xf6404e8417012d 0xecc0b885111222 0x155c19c84df0132 0x5a400e8047002e)) (q (w 0x7c00180cf0802 0xe06a86c70046 0x11c00b85570151 0xc0238081003a) (w 0x14ac0024003803a 0x1600e8081017a 0x164414085870701 0x85407f40178a4a))) (q (q (w 0xe0403483531092 0x1d402b805b0bae 0x1fa00fc01d02de 0x7403b4023803a) (w 0x13600e8090808f 0x2c2028c01d0159 0x7405e4053803a 0x15e00e80d080ab)) (q (w 0x1aba02cc01d0ee5 0x74069405b803a 0x17e00e80dc80bb 0x2032c01d01c5) (w 0x7406b4001803a 0x1b600e806e80d3 0x3ca037c01d0135 0x740814073803a)))) (q (q (q (w 0x1ee00e810480ef 0x442019c01d0065 0x74014407d803a 0x1fe00e81168053) (w 0x9d2042c01d0235 0x740404087803a 0x22600e87248103 0x1d2010c01d0041)) (q (w 0x7400a4075803a 0x13e00e804e802b 0x29a046c01d0149 0x134085401d803a) (w 0xad40368733000e 0xc45f404d82f2 0x1b6c294801c80db 0x17ac035401d80da))) (q (q (w 0x19a402d86630ece 0xc007808900d2 0x2314025843d131a 0x19400e857100de) (w 0x31402388bb02b2 0xf140428795123a 0x199a025c06d0a52 0x1be43368661005a)) (q (w 0x3c04480690cd2 0x142b8898d0006 0x16036801d00e6 0x1401880690cdd) (w 0x1b400c804b003a 0x237c0e740058006 0x1b8200cc2eb11a6 0x1bda002c6db000a))))))))) (q (q (q (q (q (w 0x1bda005c0050016 0x158c02b401d845a 0x18c03d850700ee 0x543378059015e) (w 0x1b3a016c00b0df2 0x1401686f11392 0x2c038800b001e 0x2c01e866e805b)) (q (w 0x452018c02d0aae 0x140188003053a 0x19c0804031805a 0xc080403d8006) (w 0xb401e800a8097 0x814302402d8062 0xc60b4838500c2 0x88c15f80930eb9))) (q (q (w 0x41a01ec169088a 0x219401840578572 0x8ac39785cb0c3e 0x7842f985f50bee) (w 0x111404f80570bc2 0xa2018c03d02d2 0xc374403d8006 0x1fc02f808280af)) (q (w 0xc4af83db0a2a 0x211c020803680c3 0x22437884cd0032 0x58c02b866f001e) (w 0x19ba00cc03d0d06 0x158c030403780b2 0x1b1c3378a17011a 0x1be401b801900b6)))) (q (q (q (w 0x66005802d000a 0x8c04185630041 0x20402a805d00be 0x207a010c00300fa) (w 0x188c2e68865070a 0x174413e80430e5e 0x18e410285af0b8e 0x14c02782e10062)) (q (w 0x27c3638021013a 0xa434189c90026 0x11141f186f10df2 0xc0b480fb001e) (w 0xb400280190092 0x1bc2009c6cf0016 0x1d9c32585bf033a 0x169c50b4019801e))) (q (q (w 0x1422285710032 0x4c2ab800b005a 0x8614e804a8033 0x15c401085a700f9) (w 0x2c00c80050aae 0xc08a40058026 0x1b840228013000a 0x2e28d8056800b)) (q (w 0xe2006c00d0009 0x147c02b40138582 0x1a5c00986828033 0x2240fd8011009a) (w 0x46002806d001a 0x2842df864b101d 0xe3406782eb04be 0x24d41ec86c7035e))))) (q (q (q (q (w 0xfc03e801500a2 0x167445781810856 0x1b400786f1001a 0xc008866f000a) (w 0x1400c86f8800b 0x17cc094400581aa 0x1004098869905ee 0x24000400d85d2)) (q (w 0x1a6417b85c70116 0x5a40678447001a 0x185440240018802 0xbc01380250196) (w 0x111c00086990b8e 0x149405740018802 0x1437d4009802a 0x260368009000b))) (q (q (w 0x1bda006c01d0db5 0x36002800d0036 0x14943f980870cdd 0x3600c8005001a) (w 0x46004822703a9 0x2400682a500d1 0x4e00186c30006 0x56004800300d1)) (q (w 0x1d4015801f000d 0xb3434b816f08de 0x1eec13483810002 0x17ca003c04702b2) (w 0x240d782e70f62 0xb8400b80788033 0x21f4301803b0706 0x401a86970032)))) (q (q (w 0xd1c32d80070d06 0x117406d83490022 0x33c37884cd035e 0x354363800f02d2) (w 0x5402486f70dd2 0x240098005001a 0x1be2000c6e10006 0x4c12d86f70066)) (q (w 0x600180050002 0x22e402887a700f1 0x1ba400586f701fa 0x18001000a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h42 h56 h58 h59 h64 h100 h108 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u106 := (R (R (R Z4120 u42 42) u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have good : Claims4 f s2727590 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1107 85),Z2230,Z3651⟩,⟨Z401,Z1428,Z2469,Z3953⟩,⟨(R Z588 u28 28),Z1587,(R (R Z2856 u117 117) u120 120),Z4167⟩,⟨Z815,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3246,Z815⟩⟩,⟨⟨Z88,Z1187,(R u106 Z2356 106),Z3763⟩,⟨Z470,Z1446,(R Z2591 u122 122),Z4019⟩,⟨(R Z669 u69 69),Z1646,(R u58 (R u57 Z2953 57) 58),(R Z669 u69 69)⟩,⟨Z925,(R u37 Z1974 37),Z3306,Z925⟩⟩,⟨⟨Z149,(R (R Z1309 u25 25) u28 28),Z2385,Z3868⟩,⟨(R u106 Z505 106),Z1516,Z2643,Z4050⟩,⟨Z772,(R u106 Z1756 106),(R Z3100 u122 122),Z772⟩,⟨Z979,(R u100 Z2055 100),Z3341,Z979⟩⟩,⟨⟨(R u100 Z186 100),Z1369,Z2418,Z3918⟩,⟨Z550,Z1553,Z2688,(R (R Z4137 u56 56) u120 120)⟩,⟨Z792,(R Z1817 u97 97),Z3199,Z792⟩,⟨Z1036,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3521,Z1036⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1129,(R u101 Z2304 101),Z3668⟩,⟨Z405,Z1432,(R Z2483 u108 108),Z3963⟩,⟨(R Z613 u108 108),Z1592,(R u121 Z2938 121),(R Z613 u108 108)⟩,⟨Z820,(R u101 Z1933 101),Z3260,Z820⟩⟩,⟨⟨(R u1 Z104 1),Z1213,(R u106 Z2366 106),Z3820⟩,⟨Z488,(R u85 Z1482 85),Z2604,Z4031⟩,⟨Z684,Z1653,(R u121 Z3028 121),Z684⟩,⟨(R Z930 u81 81),(R u101 Z1995 101),(R Z3315 u120 120),(R Z930 u81 81)⟩⟩,⟨⟨Z172,Z1328,Z2390,Z3883⟩,⟨Z518,Z1533,Z2647,Z4064⟩,⟨Z777,Z1782,(R u121 Z3132 121),Z777⟩,⟨(R Z983 u81 81),(R u121 (R u106 Z2100 106) 121),Z3433,(R Z983 u81 81)⟩⟩,⟨⟨Z287,Z1389,Z2425,Z3925⟩,⟨Z556,Z1559,Z2797,(R (R Z4144 u56 56) u120 120)⟩,⟨Z796,(R u100 Z1850 100),(R Z3206 u122 122),Z796⟩,⟨Z1040,(R (R Z2193 u41 41) u59 59),Z3572,Z1040⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1156 85),(R u101 Z2316 101),Z3719⟩,⟨(R u65 Z440 65),Z1436,(R Z2487 u108 108),Z3971⟩,⟨(R Z617 u108 108),Z1598,(R u121 Z2942 121),(R Z617 u108 108)⟩,⟨Z825,(R u101 Z1938 101),Z3291,Z825⟩⟩,⟨⟨(R u65 Z118 65),Z1222,Z2371,Z3830⟩,⟨(R u106 Z495 106),(R u85 Z1493 85),(R Z2619 u59 59),Z4035⟩,⟨Z715,Z1658,(R u121 Z3038 121),Z715⟩,⟨Z956,Z2009,Z3322,Z956⟩⟩,⟨⟨(R u100 Z176 100),(R Z1339 u122 122),Z2409,Z3900⟩,⟨Z531,Z1539,Z2662,Z4076⟩,⟨Z781,(R u100 Z1797 100),(R u121 Z3144 121),Z781⟩,⟨Z996,(R u106 Z2148 106),Z3439,Z996⟩⟩,⟨⟨Z331,Z1393,Z2430,Z3938⟩,⟨Z560,Z1566,(R (R Z2829 u53 53) u56 56),(R (R Z4150 u56 56) u120 120)⟩,⟨Z806,(R u100 Z1867 100),Z3211,Z806⟩,⟨(R u85 Z1062 85),Z2211,Z3579,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u85 Z1168 85),Z2333,Z3756⟩,⟨(R u65 Z447 65),Z1440,Z2579,Z3978⟩,⟨Z651,(R (R Z1629 u28 28) u64 64),(R u58 (R u57 Z2947 57) 58),Z651⟩,⟨Z920,Z1958,Z3297,Z920⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1271 121),Z2375,Z3861⟩,⟨(R u106 Z501 106),Z1503,Z2636,(R (R Z4046 u56 56) u120 120)⟩,⟨Z747,(R u106 (R u100 Z1752 100) 106),Z3052,Z747⟩,⟨Z969,(R u100 Z2042 100),Z3328,Z969⟩⟩,⟨⟨Z181,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2414,Z3909⟩,⟨Z543,Z1544,(R u100 Z2681 100),Z4125⟩,⟨Z786,(R u100 Z1801 100),Z3186,Z786⟩,⟨Z1017,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3510,Z1017⟩⟩,⟨⟨Z336,Z1424,(R Z2459 u64 64),Z3945⟩,⟨Z564,Z1583,Z2851,(R (R Z4163 u56 56) u120 120)⟩,⟨Z810,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z3236 u59 59) u64 64),Z810⟩,⟨(R u21 Z1078 21),(R Z2219 u108 108),Z3619,(R u21 Z1078 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1109 85),Z2233,Z3661⟩,⟨Z402,Z1429,Z2471,(R (R Z3957 u56 56) u120 120)⟩,⟨(R Z589 u28 28),Z1588,(R u121 Z2935 121),(R Z589 u28 28)⟩,⟨Z816,Z1905,Z3252,Z816⟩⟩,⟨⟨(R u1 Z89 1),Z1193,Z2358,Z3764⟩,⟨Z471,(R u21 Z1455 21),(R Z2592 u122 122),Z4024⟩,⟨Z671,Z1648,(R u58 (R u57 Z2955 57) 58),Z671⟩,⟨Z927,(R u101 Z1985 101),Z3309,Z927⟩⟩,⟨⟨Z155,Z1322,Z2387,Z3875⟩,⟨Z506,Z1527,Z2644,Z4056⟩,⟨Z774,Z1757,(R (R Z3101 u108 108) u122 122),Z774⟩,⟨Z980,(R Z2061 u120 120),Z3352,Z980⟩⟩,⟨⟨(R u100 Z187 100),Z1370,Z2420,Z3919⟩,⟨Z551,Z1554,(R u100 Z2689 100),Z4138⟩,⟨Z793,(R u100 Z1845 100),Z3200,Z793⟩,⟨Z1037,Z2170,Z3524,Z1037⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1131 21),(R u101 Z2307 101),Z3670⟩,⟨(R u1 Z411 1),Z1433,(R Z2484 u108 108),Z3964⟩,⟨(R Z614 u108 108),Z1595,(R u121 Z2939 121),(R Z614 u108 108)⟩,⟨Z822,(R u101 Z1934 101),Z3261,Z822⟩⟩,⟨⟨(R u65 Z115 65),Z1214,(R u106 Z2367 106),Z3821⟩,⟨(R u106 Z489 106),(R u85 Z1487 85),Z2613,Z4032⟩,⟨Z687,Z1654,(R u121 Z3029 121),Z687⟩,⟨(R Z932 u81 81),(R u101 Z1996 101),(R Z3316 u120 120),(R Z932 u81 81)⟩⟩,⟨⟨Z173,(R Z1336 u122 122),Z2392,Z3886⟩,⟨Z519,Z1536,Z2649,Z4070⟩,⟨Z778,Z1785,(R u121 Z3137 121),Z778⟩,⟨(R Z985 u81 81),(R u121 Z2102 121),Z3434,(R Z985 u81 81)⟩⟩,⟨⟨Z288,Z1390,Z2426,Z3932⟩,⟨Z557,Z1560,(R (R Z2802 u117 117) u120 120),Z4145⟩,⟨Z797,(R u100 Z1856 100),(R Z3207 u122 122),Z797⟩,⟨Z1041,(R (R Z2194 u41 41) u59 59),Z3575,Z1041⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u85 Z1157 85),(R u101 Z2317 101),Z3721⟩,⟨(R u65 Z441 65),Z1437,(R u121 Z2516 121),Z3972⟩,⟨Z645,Z1599,(R u121 Z2943 121),Z645⟩,⟨Z827,(R u101 Z1939 101),Z3293,Z827⟩⟩,⟨⟨(R u65 Z125 65),Z1225,(R u106 Z2372 106),Z3854⟩,⟨(R u106 Z498 106),Z1496,Z2630,Z4040⟩,⟨Z718,(R u106 (R u100 Z1749 100) 106),(R u121 Z3039 121),Z718⟩,⟨(R Z959 u17 17),Z2011,Z3323,(R Z959 u17 17)⟩⟩,⟨⟨(R u100 Z177 100),(R Z1340 u122 122),Z2411,Z3901⟩,⟨Z532,Z1541,Z2675,Z4077⟩,⟨Z782,(R u100 Z1798 100),(R u121 Z3150 121),Z782⟩,⟨Z999,(R u106 Z2150 106),Z3465,Z999⟩⟩,⟨⟨Z333,Z1421,Z2435,Z3940⟩,⟨Z561,Z1572,(R (R Z2830 u53 53) u56 56),Z4151⟩,⟨Z807,(R (R u100 Z1868 100) u108 108),(R (R (R Z3232 u59 59) u61 61) u64 64),Z807⟩,⟨(R u85 Z1066 85),Z2215,Z3614,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u85 Z1170 85),Z2344,Z3758⟩,⟨Z455,Z1441,Z2580,Z3979⟩,⟨Z657,(R (R Z1631 u28 28) u64 64),(R u58 (R u57 Z2948 57) 58),Z657⟩,⟨Z922,(R u37 Z1959 37),Z3300,Z922⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1274 121),Z2379,Z3863⟩,⟨Z502,Z1511,Z2639,Z4047⟩,⟨Z749,(R u106 (R u100 Z1753 100) 106),(R (R (R Z3077 u28 28) u59 59) u64 64),Z749⟩,⟨Z970,(R u100 Z2044 100),Z3333,Z970⟩⟩,⟨⟨(R u100 Z182 100),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2415,(R (R Z3914 u56 56) u120 120)⟩,⟨Z544,Z1545,Z2682,(R (R Z4129 u56 56) u120 120)⟩,⟨Z787,Z1808,Z3187,Z787⟩,⟨Z1018,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3512,Z1018⟩⟩,⟨⟨Z346,Z1425,(R Z2460 u64 64),Z3946⟩,⟨Z565,Z1584,Z2852,(R (R Z4164 u56 56) u120 120)⟩,⟨Z811,(R u101 Z1889 101),Z3239,Z811⟩,⟨(R u85 Z1103 85),(R Z2220 u108 108),Z3620,(R u85 Z1103 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u85 Z1111 85),Z2242,Z3665⟩,⟨Z403,Z1430,Z2481,Z3958⟩,⟨(R Z590 u28 28),Z1589,(R u121 Z2936 121),(R Z590 u28 28)⟩,⟨Z817,(R u37 Z1907 37),Z3258,Z817⟩⟩,⟨⟨(R u1 Z91 1),Z1196,(R u106 Z2361 106),Z3784⟩,⟨Z473,(R u85 Z1475 85),(R Z2593 u122 122),Z4025⟩,⟨Z677,Z1650,(R u121 Z3026 121),Z677⟩,⟨Z928,(R u101 Z1986 101),(R Z3312 u120 120),Z928⟩⟩,⟨⟨Z158,Z1325,Z2388,Z3880⟩,⟨Z512,Z1530,Z2645,Z4057⟩,⟨Z775,(R u106 Z1758 106),(R (R Z3102 u108 108) u122 122),Z775⟩,⟨Z981,(R u121 (R u106 Z2093 106) 121),Z3417,Z981⟩⟩,⟨⟨Z188,Z1375,Z2421,Z3923⟩,⟨Z554,Z1557,(R u100 Z2693 100),Z4140⟩,⟨Z794,(R u100 Z1847 100),Z3204,Z794⟩,⟨Z1038,Z2188,Z3525,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1133 21),(R u101 Z2310 101),Z3689⟩,⟨(R u65 Z434 65),Z1434,Z2485,Z3965⟩,⟨(R Z615 u108 108),Z1596,(R u121 Z2940 121),(R Z615 u108 108)⟩,⟨Z823,(R u101 Z1936 101),Z3262,Z823⟩⟩,⟨⟨(R u65 Z116 65),Z1216,(R u106 Z2368 106),Z3823⟩,⟨Z491,(R u85 Z1488 85),(R (R Z2616 u49 49) u59 59),Z4033⟩,⟨Z690,Z1655,(R u121 Z3036 121),Z690⟩,⟨Z936,(R u101 Z1998 101),Z3319,Z936⟩⟩,⟨⟨(R u100 Z174 100),(R Z1337 u122 122),Z2395,Z3896⟩,⟨Z521,Z1537,Z2651,Z4071⟩,⟨Z779,(R (R Z1788 u33 33) u36 36),(R u121 Z3138 121),Z779⟩,⟨Z989,(R u121 Z2106 121),Z3436,Z989⟩⟩,⟨⟨(R Z296 u69 69),Z1391,Z2427,Z3933⟩,⟨Z558,Z1562,(R (R Z2803 u117 117) u120 120),Z4146⟩,⟨Z804,(R (R u100 Z1865 100) u108 108),(R Z3209 u122 122),Z804⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2195 u59 59),Z3577,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u85 Z1159 85),Z2325,Z3722⟩,⟨(R u65 Z443 65),Z1438,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3973⟩,⟨Z647,Z1601,(R u121 Z2944 121),Z647⟩,⟨Z829,(R u101 Z1940 101),Z3294,Z829⟩⟩,⟨⟨(R u65 Z126 65),(R u121 Z1265 121),(R u106 Z2373 106),Z3858⟩,⟨Z499,Z1500,Z2632,Z4041⟩,⟨Z720,(R u100 Z1750 100),(R u121 Z3040 121),Z720⟩,⟨Z967,Z2026,Z3325,Z967⟩⟩,⟨⟨Z178,Z1341,Z2412,Z3902⟩,⟨Z539,Z1542,(R u100 Z2676 100),Z4078⟩,⟨Z783,(R u100 Z1799 100),(R Z3155 u117 117),Z783⟩,⟨(R Z1014 u28 28),(R u106 Z2152 106),Z3467,(R Z1014 u28 28)⟩⟩,⟨⟨Z334,Z1422,(R Z2456 u64 64),Z3943⟩,⟨Z562,Z1580,Z2849,Z4153⟩,⟨Z808,(R (R u100 Z1869 100) u108 108),(R (R (R Z3233 u59 59) u61 61) u64 64),Z808⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2217 u108 108),Z3616,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u85 Z1171 85),Z2345,Z3760⟩,⟨Z459,Z1443,(R Z2588 u122 122),Z3980⟩,⟨Z660,(R (R Z1632 u28 28) u64 64),(R u58 (R u57 Z2950 57) 58),Z660⟩,⟨Z923,(R u37 Z1961 37),Z3302,Z923⟩⟩,⟨⟨Z139,(R u121 Z1277 121),Z2382,Z3864⟩,⟨(R u106 Z503 106),Z1512,Z2641,Z4048⟩,⟨Z756,(R u100 Z1754 100),Z3096,Z756⟩,⟨Z971,(R u100 Z2048 100),Z3337,Z971⟩⟩,⟨⟨(R u100 Z183 100),(R (R (R Z1365 u25 25) u28 28) u59 59),Z2416,Z3915⟩,⟨Z546,Z1546,(R u100 Z2683 100),Z4132⟩,⟨Z789,Z1810,Z3192,Z789⟩,⟨Z1027,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3515,Z1027⟩⟩,⟨⟨(R Z349 u69 69),Z1426,(R Z2461 u64 64),Z3951⟩,⟨Z566,Z1585,(R (R Z2854 u117 117) u120 120),Z4165⟩,⟨Z812,(R u101 Z1891 101),Z3242,Z812⟩,⟨(R u85 Z1105 85),(R Z2221 u108 108),Z3645,(R u85 Z1105 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1112 85),Z2276,Z3666⟩,⟨Z404,Z1431,(R Z2482 u108 108),Z3960⟩,⟨(R Z591 u28 28),Z1591,(R u121 Z2937 121),(R Z591 u28 28)⟩,⟨Z819,(R u101 Z1932 101),Z3259,Z819⟩⟩,⟨⟨(R u1 Z92 1),Z1199,(R u106 Z2362 106),Z3789⟩,⟨(R Z484 u42 42),(R u85 Z1481 85),Z2594,(R (R Z4030 u56 56) u120 120)⟩,⟨Z681,Z1651,(R u121 Z3027 121),Z681⟩,⟨Z929,(R u101 Z1987 101),(R Z3314 u120 120),Z929⟩⟩,⟨⟨(R Z164 u36 36),Z1326,Z2389,Z3881⟩,⟨Z516,Z1532,Z2646,(R (R Z4061 u56 56) u120 120)⟩,⟨Z776,Z1765,(R (R Z3104 u108 108) u122 122),Z776⟩,⟨Z982,(R u121 (R u106 Z2096 106) 121),Z3432,Z982⟩⟩,⟨⟨Z284,Z1388,Z2424,Z3924⟩,⟨Z555,Z1558,Z2796,Z4141⟩,⟨Z795,(R u100 Z1848 100),(R Z3205 u122 122),Z795⟩,⟨Z1039,(R (R Z2191 u41 41) u59 59),Z3564,Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1142 21),(R u101 Z2311 101),Z3716⟩,⟨(R u65 Z437 65),Z1435,(R Z2486 u108 108),Z3966⟩,⟨(R Z616 u108 108),Z1597,(R u121 Z2941 121),(R Z616 u108 108)⟩,⟨Z824,(R u101 Z1937 101),Z3263,Z824⟩⟩,⟨⟨(R u65 Z117 65),Z1219,Z2369,Z3825⟩,⟨(R u106 Z492 106),(R u85 Z1490 85),(R (R Z2618 u49 49) u59 59),Z4034⟩,⟨Z709,Z1656,(R u121 Z3037 121),Z709⟩,⟨Z945,(R u101 Z2000 101),Z3321,Z945⟩⟩,⟨⟨Z175,(R Z1338 u122 122),Z2401,Z3897⟩,⟨Z522,Z1538,Z2656,(R (R Z4075 u56 56) u120 120)⟩,⟨Z780,(R u100 Z1796 100),(R u121 Z3143 121),Z780⟩,⟨Z995,(R u121 Z2109 121),Z3437,Z995⟩⟩,⟨⟨(R Z298 u69 69),Z1392,Z2428,(R (R Z3936 u56 56) u120 120)⟩,⟨Z559,Z1563,Z2806,Z4147⟩,⟨Z805,(R (R u100 Z1866 100) u108 108),(R Z3210 u122 122),Z805⟩,⟨(R u85 Z1060 85),(R (R Z2196 u41 41) u59 59),Z3578,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u85 Z1166 85),Z2329,Z3746⟩,⟨(R u65 Z446 65),Z1439,Z2573,(R (R Z3977 u56 56) u120 120)⟩,⟨Z648,Z1606,(R (R u121 Z2945 121) u122 122),Z648⟩,⟨Z897,Z1957,Z3296,Z897⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1268 121),(R u106 Z2374 106),Z3860⟩,⟨(R u106 Z500 106),Z1501,Z2633,Z4042⟩,⟨Z723,(R u100 Z1751 100),(R u121 Z3041 121),Z723⟩,⟨Z968,(R (R Z2034 u36 36) u56 56),Z3327,Z968⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z1362 u25 25) u28 28),Z2413,Z3903⟩,⟨Z542,Z1543,Z2677,Z4124⟩,⟨Z784,(R u100 Z1800 100),Z3158,Z784⟩,⟨(R Z1015 u28 28),(R u106 Z2161 106),Z3501,(R Z1015 u28 28)⟩⟩,⟨⟨Z335,Z1423,(R Z2458 u64 64),Z3944⟩,⟨Z563,Z1582,Z2850,(R (R Z4162 u56 56) u120 120)⟩,⟨Z809,(R (R u100 Z1870 100) u108 108),(R (R (R Z3234 u59 59) u61 61) u64 64),Z809⟩,⟨(R u21 Z1077 21),(R Z2218 u108 108),Z3618,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨Z87,Z1182,(R Z2354 u42 42),Z3762⟩,⟨Z460,Z1445,(R Z2589 u122 122),Z4018⟩,⟨(R Z665 u69 69),Z1638,(R u58 (R u57 Z2951 57) 58),(R Z665 u69 69)⟩,⟨Z924,(R u37 Z1970 37),Z3303,Z924⟩⟩,⟨⟨Z141,Z1288,Z2383,Z3866⟩,⟨(R u106 Z504 106),Z1514,Z2642,Z4049⟩,⟨Z767,(R u106 Z1755 106),(R (R Z3099 u108 108) u122 122),Z767⟩,⟨Z972,(R u100 Z2050 100),Z3339,Z972⟩⟩,⟨⟨(R u100 Z185 100),(R (R Z1366 u28 28) u59 59),Z2417,Z3917⟩,⟨Z547,Z1550,(R u100 Z2687 100),Z4133⟩,⟨Z790,Z1811,Z3198,Z790⟩,⟨Z1031,(R (R u106 Z2168 106) u122 122),Z3519,Z1031⟩⟩,⟨⟨Z372,Z1427,Z2464,Z3952⟩,⟨(R Z586 u28 28),Z1586,(R (R Z2855 u117 117) u120 120),Z4166⟩,⟨Z813,(R u101 Z1895 101),Z3245,Z813⟩,⟨(R u85 Z1106 85),Z2229,Z3649,(R u85 Z1106 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
