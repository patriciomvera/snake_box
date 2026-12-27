import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2728368 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490079) (lf 57349) (lf 57349)) (node (lf 125905424130181) (lf 139650191573046) (lf 125905424130181) (lf 125905424130181)) (lf 106115221553312) (lf 107598678076773038304280644)) (node (node (lf 95118293082253) (lf 3408215) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433773) (lf 138552827412566) (lf 1433773) (lf 1433773)) (lf 1925327) (lf 1941739)) (node (node (lf 47830836387863) (lf 3342721) (lf 47830836387863) (lf 47830836387863)) (lf 3959873587) (lf 14295916691) (lf 2023651)) (node (node (lf 990879889489035404) (lf 16107421726) (lf 990879889489035404) (lf 990879889489035404)) (lf 1531963) (lf 68725987057741) (lf 8523735135))) (node (node (node (lf 4630814725) (lf 3309867) (lf 4630814725) (lf 4630814725)) (node (lf 100617059377319) (lf 1638595) (lf 100617059377319) (lf 100617059377319)) (lf 117111478853765) (lf 56631493189671)) (node (node (lf 927837190414786694) (lf 3408225) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11611185293) (lf 139653278580836) (lf 11611185293) (lf 11611185293)) (lf 15906480325) (lf 8855504637150434525356)) (node (node (lf 118209782145159) (lf 92369177608216) (lf 118209782145159) (lf 118209782145159)) (lf 101716973625493) (lf 12617996332616565440534) (lf 8523817079)) (node (node (lf 18144022470681) (lf 1966115) (lf 18144022470681) (lf 18144022470681)) (lf 68723839311925) (lf 121510330736797) (lf 8523817025))) (node (node (node (lf 4764917767) (lf 3506487) (lf 4764917767) (lf 4764917767)) (node (lf 26940786663433) (lf 16644595832) (lf 26940786663433) (lf 26940786663433)) (lf 118210990497927) (lf 1908841)) (node (node (lf 12013707411) (lf 3260781) (lf 12013707411) (lf 12013707411)) (node (lf 12819226791) (lf 16913399932) (lf 12819226791) (lf 12819226791)) (lf 14966989007) (lf 140203773255855)) (node (node (lf 10805780617) (lf 139648178307096) (lf 10805780617) (lf 10805780617)) (lf 101717107957927) (lf 16711868569) (lf 17114783927)) (node (node (lf 106113677910169) (lf 16107503656) (lf 106113677910169) (lf 106113677910169)) (lf 96114251527134608856891438) (lf 69825364418591) (lf 3326211))) (node (node (node (lf 22541129293829) (lf 3293509) (lf 22541129293829) (lf 22541129293829)) (node (lf 128104447385737) (lf 14363033686) (lf 128104447385737) (lf 128104447385737)) (lf 8560226109437932765320) (lf 132506789388489)) (node (node (lf 99516339626131) (lf 3449251) (lf 99516339626131) (lf 99516339626131)) (lf 106114751783057) (lf 132506252353743) (lf 974965)) (node (node (lf 981886983952621714) (lf 136349911810076) (lf 981886983952621714) (lf 981886983952621714)) (lf 136902151184567) (lf 8255152219) (lf 16980598971)) (node (node (lf 811043) (lf 138550545711156) (lf 811043) (lf 811043)) (lf 140200551833759) (lf 9371954918370892693662) (lf 3277077)))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 1204357) (lf 1204357)) (node (lf 810742502202318980) (lf 14228652096) (lf 810742502202318980) (lf 810742502202318980)) (lf 680003) (lf 107598678076773038304034852)) (node (node (lf 918828892453707908) (lf 3359067) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1925295) (lf 15033262176) (lf 1925295) (lf 1925295)) (lf 1679437) (lf 1941613)) (node (node (lf 47832446984211) (lf 13087408144) (lf 47832446984211) (lf 47832446984211)) (lf 12148170899) (lf 8043744303020015894674) (lf 2056403)) (node (node (lf 86440483642843358226989070) (lf 11274616867) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 94905178124558541550665754) (lf 123709890978005) (lf 140204310388927))) (node (node (node (lf 13221568645) (lf 3244337) (lf 13221568645) (lf 13221568645)) (node (lf 127005875314855) (lf 14362894422) (lf 127005875314855) (lf 127005875314855)) (lf 7822338331541218279556) (lf 108203214755541699262988326)) (node (node (lf 44533509398543) (lf 3539297) (lf 44533509398543) (lf 44533509398543)) (node (lf 3288719399) (lf 136354877866086) (lf 3288719399) (lf 3288719399)) (lf 15906480269) (lf 69826438291535)) (node (node (lf 7896026202252887867526) (lf 13087473688) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 99517749035156) (lf 14967038151) (lf 8523800679)) (node (node (lf 35736342749209) (lf 98967321215016) (lf 35736342749209) (lf 35736342749209)) (lf 68723570810909) (lf 9298167940976811278492) (lf 8389402689))) (node (node (node (lf 13355786375) (lf 3326269) (lf 13355786375) (lf 13355786375)) (node (lf 10920940892388331929636) (lf 17047249022) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 127008023044231) (lf 66527500738601)) (node (node (lf 12013756563) (lf 3211631) (lf 12013756563) (lf 12013756563)) (node (lf 16040583343) (lf 139654889193596) (lf 16040583343) (lf 16040583343)) (lf 16040714439) (lf 132507192107241)) (node (node (lf 17044376608787) (lf 98966515908636) (lf 17044376608787) (lf 17044376608787)) (lf 7010591510958326464662) (lf 16711852233) (lf 9372063017957162926262)) (node (node (lf 106113677893777) (lf 100067638165556) (lf 106113677893777) (lf 106113677893777)) (lf 140200686117051) (lf 140202833862871) (lf 3383707))) (node (node (node (lf 92918464454791) (lf 3260743) (lf 92918464454791) (lf 92918464454791)) (node (lf 8560081976655523119240) (lf 1736811) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 647235) (lf 136905372803273)) (node (node (lf 99516339626117) (lf 3187075) (lf 99516339626117) (lf 99516339626117)) (lf 132503030833321) (lf 132505178579089) (lf 1007735)) (node (node (lf 33537319477269) (lf 92369580261406) (lf 33537319477269) (lf 33537319477269)) (lf 106115288703129) (lf 104576584825608357357961242) (lf 9372081034554964132026)) (node (node (lf 29139809902597) (lf 13087719478) (lf 29139809902597) (lf 29139809902597)) (lf 1581121) (lf 6510338129) (lf 3375385)))) (node (node (node (node (lf 1597587) (lf 3408169) (lf 1597587) (lf 1597587)) (node (lf 30239724216359) (lf 126456722931776) (lf 30239724216359) (lf 30239724216359)) (lf 1728707) (lf 130307497435301)) (node (node (lf 9961593105863934074886) (lf 3277149) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 4094042157) (lf 138553498501216) (lf 4094042157) (lf 4094042157)) (lf 6241755205) (lf 139104396091621)) (node (node (lf 100615582834835) (lf 123154966773776) (lf 100615582834835) (lf 100615582834835)) (lf 1482805) (lf 14832804037) (lf 1126035161941164210)) (node (node (lf 86441664369572614550765582) (lf 1597475) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 12550824091) (lf 121510733455517) (lf 1148555360443547838))) (node (node (node (lf 13221666949) (lf 3391797) (lf 13221666949) (lf 13221666949)) (node (lf 127005875298439) (lf 15302418532) (lf 127005875298439) (lf 127005875298439)) (lf 56630687948871) (lf 127008828350631)) (node (node (lf 7674638256168252850316) (lf 3506533) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228243495) (lf 1966315) (lf 4228243495) (lf 4228243495)) (lf 7449747535) (lf 140203907735783)) (node (node (lf 10330320810210796666888) (lf 123155503644696) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 30239992635415) (lf 14430150857) (lf 7986798647)) (node (node (lf 53328528777241) (lf 13423149096) (lf 53328528777241) (lf 53328528777241)) (lf 35738356244535) (lf 53332690001999) (lf 3162371))) (node (node (node (lf 11208417415) (lf 3309887) (lf 11208417415) (lf 11208417415)) (node (lf 97318121824421) (lf 15302459492) (lf 97318121824421) (lf 97318121824421)) (lf 13490512069) (lf 128108608659625)) (node (node (lf 15944596496403) (lf 3342703) (lf 15944596496403) (lf 15944596496403)) (lf 35737416622121) (lf 16040714383) (lf 132507057856721)) (node (node (lf 10404369013426366930962) (lf 13423050780) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 9076653869361651826838) (lf 15101141145) (lf 136905708339384)) (node (node (lf 123708011454617) (lf 14228553780) (lf 123708011454617) (lf 123708011454617)) (lf 106115691307167) (lf 140202699612375) (lf 3162383))) (node (node (node (lf 110512261111941) (lf 3244363) (lf 110512261111941) (lf 110512261111941)) (node (lf 385069) (lf 16913170556) (lf 385069) (lf 385069)) (lf 876635) (lf 9150666052579048063176)) (node (node (lf 6641530511650192507012) (lf 3416479) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106114751733905) (lf 132506252353681) (lf 1007715)) (node (node (lf 85837127663781805736280076) (lf 13087522846) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 136901614280857) (lf 14832853147) (lf 114852565098911132447113276)) (node (node (lf 55528894275589) (lf 123157516910646) (lf 55528894275589) (lf 55528894275589)) (lf 106115691389105) (lf 15101206689) (lf 3522841)))) (node (node (node (node (lf 4630585349) (lf 3162411) (lf 4630585349) (lf 4630585349)) (node (lf 56628540203047) (lf 136352327729216) (lf 56628540203047) (lf 56628540203047)) (lf 1459208065340948484) (lf 1062975421309026468)) (node (node (lf 113809185431687) (lf 3277151) (lf 113809185431687) (lf 113809185431687)) (node (lf 7315365933) (lf 15772450916) (lf 7315365933) (lf 7315365933)) (lf 100344827939109294114897932) (lf 139104396091565)) (node (node (lf 118209782145171) (lf 139647641436176) (lf 118209782145171) (lf 118209782145171)) (lf 11363716799950764785684) (lf 1761367) (lf 8389566565)) (node (node (lf 8191210140627843104918) (lf 15033172003) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504349) (lf 139103322218701) (lf 8523849849))) (node (node (node (lf 2617319431) (lf 3359031) (lf 2617319431) (lf 2617319431)) (node (lf 1035927981531652230) (lf 1925187) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 118211393167559) (lf 8781695141208057757862)) (node (node (lf 1543675923) (lf 3539303) (lf 1543675923) (lf 1543675923)) (node (lf 7449468943) (lf 16913358972) (lf 7449468943) (lf 7449468943)) (lf 5302181903) (lf 140203907735727)) (node (node (lf 1261025489527668744) (lf 15771828248) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 11437512784544503578646) (lf 16711950551) (lf 16712130775)) (node (node (lf 53328528744465) (lf 125355600674856) (lf 53328528744465) (lf 53328528744465)) (lf 69823216705591) (lf 69825498701855) (lf 3252619))) (node (node (node (lf 1122313) (lf 3547567) (lf 1122313) (lf 1122313)) (node (lf 101716705222821) (lf 1966280) (lf 101716705222821) (lf 101716705222821)) (lf 15638012101) (lf 136904835915977)) (node (node (lf 29139004497941) (lf 3252619) (lf 29139004497941) (lf 29139004497941)) (lf 35737416572945) (lf 53331750395921) (lf 1085498367919587504)) (node (node (lf 120409073885339) (lf 125354795368476) (lf 120409073885339) (lf 120409073885339)) (lf 101717107974297) (lf 1117015867253227672) (lf 8255135803)) (node (node (lf 8265006124671624741008) (lf 126455917625396) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 140200551866551) (lf 140202699514015) (lf 3293455))) (node (node (node (lf 15944059559941) (lf 3178833) (lf 15944059559941) (lf 15944059559941)) (node (lf 385059) (lf 126458199326806) (lf 385059) (lf 385059)) (lf 1794253) (lf 893035)) (node (node (lf 30238247673875) (lf 3539327) (lf 30238247673875) (lf 30238247673875)) (lf 1466419) (lf 5839151123) (lf 811059)) (node (node (lf 8117288054694580748428) (lf 123155906297886) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 7084382990303170461848) (lf 14698569883) (lf 16980590812)) (node (node (lf 95119098552453) (lf 15772074038) (lf 95119098552453) (lf 95119098552453)) (lf 106115624272048) (lf 15504023779) (lf 3522845))))) (node (node (node (node (node (lf 286727) (lf 3522847) (lf 286727) (lf 286727)) (node (lf 125906229502117) (lf 12885450816) (lf 125906229502117) (lf 125906229502117)) (lf 1597507) (lf 107598678076773038304280612)) (node (node (lf 112710479126669) (lf 3473751) (lf 112710479126669) (lf 112710479126669)) (node (lf 1532077) (lf 139652339056726) (lf 1532077) (lf 1532077)) (lf 1794243) (lf 1958123)) (node (node (lf 30238247673863) (lf 86871082516496) (lf 30238247673863) (lf 30238247673863)) (lf 3691405331) (lf 14698602707) (lf 2023635)) (node (node (lf 1302559) (lf 136350046027806) (lf 1302559) (lf 1302559)) (lf 4228358203) (lf 53332555702301) (lf 69826438225983))) (node (node (node (lf 9463472261) (lf 3326251) (lf 9463472261) (lf 9463472261)) (node (lf 96218610196615) (lf 1736771) (lf 96218610196615) (lf 96218610196615)) (lf 125907571875973) (lf 108203214782563847118798918)) (node (node (lf 927837191354310790) (lf 3440993) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 15906218149) (lf 15435915366) (lf 15906218149) (lf 15906218149)) (lf 13758931085) (lf 9298240007368015970476)) (node (node (lf 6715326495144419672198) (lf 98966247473176) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101167217918116) (lf 12618104422856248672278) (lf 8121147495)) (node (node (lf 35736342749213) (lf 16643981347) (lf 35736342749213) (lf 35736342749213)) (lf 35738221912093) (lf 139103053717661) (lf 8523620417))) (node (node (node (lf 4765048839) (lf 3522871) (lf 4765048839) (lf 4765048839)) (node (lf 57727112241161) (lf 16912449603) (lf 57727112241161) (lf 57727112241161)) (lf 127007083520135) (lf 66527500755045)) (node (node (lf 14161191059) (lf 3309933) (lf 14161191059) (lf 14161191059)) (node (lf 11745419407) (lf 17047617662) (lf 11745419407) (lf 11745419407)) (lf 16040730831) (lf 8855513644349823500462)) (node (node (lf 12416458905) (lf 86871887822876) (lf 12416458905) (lf 12416458905)) (lf 105015777091751) (lf 15101239497) (lf 16577781975)) (node (node (lf 106113677910161) (lf 136350717116456) (lf 106113677910161) (lf 106113677910161)) (lf 96114251527134608856825886) (lf 105785658223678075989245982) (lf 3350935))) (node (node (node (lf 22541666164741) (lf 3342661) (lf 22541666164741) (lf 22541666164741)) (node (lf 101716705222793) (lf 15034122336) (lf 101716705222793) (lf 101716705222793)) (lf 647245) (lf 132506789388457)) (node (node (lf 117108525670547) (lf 3473785) (lf 117108525670547) (lf 117108525670547)) (lf 132504104607919) (lf 132505178595473) (lf 958563)) (node (node (lf 1286173) (lf 138548935098396) (lf 1286173) (lf 1286173)) (lf 101717107875993) (lf 6241869851) (lf 17114816731)) (node (node (lf 1351717) (lf 139650057355316) (lf 1351717) (lf 1351717)) (lf 140200551768223) (lf 9371950412022486253726) (lf 3211543)))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 1597573) (lf 1597573)) (node (lf 1026915284316102788) (lf 117660629778496) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 811075) (lf 130307497681061)) (node (node (lf 1171471) (lf 3391835) (lf 1171471) (lf 1171471)) (node (lf 128655344124076) (lf 15772418144) (lf 128655344124076) (lf 128655344124076)) (lf 5436448837) (lf 68726792429645)) (node (node (lf 47832447049751) (lf 13422952464) (lf 47832447049751) (lf 47832447049751)) (lf 12550856883) (lf 14832804051) (lf 2056371)) (node (node (lf 86441664234464075638292494) (lf 12080021539) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 12819325107) (lf 139103322218715) (lf 140203773386943))) (node (node (node (lf 11074117765) (lf 3260721) (lf 11074117765) (lf 11074117765)) (node (lf 127004935774343) (lf 15033172035) (lf 127004935774343) (lf 127004935774343)) (lf 8412634141899923931268) (lf 108203214782563847118569510)) (node (node (lf 82209907356971112272592904) (lf 3375461) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4228259887) (lf 138553901154406) (lf 4228259887) (lf 4228259887)) (lf 8707854109071898083468) (lf 69826438291503)) (node (node (lf 7896026205551489900678) (lf 13423018008) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 101167217803412) (lf 14967038103) (lf 8523800663)) (node (node (lf 53328528793625) (lf 100066832859176) (lf 53328528793625) (lf 53328528793625)) (lf 95509714830349899919687724) (lf 1826911) (lf 8120967233))) (node (node (node (lf 10134610055) (lf 3211583) (lf 10134610055) (lf 10134610055)) (node (lf 10920940888539839889416) (lf 1736904) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 7896134315035445444742) (lf 132506789404901)) (node (node (lf 14161240211) (lf 3244399) (lf 14161240211) (lf 14161240211)) (lf 16040452239) (lf 13893165199) (lf 132507192107217)) (node (node (lf 32437673631771) (lf 100066027552796) (lf 32437673631771) (lf 32437673631771)) (lf 9076653869361651925158) (lf 14295834777) (lf 2039929)) (node (node (lf 123705863938193) (lf 105565196386356) (lf 123705863938193) (lf 123705863938193)) (lf 106115691372719) (lf 140202833862863) (lf 3178761))) (node (node (node (lf 110510650499207) (lf 3342663) (lf 110510650499207) (lf 110510650499207)) (node (lf 8560118005452542083208) (lf 1925332) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 745551) (lf 136905372803241)) (node (node (lf 117108525670533) (lf 3195259) (lf 117108525670533) (lf 117108525670533)) (lf 106114751766673) (lf 132506252353737) (lf 974947)) (node (node (lf 33537050976269) (lf 98966650126366) (lf 33537050976269) (lf 33537050976269)) (lf 136902151184565) (lf 14967087323) (lf 2072701)) (node (node (lf 55528894308389) (lf 13423263798) (lf 55528894308389) (lf 55528894308389)) (lf 4362592305) (lf 6510338081) (lf 3408153)))) (node (node (node (node (lf 106662426886276) (lf 3457321) (lf 106662426886276) (lf 106662426886276)) (node (lf 30239321546759) (lf 12885778496) (lf 30239321546759) (lf 30239321546759)) (lf 1859779) (lf 1062977070778040516)) (node (node (lf 9961593105864873598982) (lf 3162463) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 3288702989) (lf 139653010145376) (lf 3288702989) (lf 3288702989)) (lf 7315497029) (lf 132507057823949)) (node (node (lf 100615985504407) (lf 15771762704) (lf 100615985504407) (lf 100615985504407)) (lf 33538661720085) (lf 14832803989) (lf 8389599349)) (node (node (lf 88521357615255) (lf 1638435) (lf 88521357615255) (lf 88521357615255)) (lf 16845856923) (lf 139103053766813) (lf 1148555359906676926))) (node (node (node (lf 13221798021) (lf 3473717) (lf 13221798021) (lf 13221798021)) (node (lf 819750800968704134) (lf 15435874371) (lf 819750800968704134) (lf 819750800968704134)) (lf 56630687883271) (lf 131407143297191)) (node (node (lf 7674638256168252850312) (lf 3539301) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 7449468967) (lf 16643981419) (lf 7449468967) (lf 7449468967)) (lf 5436465167) (lf 132507192058063)) (node (node (lf 1261025489527685140) (lf 125354526933016) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 34638307581975) (lf 16711868629) (lf 7986667575)) (node (node (lf 53328528777233) (lf 14228455464) (lf 53328528777233) (lf 53328528777233)) (lf 35738356211759) (lf 69825498701911) (lf 3187075))) (node (node (node (lf 13355901063) (lf 3350935) (lf 13355901063) (lf 13355901063)) (node (lf 101716168335525) (lf 15436677222) (lf 101716168335525) (lf 101716168335525)) (lf 14027399367) (lf 136905372803303)) (node (node (lf 29138736029715) (lf 3482023) (lf 29138736029715) (lf 29138736029715)) (lf 26941189333009) (lf 8781650092566125265038) (lf 132507057856689)) (node (node (lf 10404369013426501148690) (lf 14228357148) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 9076653868811560468630) (lf 16711950489) (lf 2056315)) (node (node (lf 123708011454609) (lf 117659824472116) (lf 123708011454609) (lf 123708011454609)) (lf 140200686117039) (lf 140202699612319) (lf 3211535))) (node (node (node (lf 110512261177481) (lf 3293515) (lf 110512261177481) (lf 110512261177481)) (node (lf 368675) (lf 17047388286) (lf 368675) (lf 368675)) (lf 12175328519692063703106) (lf 8855486620552901755048)) (node (node (lf 7822122132367603810436) (lf 3539325) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 132504104607913) (lf 8265082710607389065360) (lf 1007699)) (node (node (lf 85837127663781805736230924) (lf 13423067166) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115288604825) (lf 14967070931) (lf 139105067180253)) (node (node (lf 88253503491431971867082756) (lf 125356540198966) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115691389089) (lf 1013431976714698912) (lf 3244315)))) (node (node (node (node (lf 1409392645) (lf 3195179) (lf 1409392645) (lf 1409392645)) (node (lf 56628540137479) (lf 138551351017536) (lf 56628540137479) (lf 56628540137479)) (lf 125907840344261) (lf 1062977070777794724)) (node (node (lf 113810124972175) (lf 3318163) (lf 113810124972175) (lf 113810124972175)) (node (lf 7315234829) (lf 16107995236) (lf 7315234829) (lf 7315234829)) (lf 14832771277) (lf 132507057627309)) (node (node (lf 100615985488007) (lf 85772107743256) (lf 100615985488007) (lf 100615985488007)) (lf 11363716796102272647188) (lf 52232641470535) (lf 8389566517)) (node (node (lf 8191210140627843072142) (lf 15301640227) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 68723570860085) (lf 123709890863261) (lf 8523849825))) (node (node (node (lf 4764803079) (lf 3408183) (lf 4764803079) (lf 4764803079)) (node (lf 1384489) (lf 1966147) (lf 1384489) (lf 1384489)) (lf 127007486189767) (lf 9076843046387410583718)) (node (node (lf 1812111379) (lf 3178861) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 17046683755) (lf 11879702695) (lf 11879702695)) (lf 7449862223) (lf 132507191861423)) (node (node (lf 88520954929289) (lf 16107372568) (lf 88520954929289) (lf 88520954929289)) (lf 11437512780695877238806) (lf 15101255833) (lf 16712130743)) (node (node (lf 53330676293657) (lf 126455112319016) (lf 53330676293657) (lf 53330676293657)) (lf 34638307647519) (lf 69825364451415) (lf 3260675))) (node (node (node (lf 13745036271623) (lf 3178821) (lf 13745036271623) (lf 13745036271623)) (node (lf 128104984289445) (lf 16644636792) (lf 128104984289445) (lf 128104984289445)) (lf 13490495625) (lf 136904835915945)) (node (node (lf 29138736029701) (lf 3375481) (lf 29138736029701) (lf 29138736029701)) (lf 11215908654132681342992) (lf 1513254010252525584) (lf 1085498367919390896)) (node (node (lf 120409073901723) (lf 126454307012636) (lf 120409073901723) (lf 120409073901723)) (lf 136901614297269) (lf 1117010369560772760) (lf 114248139091603012690067514)) (node (node (lf 303139) (lf 15772057652) (lf 303139) (lf 303139)) (lf 140200551866527) (lf 8265145767599913156766) (lf 3326223))) (node (node (node (lf 42333143965709) (lf 3211601) (lf 42333143965709) (lf 42333143965709)) (node (lf 483375) (lf 15772336214) (lf 483375) (lf 483375)) (lf 1925325) (lf 909419)) (node (node (lf 47830433718291) (lf 3178881) (lf 47830433718291) (lf 47830433718291)) (lf 3691421747) (lf 6107586579) (lf 679987)) (node (node (lf 990879889489084564) (lf 125354929586206) (lf 990879889489084564) (lf 990879889489084564)) (lf 9150449853405433594008) (lf 9224371956933029675162) (lf 139105000063196)) (node (node (lf 125905692598437) (lf 16107618358) (lf 125905692598437) (lf 125905692598437)) (lf 106115624272032) (lf 1053968771944571074) (lf 3359007))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178789) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905692565637) (lf 13087801408) (lf 125905692565637) (lf 125905692565637)) (lf 565315) (lf 107598678058756990325784612)) (node (node (lf 112710479093893) (lf 3490135) (lf 112710479093893) (lf 112710479093893)) (node (lf 1925293) (lf 125359358771296) (lf 1925293) (lf 1925293)) (lf 1925339) (lf 1925347)) (node (node (lf 47830433718279) (lf 9663963152) (lf 47830433718279) (lf 47830433718279)) (lf 12282405043) (lf 14430134419) (lf 2023603)) (node (node (lf 34636696870935) (lf 138549069316126) (lf 34636696870935) (lf 34636696870935)) (lf 4094124083) (lf 68725987057693) (lf 115457101795695841518534718))) (node (node (node (lf 10000343173) (lf 3178801) (lf 10000343173) (lf 10000343173)) (node (lf 127005338443943) (lf 1736899) (lf 127005338443943) (lf 127005338443943)) (lf 125908377247941) (lf 108203214782563847118798886)) (node (node (lf 1187857) (lf 3490145) (lf 1187857) (lf 1187857)) (node (lf 15906218125) (lf 15772467302) (lf 15906218125) (lf 15906218125)) (lf 15906611405) (lf 9298226494919463764140)) (node (node (lf 7895918115861830975622) (lf 100065759117336) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101167217918100) (lf 12618104419007622332438) (lf 8121147479)) (node (node (lf 53328528793629) (lf 16912449571) (lf 53328528793629) (lf 53328528793629)) (lf 33538661785629) (lf 139103053652125) (lf 8389599329))) (node (node (node (lf 10134560903) (lf 3440955) (lf 10134560903) (lf 10134560903)) (node (lf 26940786647049) (lf 16913031292) (lf 26940786647049) (lf 26940786647049)) (lf 127008023109831) (lf 57731273498665)) (node (node (lf 10403111059) (lf 3342701) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 138555109113976) (lf 16040452263) (lf 16040452263)) (lf 14027448463) (lf 9372026984762365821102)) (node (node (lf 6789122479188201341064) (lf 10469269532) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107859607) (lf 16711950549) (lf 16577781943)) (node (node (lf 123708011454623) (lf 138549740404776) (lf 123708011454623) (lf 123708011454623)) (lf 106115691405495) (lf 140202833862875) (lf 3514795))) (node (node (node (lf 22541666230281) (lf 3162439) (lf 22541666230281) (lf 22541666230281)) (node (lf 6789194545579406164104) (lf 15302557796) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 630851) (lf 136904835899561)) (node (node (lf 117110136283283) (lf 3506553) (lf 117110136283283) (lf 117110136283283)) (lf 132503030849681) (lf 132505178579145) (lf 958547)) (node (node (lf 33537319477275) (lf 139648446742556) (lf 33537319477275) (lf 33537319477275)) (lf 136901614297257) (lf 8255168603) (lf 17114816699)) (node (node (lf 29140078370853) (lf 105565330604086) (lf 29140078370853) (lf 29140078370853)) (lf 7084410014100092207262) (lf 1843297) (lf 3227927)))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 1204359) (lf 1204359)) (node (lf 1026919682631049348) (lf 123158187999296) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1614019) (lf 130307766132901)) (node (node (lf 17043571204103) (lf 3440987) (lf 17043571204103) (lf 17043571204103)) (node (lf 1417261) (lf 16107962464) (lf 1417261) (lf 1417261)) (lf 7315529805) (lf 68726792429613)) (node (node (lf 47832446984199) (lf 14228258832) (lf 47832446984199) (lf 47832446984199)) (lf 12282388627) (lf 14295916693) (lf 1859795)) (node (node (lf 86441664369572614550798358) (lf 12214255651) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12819325083) (lf 123709890977949) (lf 1148555360443678942))) (node (node (node (lf 13221601413) (lf 3326257) (lf 13221601413) (lf 13221601413)) (node (lf 100617059360903) (lf 15033983072) (lf 100617059360903) (lf 100617059360903)) (lf 8412670172895966150788) (lf 108203214782563297027211302)) (node (node (lf 6493974569610265067656) (lf 3391845) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3288719375) (lf 139653412798566) (lf 3288719375) (lf 3288719375)) (lf 1695823) (lf 13503516619794991923246)) (node (node (lf 1253401) (lf 14228324376) (lf 1253401) (lf 1253401)) (lf 1499191) (lf 9076798001593970114710) (lf 8523800631)) (node (node (lf 18143888220177) (lf 105564391079976) (lf 18143888220177) (lf 18143888220177)) (lf 95509714830349899516968988) (lf 53332690034775) (lf 1729451534465302592))) (node (node (node (lf 11208351879) (lf 3244351) (lf 11208351879) (lf 11208351879)) (node (lf 10920940892388331929608) (lf 14362935382) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 8486430125394151096454) (lf 136904835916005)) (node (node (lf 7748434236364146507923) (lf 3260783) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8781505959783715618958) (lf 16040845519) (lf 132507192107185)) (node (node (lf 50029725442067) (lf 105563585773596) (lf 50029725442067) (lf 50029725442067)) (lf 9076653869361651925142) (lf 16711852185) (lf 1693419988264583272)) (node (node (lf 123708011454621) (lf 13087703092) (lf 123708011454621) (lf 123708011454621)) (lf 106115691372703) (lf 123710025097375) (lf 3178765))) (node (node (node (lf 110512261111943) (lf 3162443) (lf 110512261111943) (lf 110512261111943)) (node (lf 8560118009301034123400) (lf 1966292) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 876623) (lf 132506789159081)) (node (node (lf 117110136348821) (lf 3219847) (lf 117110136348821) (lf 117110136348821)) (lf 132504104607917) (lf 123709085524113) (lf 974931)) (node (node (lf 85837127537679366701088780) (lf 100066161770526) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 101716973658265) (lf 14832853203) (lf 8389500989)) (node (node (lf 55528088969221) (lf 14228570166) (lf 55528088969221) (lf 55528088969221)) (lf 4362575921) (lf 12986944728738600452128) (lf 3473689)))) (node (node (node (node (lf 1409359877) (lf 3506473) (lf 1409359877) (lf 1409359877)) (node (lf 56628540153895) (lf 15772155968) (lf 56628540153895) (lf 56628540153895)) (lf 1613893) (lf 1062977070778040484)) (node (node (lf 87420906365063) (lf 3211615) (lf 87420906365063) (lf 87420906365063)) (node (lf 7315267629) (lf 126459138850916) (lf 7315267629) (lf 7315267629)) (lf 7315628109) (lf 132507057823917)) (node (node (lf 100615582834823) (lf 136349106503696) (lf 100615582834823) (lf 100615582834823)) (lf 11363464594523139899412) (lf 121510330671253) (lf 8121131109)) (node (node (lf 122606352326807) (lf 1736739) (lf 122606352326807) (lf 122606352326807)) (lf 1126004372998078618) (lf 123709890928845) (lf 1148553160883421374))) (node (node (node (lf 7231862348606289805445) (lf 3506485) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1035923583082487942) (lf 15436636262) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 12027664488512300269574) (lf 9076870068535266394310)) (node (node (lf 7674638256168252833928) (lf 3359079) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228243471) (lf 16644923512) (lf 4228243471) (lf 4228243471)) (lf 6375989319) (lf 132507192058031)) (node (node (lf 1261021641035644936) (lf 126454038577176) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 11437260579116744491030) (lf 14430150809) (lf 17114800375)) (node (node (lf 53330676293661) (lf 117659019165736) (lf 53330676293661) (lf 53330676293661)) (lf 35738356211743) (lf 53332690001951) (lf 3195139))) (node (node (node (lf 13356032135) (lf 3375425) (lf 13356032135) (lf 13356032135)) (node (lf 101716705222823) (lf 1638507) (lf 101716705222823) (lf 101716705222823)) (lf 13490512009) (lf 132506789404873)) (node (node (lf 29139004465171) (lf 3391859) (lf 29139004465171) (lf 29139004465171)) (lf 35737416605737) (lf 1712209) (lf 132507057660081)) (node (node (lf 102815008792731) (lf 117658213859356) (lf 102815008792731) (lf 102815008792731)) (lf 106115288719541) (lf 16711753881) (lf 8523833435)) (node (node (lf 8264866511433774596240) (lf 123157382692916) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200686117023) (lf 140202699579599) (lf 3244303))) (node (node (node (lf 110512261243017) (lf 3342667) (lf 110512261243017) (lf 110512261243017)) (node (lf 483373) (lf 123159664394326) (lf 483373) (lf 483373)) (lf 1695949) (lf 9150634525732254580904)) (node (node (lf 1237015) (lf 3359103) (lf 1237015) (lf 1237015)) (lf 132503030800529) (lf 1728595) (lf 1007667)) (node (node (lf 121506840682645) (lf 14228373534) (lf 121506840682645) (lf 121506840682645)) (lf 136902151184553) (lf 16846151899) (lf 139105000063196)) (node (node (lf 88255274378863047984037892) (lf 126456051843126) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115288670369) (lf 1859683) (lf 3391773)))) (node (node (node (node (lf 2483200005) (lf 3244331) (lf 2483200005) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 139650862661696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 112713432342661) (lf 1892455)) (node (node (lf 113810124955783) (lf 3342687) (lf 113810124955783) (lf 113810124955783)) (node (lf 11879686309) (lf 136354743648356) (lf 11879686309) (lf 11879686309)) (lf 15906513101) (lf 139104127590605)) (node (node (lf 118208171532423) (lf 86871619387416) (lf 118208171532423) (lf 118208171532423)) (lf 11363716799950764670996) (lf 52232641372183) (lf 7852564533)) (node (node (lf 8191210140077751713934) (lf 15435874339) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 35738221977645) (lf 139103322218653) (lf 8523849793))) (node (node (node (lf 4764852231) (lf 3424567) (lf 4764852231) (lf 4764852231)) (node (lf 26940786663461) (lf 1966275) (lf 26940786663461) (lf 26940786663461)) (lf 113812943986823) (lf 9076870068535266164902)) (node (node (lf 5570207763) (lf 3195245) (lf 5570207763) (lf 5570207763)) (node (lf 12819243183) (lf 17047576702) (lf 12819243183) (lf 12819243183)) (lf 6375989263) (lf 140203773452495)) (node (node (lf 101715631349911) (lf 136349643374616) (lf 101715631349911) (lf 101715631349911)) (lf 11437512784544503480342) (lf 16711868617) (lf 17114783975)) (node (node (lf 88521357631633) (lf 11275165736) (lf 88521357631633) (lf 88521357631633)) (lf 69823216672815) (lf 52232909938719) (lf 3285391))) (node (node (node (lf 22541666164743) (lf 3195205) (lf 22541666164743) (lf 22541666164743)) (node (lf 101716168319113) (lf 16913072252) (lf 101716168319113) (lf 101716168319113)) (lf 14027399305) (lf 128108608430249)) (node (node (lf 29139004465157) (lf 3408249) (lf 29139004465157) (lf 29139004465157)) (lf 106114751783081) (lf 123709085573321) (lf 1085498367650955440)) (node (node (lf 981871590655615122) (lf 10469859356) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288719529) (lf 1117015867253129368) (lf 17114833147)) (node (node (lf 319523) (lf 16107601972) (lf 319523) (lf 319523)) (lf 105015642808479) (lf 9371954918371161194654) (lf 3457297))) (node (node (node (lf 9887797121270329483268) (lf 3244369) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 876591) (lf 16107880534) (lf 876591) (lf 876591)) (lf 1695939) (lf 876643)) (node (node (lf 17044108140551) (lf 3211649) (lf 17044108140551) (lf 17044108140551)) (lf 3959857203) (lf 14430150867) (lf 111830139851395718072385586)) (node (node (lf 990879889489084556) (lf 126454441230366) (lf 990879889489084556) (lf 990879889489084556)) (lf 9150418326558640242840) (lf 1810525) (lf 16980476124)) (node (node (lf 99517145063557) (lf 136351656640566) (lf 99517145063557) (lf 99517145063557)) (lf 106115624206496) (lf 1876069) (lf 3408159))))) (node (node (node (node (node (lf 1106053) (lf 3309861) (lf 1106053) (lf 1106053)) (node (lf 125906229436549) (lf 13423345728) (lf 125906229436549) (lf 125906229436549)) (lf 581699) (lf 107598678076771388835266596)) (node (node (lf 918828891648401540) (lf 3539287) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1532079) (lf 126458870415456) (lf 1532079) (lf 1532079)) (lf 1053962173398220994) (lf 2056427)) (node (node (lf 47832447000599) (lf 105562780467216) (lf 47832447000599) (lf 47832447000599)) (lf 12550840499) (lf 14698569875) (lf 2056419)) (node (node (lf 52228882882575) (lf 139648580960286) (lf 52228882882575) (lf 52228882882575)) (lf 4228341787) (lf 12839492372788972978204) (lf 140204578824383))) (node (node (node (lf 11074084997) (lf 3211569) (lf 11074084997) (lf 11074084997)) (node (lf 100616656707719) (lf 14362001475) (lf 100616656707719) (lf 100616656707719)) (lf 125908377182341) (lf 108202919607636519910162470)) (node (node (lf 9346855575561) (lf 3514795) (lf 9346855575561) (lf 9346855575561)) (node (lf 1433647) (lf 16108011622) (lf 1433647) (lf 1433647)) (lf 14832738445) (lf 1957999)) (node (node (lf 7896026205551489900690) (lf 105563317338136) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 828761849185206420) (lf 12618104422856248573974) (lf 8121147447)) (node (node (lf 18144022437905) (lf 17046683683) (lf 18144022437905) (lf 18144022437905)) (lf 68723570810925) (lf 8265136760400524181660) (lf 8389599297))) (node (node (node (lf 11208302727) (lf 3244349) (lf 11208302727) (lf 11208302727)) (node (lf 10920688686960707141640) (lf 17046683715) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 127007486173319) (lf 66527500754985)) (node (node (lf 14161207443) (lf 3162479) (lf 14161207443) (lf 14161207443)) (node (lf 12819226767) (lf 139654620758136) (lf 12819226767) (lf 12819226767)) (lf 14966972615) (lf 9372022478413690945710)) (node (node (lf 1269787) (lf 92369446043676) (lf 1269787) (lf 1269787)) (lf 105015642742935) (lf 15101239449) (lf 16577650871)) (node (node (lf 106113677893785) (lf 139649252048936) (lf 106113677893785) (lf 106113677893785)) (lf 106115691405471) (lf 123710025195679) (lf 3547567))) (node (node (node (lf 9740061023700435124228) (lf 3211591) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8560118009301034123428) (lf 15436775526) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 745549) (lf 128108474212521)) (node (node (lf 117110136316053) (lf 3539321) (lf 117110136316053) (lf 117110136316053)) (lf 106114751766697) (lf 132506252353741) (lf 958515)) (node (node (lf 33537051025429) (lf 10603487262) (lf 33537051025429) (lf 33537051025429)) (lf 106115288703145) (lf 6376087579) (lf 16846119099)) (node (node (lf 55528357437477) (lf 12214362166) (lf 55528357437477) (lf 55528357437477)) (lf 9371806279240076607646) (lf 6510338141) (lf 3277079)))) (node (node (node (node (lf 1597575) (lf 3375401) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 125357211287616) (lf 1368103) (lf 1368103)) (lf 1630403) (lf 128108474179749)) (node (node (lf 25840603766799) (lf 3539291) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288703013) (lf 136354475212896) (lf 3288703013) (lf 3288703013)) (lf 5436448781) (lf 13429788191944845393964)) (node (node (lf 84023517546408279781031942) (lf 117657408552976) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 837769598330101906) (lf 117112149942421) (lf 1859763)) (node (node (lf 86441664369572614550798350) (lf 12885426211) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 16845889723) (lf 139103053766869) (lf 1148555360443678910))) (node (node (node (lf 11074183301) (lf 3375413) (lf 11074183301) (lf 11074183301)) (node (lf 127005875364007) (lf 15301640259) (lf 127005875364007) (lf 127005875364007)) (lf 1630279) (lf 128108608413863)) (node (node (lf 7674638247921714299016) (lf 3457381) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 7449485359) (lf 1966187) (lf 7449485359) (lf 7449485359)) (lf 5436465223) (lf 13503584176538449985582)) (node (node (lf 13745439023113) (lf 117657945423896) (lf 13745439023113) (lf 13745439023113)) (lf 34638307680295) (lf 15101255893) (lf 7986798679)) (node (node (lf 35736342732825) (lf 13087604776) (lf 35736342732825) (lf 35736342732825)) (lf 1564735) (lf 53332690034719) (lf 1729451534465105984))) (node (node (node (lf 13355835527) (lf 3277119) (lf 13355835527) (lf 13355835527)) (node (lf 10920940892388331913224) (lf 15034024032) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 8486466157489704943750) (lf 128108608659657)) (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (lf 1450033) (lf 14966972559) (lf 132507192074417)) (node (node (lf 50031738740763) (lf 13087506460) (lf 50031738740763) (lf 50031738740763)) (lf 9076626847213796245654) (lf 16711950537) (lf 16712016057)) (node (node (lf 106113677861009) (lf 13423247412) (lf 106113677861009) (lf 106113677861009)) (lf 140200686117047) (lf 140202833862815) (lf 3244301))) (node (node (node (lf 110510650499205) (lf 3195211) (lf 110510650499205) (lf 110510650499205)) (node (lf 8560118009301034107016) (lf 16644735096) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 745539) (lf 136904835670185)) (node (node (lf 117110136283269) (lf 3391869) (lf 117110136283269) (lf 117110136283269)) (lf 132503030833297) (lf 132505178546321) (lf 974899)) (node (node (lf 85837127663781805736280084) (lf 105563719991326) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614280873) (lf 16846135515) (lf 8389369917)) (node (node (lf 55528894341157) (lf 117659958689846) (lf 55528894341157) (lf 55528894341157)) (lf 11806208975238779502624) (lf 15101321377) (lf 3490073)))) (node (node (node (node (lf 2483101701) (lf 3522857) (lf 2483101701) (lf 2483101701)) (node (lf 56627600613383) (lf 16107700288) (lf 56627600613383) (lf 56627600613383)) (lf 55530505150469) (lf 1044961022799544484)) (node (node (lf 96216999387271) (lf 3244383) (lf 96216999387271) (lf 96216999387271)) (node (lf 7315234853) (lf 15301697636) (lf 7315234853) (lf 7315234853)) (lf 7315496973) (lf 139104396091597)) (node (node (lf 100615985488019) (lf 138548129792016) (lf 100615985488019) (lf 100615985488019)) (lf 11363716799950764785700) (lf 990909030104334484) (lf 8121131061)) (node (node (lf 7010483411371519295630) (lf 14362001443) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 35738222026781) (lf 139103322218709) (lf 9408965512754617893054))) (node (node (node (lf 1105927) (lf 3522869) (lf 1105927) (lf 1105927)) (node (lf 1035927981128999046) (lf 876611) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 12027736546106338197510) (lf 9076870068535266394278)) (node (node (lf 1204243) (lf 3457383) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 16912449643) (lf 7449600047) (lf 7449600047)) (lf 7449731143) (lf 140203907735759)) (node (node (lf 1261025489527685128) (lf 10201423896) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 11437512784544503578662) (lf 15101255881) (lf 16712130791)) (node (node (lf 35736342700049) (lf 123156577386536) (lf 35736342700049) (lf 35736342700049)) (lf 34638576148511) (lf 53332689936415) (lf 3227907))) (node (node (node (lf 7305658333200028598407) (lf 3522881) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716168335497) (lf 1925320) (lf 101716168335497) (lf 101716168335497)) (lf 14027399365) (lf 132506789404841)) (node (node (lf 15944596496389) (lf 3539315) (lf 15944596496389) (lf 15944596496389)) (lf 26941055115281) (lf 53331750412305) (lf 1085498367919587536)) (node (node (lf 120407194837147) (lf 123155772080156) (lf 120407194837147) (lf 120407194837147)) (lf 101717107974313) (lf 1008923978503880856) (lf 8523833403)) (node (node (lf 8265006124671624773784) (lf 125356405981236) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 105015911309471) (lf 140202699579551) (lf 3260687))) (node (node (node (lf 7379382255801213173892) (lf 3539277) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 876589) (lf 125358687682646) (lf 876589) (lf 876589)) (lf 1679555) (lf 1925227)) (node (node (lf 17044108140563) (lf 3383707) (lf 17044108140563) (lf 17044108140563)) (lf 132504104607889) (lf 6107619411) (lf 811091)) (node (node (lf 720662262378037388) (lf 117658348077086) (lf 720662262378037388) (lf 720662262378037388)) (lf 136901614182553) (lf 14967070875) (lf 16980590828)) (node (node (lf 99517413531813) (lf 12214689846) (lf 99517413531813) (lf 99517413531813)) (lf 869299194036617376) (lf 6913040483) (lf 3490077)))) (node (node (node (node (lf 4630683653) (lf 3260715) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 1638467) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 125908377215173) (lf 57731273252903)) (node (node (lf 113811198828687) (lf 3375457) (lf 113811198828687) (lf 113811198828687)) (node (lf 15906250925) (lf 138553766936676) (lf 15906250925) (lf 15906250925)) (lf 14832738501) (lf 139104127590573)) (node (node (lf 118209782210711) (lf 10200834072) (lf 118209782210711) (lf 118209782210711)) (lf 101716973740181) (lf 12618104422856248672326) (lf 2023543)) (node (node (lf 1318945) (lf 1925155) (lf 1318945) (lf 1318945)) (lf 35738221977629) (lf 139103053717709) (lf 8523817057))) (node (node (node (lf 2617434119) (lf 3473719) (lf 2617434119) (lf 2617434119)) (node (lf 22542605918217) (lf 16643981379) (lf 22542605918217) (lf 22542605918217)) (lf 127008023060679) (lf 9076870067985174806694)) (node (node (lf 10134659219) (lf 3244397) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 16644964472) (lf 16040468655) (lf 16040468655)) (lf 14027448519) (lf 140203773452463)) (node (node (lf 10805780629) (lf 138548666662936) (lf 10805780629) (lf 10805780629)) (lf 93696104730988573316399126) (lf 14430052505) (lf 17114783959)) (node (node (lf 106113677910173) (lf 15771959336) (lf 106113677910173) (lf 106113677910173)) (lf 69823216672799) (lf 52232641437727) (lf 3293443))) (node (node (node (lf 13745036271621) (lf 3227973) (lf 13745036271621) (lf 13745036271621)) (node (lf 128105521160357) (lf 17047289982) (lf 128105521160357) (lf 128105521160357)) (lf 15638012041) (lf 136905372803301)) (node (node (lf 10182836931262867980292) (lf 3424633) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 132503030849705) (lf 132505178595529) (lf 1085497268139327664)) (node (node (lf 981886983818403986) (lf 16107405340) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115288719513) (lf 1117015867118911640) (lf 16980599003)) (node (node (lf 417827) (lf 136351522422836) (lf 417827) (lf 417827)) (lf 140200551833775) (lf 9371954918371161129118) (lf 3522833))) (node (node (node (lf 86321394720901) (lf 3359063) (lf 86321394720901) (lf 86321394720901)) (node (lf 10994736881380318609442) (lf 136353804124246) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 1794255) (lf 1007723)) (node (node (lf 30238650343447) (lf 3309953) (lf 30238650343447) (lf 30238650343447)) (lf 3557187603) (lf 14698586323) (lf 2056439)) (node (node (lf 990878240020267148) (lf 15771877406) (lf 990878240020267148) (lf 990878240020267148)) (lf 9150449853405433495704) (lf 53332555816989) (lf 2089087)) (node (node (lf 125906229469349) (lf 138550679928886) (lf 125906229469349) (lf 125906229469349)) (lf 869299194036617376) (lf 59930162274341) (lf 3440927))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x258233fc67f0eb5 0x1c141a8475b8b46 0xc141a643498692 0x2b2e0fe832a86a3) (w 0xf4c1454acd81d2 0x23c44564acf8792 0x149c3768520915b 0x1fa43e4887f0a43)) (q (w 0x16d4568c1370a4f 0x2b56251808695a7 0x21fa56bc5b50a41 0x1be419d487f91ee) (w 0x23dc41c4ad98c52 0xce456ec7e915b7 0x23ba56fc2fb0266 0x84419b48ef91e2))) (q (q (w 0x20740fa827f077a 0x1edc3d987b9100a 0x2b8639680050f62 0x18da571c2cb0141) (w 0x2ba572c7050e1e 0x2b9e24380890132 0x2ba638187090f19 0x2bae291887f0fd1)) (q (w 0x2bb637786fb0a45 0x42c577c2fb0671 0x2bce3ae877495e3 0xc6247ac8f711e9) (w 0x1b941cf8af581b2 0x40456b4af78df6 0x278434889d695af 0x1a445324af993ba)))) (q (q (q (w 0x1dd257dca6d14e2 0xda44d64afd8dfe 0xf441454aff86da 0x17dc3114b01878e) (w 0x273c2a489d09607 0x15245044b0593be 0x2c2650c8b07940e 0x2c2e2a685551495)) (q (w 0x2c2c52d854b14dd 0x24ac2a4892c961b 0x2c46586893d161f 0x27423fac8f10fe9) (w 0x1de2589c9cf0a96 0x1a445794b158eba 0x271c4e289b9162f 0x23b44374b199382))) (q (q (w 0x224446788c09637 0x7440e089789123 0xdb41b889c29183 0x293c2a58a62963b) (w 0x15442a38a4a963f 0x1e4258fcb1f1643 0x234c4414b2387aa 0x2b6c4174883916e)) (q (w 0xf3c358878e964b 0x26043a28b278eba 0x25b44be8985130e 0x1d041f0834c9653) (w 0x281c2a58a089657 0x26b41b189e4965b 0xd7c1b989aa86c7 0xd74493436386c6))))) (q (q (q (q (w 0xd8e1b189251242 0x2792452c8a71149 0x249a595ca1d1656 0x2bfe57f892106ce) (w 0x2c744d4837713bd 0x2c763ae877686ef 0x2cbe4f5854b13d9 0x2a123dec7bd0fad)) (q (w 0x2b6c42a47d78c86 0x2cce38283249663 0x100259ac2e70515 0x20e419b4b3785e6) (w 0x2cee17d831a9673 0xc5618e86e70629 0xc764ef80e714dd 0x1dda59ec6910ef9))) (q (q (w 0x1f143fb4b3f8e16 0x208444d88728f8b 0xa2a3fbc27f08e6 0xc925a0c6830d72) (w 0xfe25a1c0e50612 0x11040094b4585e6 0x2d1e0fb832a8883 0x208e13f87c31045)) (q (w 0xfe25a4c7410699 0xa2a5a5c1f7159e 0x2d361ec83df0d32 0xa2a5a7c72b158d) (w 0x23643f24b518ec2 0x2d4e14e828a8fcb 0x4a5aac8f11061 0x1a5c3be4a419482)))) (q (q (q (w 0x229c41a45a58b4a 0x2d662d18b1496af 0xd225adc30d0025 0xf641454b5d8442) (w 0x2d7e39a875087b3 0x11025b0c36f0ea1 0xbcc1374441881e 0x2d96344877c96c7)) (q (w 0x22d246fc8e111bd 0x7040a24b6791ee 0x2086410827e828b 0x9b25b4c5971629) (w 0x1de25b5c65d0456 0x2d6c1a74b6d8b3a 0x2d6e11487450886 0x2dbe17381f704dd))) (q (q (w 0x1b7a5b8c2f307fd 0x4a5b9c69905d2 0x16140b9497192e2 0x2dde3a3834e96eb) (w 0x2de633682f304d9 0x29325bdc1c70801 0x28225bec4450876 0x107c30b4b7f8f52)) (q (w 0x91e16782469703 0x20f25c1c75d0f19 0x23643db483d91c2 0x2e16002881d11c3) (w 0x11cc00288e110e1 0x2e1e17d831691c3 0x184a5c4c5491255 0xbec19b4b8b8d3a)))))) (q (q (q (q (q (w 0x1f063e187c0971b 0x1c42066c3090199 0x229c44247c38616 0x9225c7c841110b) (w 0xc2c1454b9183d6 0x2e563af87109727 0x121a5cbc3c507f5 0x1b7436c84bf0d36)) (q (w 0xa7c36b4b99881e 0xdd41f24b9b8dba 0x2e7e2948794973b 0x2bc25d0cb8f0a41) (w 0xe2c3884af18e66 0x2e8e160837507ca 0x2e9636b8b9b0d49 0x176c2b98ba30ea1))) (q (q (w 0xb04119878d098e 0x2e743a8457380aa 0xb0411985730eca 0x1ea450b457380aa) (w 0xa2c3a882551732 0x15411986870ec6 0x114c36e8a6c973b 0x2e641454ba38a92)) (q (w 0x2e8c12a8750974f 0x2e743c684c70896 0x8cc2b983d507b6 0x1542f2840f0582) (w 0x95411945738a32 0x1d445d18b9d8576 0x15cc3ca84c70896 0x15ce28c8055081e)))) (q (q (q (w 0x152422986d714d9 0x112c1458ba3053e 0x1e3c26386870eca 0x1d425d4c40f0f2a) (w 0x15cc1178ba90686 0x18bc02a87370a32 0x2e9a2b9c6310c66 0x8cc3b1876504aa)) (q (w 0xd0c5358a6d0f1a 0x2e7c29985290582 0x1d94145452980aa 0x2e6c3c682bb174f) (w 0x112c25f84c70dba 0x298453d8a7d0a92 0x103c2b987510a52 0x18cc31780550e6e))) (q (q (w 0x15ce5c7833a8a53 0x2ea608382fb0a42 0x2b4a5d5c72b0b66 0x152452f4ad38202) (w 0x1e6c5d7ca73175b 0x2ece067817e9763 0x292a3f8c7c70fe1 0x2ede21f8bb58a66)) (q (w 0x12294c5291761 0x2ce23dbc7b90f6e 0xaec1fc47b98f92 0x13cc36b4b398582) (w 0x1b7424e86a49763 0x135436e4bb98db2 0x2ef60aa81989777 0xd325dfc065026d))))) (q (q (q (q (w 0xc8a5e0c22f1726 0x1f1c40b4bc3860a 0x210e3e38842902f 0x20da5e2c2250515) (w 0x2e1413f47c78f8e 0x207640e827e906f 0x11ca5c2c3af0f2d 0x1d843e1487190e2)) (q (w 0xaec12a828b0466 0x15ea5e3c6dd1736 0x2f263b185d302ae 0x20c641888f10fd5) (w 0x1d425e5c02f0649 0x3241874bcd86ea 0x2f3e17c83288193 0xd425e8c35b1785))) (q (q (w 0x1a7c30a4bd386b6 0x1cb407f833c97ab 0x6ec0d8894c97af 0x2f6e56e813697b3) (w 0x1ec63d987b10009 0x204a3d9c3bf17ad 0x2f5e3f6881391a6 0x1e3a5eec5730a49)) (q (w 0x1a1c5d34bdf879e 0x2f860818136974f 0x2b4a5f1c1c307ed 0xc2c1ca4ad38356) (w 0x1ccc1da833c97cb 0x2fa63ae878e97cf 0xcd619e86ef0669 0x285a19ec10112d9)))) (q (q (q (w 0x152422584bf0dba 0x1542078a090a66 0x2fb62a4844a97d7 0x2df45db840f14c2) (w 0x1e8c5614b7d80aa 0x2e8c22584bf0dba 0x2fa45f58b7d0a32 0x15420782c10576)) (q (w 0x2df631787370c66 0x2f1c384850b0ef1 0x112c24084bf14b2 0x14642f2840f0aae) (w 0x1e8c5394bb780aa 0x18c45db8549178f 0x2df4119834317d2 0x18cc317875100aa))) (q (q (w 0x18c63a58b090e6e 0x1b745d184bf0895 0x16cc5614b7d881e 0x1ccc2638ba91706) (w 0x2e8c4fd89dd0896 0x14645be842f081e 0x8a41b782551747 0x18cc02a820f0c62)) (q (w 0x18bc39b8751161e 0x2ede2a48a608c63 0x2df453e4beb887e 0x2fbe2998a4c96fb) (w 0x18c45f58bf19496 0x2df65d18b7c8c63 0x2df25d1c2fb0675 0x2fac5254b7d8a66))))))) (q (q (q (q (q (q (w 0x27b44e88a731756 0x8cc1608be916fa 0x2f341b58361173a 0x1cdc21787510c62) (w 0x18cc3178055041e 0x152452c4631961e 0x2ea63998ba896fb 0x1d425d5c4270c2d)) (q (w 0x14a45384bcd86b6 0x2fce1f0879697d7 0x2faa5fac0db0271 0x20e419d4beb8c62) (w 0x20e607f87c98f92 0x2d5e3f78b570631 0x33c28b4bf78dc2 0x26d42d989c697f3))) (q (q (w 0x1404186871097f7 0x2ff61ed8796861b 0x18c421d852914b9 0x103c2998bec8a53) (w 0x1545f585290c63 0x2fae47b880e8a53 0x1c425eec73317b9 0x22521c9c3930722)) (q (w 0x2c6e2e184731636 0x2825f6c76517f9 0x2c2c29440a18586 0x2ff603289108a53) (w 0x112c5ffc54f14c5 0x2e7c3ca84c70c62 0x15420782330582 0x2a342a28a6c9803)))) (q (q (q (w 0x1a1c3b18ba71732 0x301659283189807 0x1e34263854f0895 0x2e7460082251806) (w 0x18cc39b862f0a52 0x18c45318055081e 0x2e74601878d098e 0x14a4600822500aa)) (q (w 0x300e39b862f0c66 0x2a32603c5c914c5 0x1d8c5d38b990a72 0x14cc603878d0d0e) (w 0x2e7460082251806 0x18cc31780550e6e 0x2e6c54645398a52 0x131c22584530a9e))) (q (q (w 0x2e7c3c78795174e 0x1cdc29c822f0686 0x18cc3178055081e 0x18bc39b87510a52) (w 0x10ec3188a728a73 0x14e629c805514be 0x922317c4a10c29 0x1be43014631902e)) (q (w 0x1b625cfc31b173b 0x28a600c6dd093a 0x10ec2ab40a38586 0x1bdc31142c3888a) (w 0x2fc0794c038a4a 0x10041758ace980f 0xa741914c0987f6 0x302e14f87770e16))))) (q (q (q (q (w 0x1cdc32685f90c75 0x240038124981b 0x304635f828a981f 0x2f2e1828bcb17a1) (w 0x304e200829d0655 0x242a60ac54314b5 0x15145254c1780ca 0x306e08089749833)) (q (w 0x2172595cb2b12dd 0x404595485d91da 0x82c1914b2b81ea 0x100260ec283060e) (w 0x1541a74c1f839a 0x13243624c2180a6 0x309637b86289847 0xa2a613c5f90c6d))) (q (q (w 0x100417682e3172e 0x295c3348ab0972f 0x22c645388b09853 0xfec20082ed1601) (w 0x22de46988b69857 0x29b245acbeb1169 0x26125f5ca4b0cd2 0x30b65408ac90b82)) (q (w 0xc92457c8d3115d 0x10bc31d4c2f8e16 0x30942924c31841e 0x30ce1e2828a984b) (w 0xd2a61ac1550729 0x2ca61bc741079e 0xcaa61cc1d305d6 0x5ea61dc025004e)))) (q (q (q (w 0x191c5294c3d82aa 0x31063898a70987f 0x29c2621c6910eed 0x33c1954c458f32) (w 0x2d4e15e8b52988f 0x1004192832b060e 0xa601486169893 0xc8a625c7070f1d)) (q (w 0x1c3c1934c4d8e1e 0xafe15f878e989f 0x314633084eb0db9 0x12629c4a90111) (w 0x85455447c18f82 0x315e3a1863a98ab 0x29aa62cc6491535 0x42c4c04c5b81ce))) (q (q (w 0x2540594c5d93f6 0xf661ef83d898bf 0xd2a630c6a70f1d 0xf7c3c78c63858a) (w 0xd3a632c7410eba 0x319e18283510582 0xd42634c5f70c49 0x216442b4c6b8e8a)) (q (w 0x31b615d834890af 0x18a2637c3d906a1 0x1d046374c718bee 0xf3c3a0835098df) (w 0x31ce5d3878e86a3 0x49a458c8b10fdd 0xffa093c12b001a 0x3ca095c1c51602)))))) (q (q (q (q (q (w 0xd2a63ac00d000e 0x106c3094c7780a2 0x31b41ff4c798d26 0x21644014c6d8796) (w 0x2d3e3928b4e9007 0x2e9a63dc7a714b9 0x31f63ca87910d72 0x31fe4c2810b13fd)) (q (w 0x1e42640c2ed0801 0x320e5d3828b07b6 0x312438586810eed 0x1e52624c3fb064a) (w 0x27d23c9c7930dfe 0x82a3cac97d0216 0x2b8a642c02b0542 0xb456a4ae389a2))) (q (q (w 0x28e02680a295ab 0x1da2050c04d0141 0x1a0c36347698d0e 0x113e207844e8d8f) (w 0x1132361c6830d85 0x104c2fd444d881e 0x112e207844a8bf7 0x10b2284c4110a11)) (q (w 0x1034214442d881a 0x10ae206842a8853 0x1a82362c6830d89 0x1a0435146a18d02) (w 0x1a9634086a48d47 0x3225e9c73b17a5 0x1cec5e640c98722 0xd461aa83508723)))) (q (q (q (w 0x1a3a5e6c6831845 0x77410f468f8cf2 0x8760ee821c843f 0x10da21ac4070869) (w 0x76c0f94437880e 0x1abe33d86ae83e7 0x1ab220cc4050831 0x76c0fa46ad8cf6)) (q (w 0x2cee38b8b3a83eb 0x2dba5b5c06d16d5 0xd6c5e54b6f86ce 0x2f9e0858be69797) (w 0x2e625e0c7451781 0x41c5954285850a 0x2d6e2078b5a9657 0x2b82573c00f15cd))) (q (q (w 0x1efc0024ae183b6 0x1ed63da80048f7f 0x9fa002c7bb0009 0x206c13f47bb9032) (w 0x9fe40f827e9033 0x11ca1c4c8450711 0x21bc239481b90da 0x21164398472903f)) (q (w 0x1262239c87508e5 0x22242b4449990ee 0x21be445856890db 0x15a2439c88f0ad1) (w 0x235437e4569911a 0x1bf646b86fc90eb 0x1fea33fc8eb0cfd 0x23dc43647fb91ee))))) (q (q (q (q (w 0x21be478886e90db 0x1f7243ac8f110e9 0x229c3f747dd91a6 0x200645388008fdf) (w 0x1f7a3fcc8590ff1 0x23a43e847df90b2 0x202647488088fa3 0x224a42cc8e910c9)) (q (w 0x23a4463486591d2 0x1eee47487ba90ef 0x22f240dc8e91035 0x23b43da488991da) (w 0x206647688188f6b 0x19fa40fc8ed103d 0x236442f467f91da 0x222e46788cc90bf))) (q (q (w 0x21a2415c8cf1055 0x233c0024869919e 0x9fe467827e800b 0x21823ecc89b0fb1) (w 0x226c3df48619136 0x211644d88448f7f 0x21223edc8530fb5 0x214c416484990a6)) (q (w 0x11f623e8012905b 0x4a208c4110025 0x2644009440d881a 0x100e201801290a7) (w 0x4a207c40f0025 0x11dc00944138826 0x120e241801288ef 0x4a446c9af0025)))) (q (q (q (w 0x2884009488f9462 0x226e51280129127 0x4a453ca050025 0x292400948bd948a) (w 0x233651e8012918f 0x4a467ca290025 0x28d400948d393d2 0x235e494801291ab)) (q (w 0x4a46cca2d0025 0x242400948e9939a 0x4e4a7801291d7 0x121a008c011090d) (w 0x3c243400b8016 0x121e5e08348801f 0x2b9a476c3671695 0x7ac5cf48f1800e))) (q (q (w 0x2bc459883ee91ef 0x7ac3044909876a 0x253e3248a509253 0x2c00780111481) (w 0x42c19c4991956a 0x1d1431d49af876a 0x3a4f4c229139b 0x2bc2502c5c50b96)) (q (w 0xc241934a21877e 0xf645a44a2583fe 0x28b638a8a649453 0x19e414a84930fed) (w 0x1b62518c6030c0a 0x28f632b8a358d62 0x2e0c3c882c907c9 0x16f44224a458eba)))))))) (q (q (q (q (q (q (q (w 0x7f419345bf8b7e 0x1e9c3d08ac8908b 0x2b9e3218aa69493 0x2cc63898715153d) (w 0x2d2e38a871713ad 0x2e9a484c39f1211 0x1e3c31b8695044a 0x17e439e86b1147a)) (q (w 0x22bc3014b998cc6 0xbac6194b9f9066 0x2f0620083fb05c2 0xc8a611c4150a2d) (w 0x30741838c87805e 0x302c15e828b183b 0x3226624840107f6 0x322e25282a30d41))) (q (q (w 0x1c143bb87790646 0xa7c5a84c8d8dfe 0x1e425a8c77d0ef2 0xa8c1054c8f8eba) (w 0x1c2c1918325005e 0xc92648c77d0ef2 0xa2a60ec307183a 0x2d2175c2eb05c2)) (q (w 0x78c642824f00b2 0x3e43db4c938476 0x325e06b8138992b 0x30d264cc21518d1) (w 0x3e44704c9b860e 0x7740ed8248993b 0x43c00287e6993f 0x3e418183389943)))) (q (q (q (w 0x47c1e6834c9947 0x32963a3830506aa 0x329e39f85d7191d 0x2c72654c73f191d) (w 0x291c3008cab8d12 0x32b6202840b145e 0x32be50083d512d9 0x32bc1e683cf130d)) (q (w 0x25940e48918995f 0x32ce1aa8bc29963 0x1de265ac6fb0671 0xf546544cb78ec2) (w 0x143f04cb98bae 0x128e25180889977 0x106265ec0ff026d 0x1c54300860303da))) (q (q (w 0xca4019842a997f 0x145c38585310942 0x168c07687790efa 0x3440994cc189fa) (w 0x12943bc4cc381f2 0x12942c78990998b 0x331e3ae8b1d0ef2 0x229a664c0d10f7d)) (q (w 0x332e005800f0022 0x231a666c2130675 0x333e55e800b001e 0x1be03f806f0169) (w 0xff203fc06b18bd 0xd541a64c5f87aa 0x17407e813699a3 0x784301899a99a7))))) (q (q (q (q (w 0x40c64a4cd583b6 0x335e2988a5e992b 0x213a66cc0ff0671 0x336e1c183c304fe) (w 0xff266ec5f7043d 0x14c45034cdf875e 0x1bc03f8a4099c3 0x29bc2988a7e80ff)) (q (w 0x339634c8b1c99c7 0x9de13b827d05b5 0x32a213ec0fd11c1 0x238658e8699159e) (w 0x92a673c0cf0271 0x1fc402e8137007e 0x1a645674ce9902e 0x33b61f08ca899d7))) (q (q (w 0x209a677c1bf18bd 0x33c616d868f1112 0x1a3a679c295091a 0x123467ac81b1176) (w 0x92a67bc679052a 0x10641548cf980c6 0x230c416886105b6 0x17fc249868f118a)) (q (w 0x19e467a45ff852a 0x33ee660897499eb 0x33f634c8b0107f9 0x209267fc29519e9) (w 0x1822680c2db0f76 0x206c43c4d03803e 0x102c65f481b89b6 0x136c43d885d103e)))) (q (q (q (w 0x1be411e8336903f 0x239c42186010c12 0x1a3a43cc8dd115a 0x1f044314d05852a) (w 0x101400f8d078832 0xc141aa83249a13 0x2c742988a729a17 0x19f465f4d0d8d12)) (q (w 0x21744448d05103e 0x2e0a687c4db10f6 0x27d450087430d62 0xf84647474393f6) (w 0x1d1c2988a731a23 0x4dc120833a9a27 0x4e268ac7f11086 0x18c3048d17803e))) (q (q (w 0x3e408187b503da 0x32fc37c8d151a33 0x21744448d0519aa 0x136c687887b08de) (w 0x22b447387f10e2a 0x27ea687c72711ba 0x346e50089f911c2 0x2c6c44c882b04ed)) (q (w 0x78c5e742778b86 0x22b430188751a3b 0x348633e86029a3f 0xc1438886b10bf5) (w 0x13f43ae873f1706 0x285c50a89e5143a 0x32645084d239412 0x1cfc5c186a70d62)))))) (q (q (q (q (q (w 0x2972692ca17143a 0xf3c1fc4d278a62 0x2c6a695c3551a53 0x317c4b6427d84fa) (w 0x32bc1fb83551402 0xaac15483349637 0x7740ed824a9a5b 0x34c60e18c5e9a5f)) (q (w 0x28cc34486b10db5 0x28ec52386270c02 0x22b420384050816 0x189e46d8b6711ba) (w 0x29ca65dccbb01bd 0x34ce4ba895319de 0x33761258cdd0c09 0x34d64b785d71439))) (q (q (w 0x2ca23a1c74313fd 0x1043144d37994a 0x25bc6768a1c8083 0x33b63a18d371436) (w 0x34e615782a918d1 0xc043da81031a29 0x34ee16d8d01104e 0x1e4c56086b11555)) (q (w 0x349450d4d3d9952 0x180c45788e29a4b 0x1c5439185f70e9a 0x2aec69589f69a7f) (w 0xd5419549f79426 0x2684470898e9a83 0x23864cf89a5134e 0x31a4682823d1a7d)))) (q (q (q (w 0x34e42e186af08ce 0x1c543a688db16ce 0x12ec3114d438e46 0x21dc6a2cd43096a) (w 0x209c412888910ca 0x236c5b38d3905b6 0x1c5439185f70e9a 0x7b420b860490cb)) (q (w 0x170c44b82770f6e 0x351e682887884ef 0x1be413b840508ca 0x328c19a83370206) (w 0x20ac16d82ab0552 0x170c44a88991112 0x237445688e71086 0x34546828d1884ef))) (q (q (w 0x340441383011112 0x11bc415c7f105b6 0x341465f4d1988ce 0x7b43e08863118a) (w 0x180c2ff86049a93 0x40c37c8d490bff 0xaa46518335066e 0x239c40b88430556)) (q (w 0x1c9c3a688dd115a 0x11c468c4d498e2a 0x9dc23784671a92 0x1d3446e88ad11ce) (w 0x351a13bc7150e4e 0x4e43e08d09118a 0x328c3f8824503da 0x1be42ff88e71086))))) (q (q (q (q (w 0xaa419a83370206 0x11a4236882b0556 0x205c456827708c6 0x1d3447388dd1086) (w 0x1c544328ced0e4e 0x106213bc5ab11c2 0x18c68b446d90c6 0x20ac2338d069057)) (q (w 0x170c2318d0690cb 0x20ac3e0889d10ca 0x1be42058d1501f2 0x33a445686030c12) (w 0x1d3447388dd0fe2 0xa3c69f8ced0e4e 0x238438a8277052a 0x2e43e042778b56))) (q (q (w 0x9140f68139026e 0x2276415841890cb 0x11cc42f88650c12 0x286a651ccf510e2) (w 0x35043a14d179a46 0x1edc41482db1a72 0x4e409b80cf0172 0x34660f1824503da)) (q (w 0xebc3a1835507f1 0x10d435781890c56 0x216443b80bb0122 0x209c41287b50fa2) (w 0x18ae47082cf05b6 0x1d0a42ccd2b1591 0x9043158d391a16 0x4cc09b80cf00c6)))) (q (q (q (w 0x105c66e462b99a6 0x20943da880900c6 0x29ca20bc2db104e 0x1d0c1a88cd799ae) (w 0x3d407b84171a72 0x334c6518d190c56 0x205c40188ad16ce 0x239c46e88db0fe2)) (q (w 0x27dc47087150e9a 0x144c3be4417859e 0x82c1e782a314e6 0x342c19183f9005e) (w 0x1d0c182835510b2 0x34ac4f3462b8e46 0xbc1054859948e 0xc141aa8d0b0646))) (q (q (w 0xa3c69f87431947 0x216420b828d052a 0xb3c11d8d170c56 0x1be412285fe882f) (w 0x205c68a88ad026e 0x1d3447388dd0fe2 0x16dc20b872701fe 0x17ac38a82770b5e)) (q (w 0x1eac3d2879f0b56 0x105e01f804084ef 0x222444588971a89 0x43c3f187e70fca) (w 0x4dc09c80b9082e 0x239c46d87f116ce 0x33b439185f70e9a 0x2aa2ffc5ab0e2a))))))) (q (q (q (q (q (q (w 0x1ed43de801b0126 0x335a3a1c8951132 0x5ac1c483af1a7a 0x24c6a183010156) (w 0x1f5445f88cb103a 0xb5c2d587b71976 0x15942b3847111be 0x239c3ef87430b86)) (q (w 0xb4c38a87270e9a 0x24c3ed88c482d7 0x6c30480ab0d1e 0x119c0b581ed003e) (w 0xb4c16b87430b86 0x237445688e70fbe 0x5ae38a87270e9a 0x290c50f8d0d0c01))) (q (q (w 0x34f2238c4050816 0x22fc6828879075e 0x342466b801b0f6e 0x12ec25e8c990156) (w 0x3e4238816b08c6 0x2d9c09b81390206 0x236c3f887df115a 0x1c9c3a688e711ba)) (q (w 0x238438a83110bfe 0x280a0b5c0650b56 0x1ec13e44bd90b2 0x3dc055801b1976) (w 0x334c09b8139030e 0x1d3447387f10fbe 0x27dc25e8d170c56 0x1c54167823b0622)))) (q (q (q (w 0x5ac03285ab11c2 0x1ee3f888e68037 0x3fc0c3c74d026e 0x16bc2db801b0e4e) (w 0x17a413b806502d6 0x1e943d587150bd6 0x175c3c8401b8f3e 0x27943ae83e10e7e)) (q (w 0x5ae50d896f143a 0x4da13bc19f1635 0x91411e8d190082 0x17b46798603051e) (w 0x22b45b388a51a72 0x237446d88e50fe2 0x1c8c2fb874d11ce 0x1c544708ced097a))) (q (q (w 0x106167816b04ee 0x34dc59485d71401 0x105c05c8ca084fb 0x20ac12281370272) (w 0x33543008603080a 0x229469c85ed19e6 0x23943f888ad16ce 0x1d3447388dd11b6)) (q (w 0x10413e87230bee 0xb3c0b582770e2a 0x7b400f86048083 0x4e420b80b91942) (w 0x1fc44568b67026e 0x1d3447388dd11b6 0x33b425e87230bee 0x188a25ec71511c2))))) (q (q (q (q (w 0x222c43486af086a 0x2e426b810f0fce 0x4dc09c85ed082e 0x23943f88b67114a) (w 0x17dc3a688e711b6 0xb4c25e827d0e46 0x5ac13b804100ca 0x250a020c715059e)) (q (w 0x2592087c98519f6 0xf5456482779982 0x43e1fe810f1a66 0x2f6450e8b591411) (w 0x6c40cf810f1436 0x180a13ec2cf021f 0x34b412286f919e6 0x1fc442181371a2a))) (q (q (w 0x15962eb8984897b 0x34122d7c48b0831 0x16bc30485b7891a 0x1edc3e088bf10c6) (w 0x11a42328d0e8bd3 0x18c12285e90bff 0x1c9c3a688dd115a 0x1bd468f46238e2a)) (q (w 0x29c2315c6fb0df2 0x1d0e3d286f59a4e 0xb6c1558bcf066d 0x8f40f687b71052) (w 0x34223edc1e3051e 0xaa467986090916 0x205c42187db0496 0x22b425e80f90206)))) (q (q (q (w 0x33c3d587a511ba 0x1d3447387f10272 0x2b223edc7150e4e 0x17fc3ed45658aca) (w 0x12f407c81030c46 0x2374456879f04fa 0x1e94393874d11ce 0x33522ffc7150f56)) (q (w 0x17fc311c27919e6 0x237445687a50f56 0x17fe38a87270e9a 0x2ab432a843f18ad) (w 0x26023edcac314be 0x2c741ea868119d6 0x1ac436e47df9952 0x18023f2c6550fc7))) (q (q (w 0x1f7c66b47e78bee 0x1e943d58d250e86 0x1d3446d8b670f3e 0x297a3a1c7150e4e) (w 0x21663448d0d163a 0x11cc40e838710dd 0x1bc437b867d0f6e 0x21e430081ed10ca)) (q (w 0x159423888590c12 0x40c07c8d090e86 0x136409b81391a5e 0x19416b82d309ae) (w 0x229413e85ed0bfe 0x23943f88817115a 0x1c9c3a688e711ba 0x1e943d587150082)))))) (q (q (q (q (q (w 0x1edc45f40418f3e 0x17a4205860284fb 0x4e407b8063048a 0x17a2238ccd30266) (w 0x1edc41482db051e 0x7b468145e98e2a 0x122c436881a8bff 0x180c30486f10cfa)) (q (w 0x4dc0c582450966 0x17a405e80bb01ee 0x33cc23885ff19a6 0x11bc40f40bd8e2a) (w 0x2f42348a3708ca 0x219467c40bd99e6 0x119645d88c50f62 0x27ec4fa87e513d5))) (q (q (w 0xc1419444699402 0x92c0f1846908df 0x16dc23880cf025e 0x189c0c880f708ca) (w 0xabc15482ad1a72 0x135431180bd0556 0x2d9c4528cd30bda 0x1fc440b8803115a)) (q (w 0x239c46e88db11ca 0x6ac38a82cf0e9a 0xabe07b87b4817b 0x181412281ed026e) (w 0x209c4448d050926 0x2284456829505b6 0x11a645487f119a6 0xb6c09b82af104d)))) (q (q (q (w 0x180c147824503da 0x334c45088ad08d2 0x290a157c8a90fe2 0x2c745004469995a) (w 0x4e4067846f13fe 0x124c30281e3048a 0x22a43f886891a0a 0x2fa2238c8a1115a)) (q (w 0x27d43588b1d19d6 0x279450089f913f6 0x339c23745e993fe 0x189e0f182450c47) (w 0x3dc23284710c06 0xaac15482ad0322 0x22b44018817055e 0x22a43f88cd31142))) (q (q (w 0x269c6558cd4855f 0x22b423482af134a 0x21742d742af9142 0x1bc66598a1288e3) (w 0x7b416d8471104d 0x33cc3018601051e 0x1d0e669886488e3 0x64407b80fd0f6d)) (q (w 0x7b43a187e90ff6 0x1eda3a1c8bf118a 0x92c07b80fd00c6 0x1fb43fd88130322) (w 0x1d0c302889d0fd2 0x16dc46188bf10c2 0x33044a64743891a 0x5cc6598a1b1412))))) (q (q (q (q (w 0x1f3c423807d0756 0x3f423787b7019e 0x1fd43fd819101ee 0x122c31187eb0fd2) (w 0x18040f1824503da 0xaa415687430c06 0x11c413d82710556 0xabc2f6831108d2)) (q (w 0x12cc04844718356 0x9d41e081910c47 0x21343ea882905b6 0xb6c13a83c08fcb) (w 0x1f443de8825109e 0x6340c584b30122 0x18c3f287b70176 0x2ee66981370266))) (q (q (w 0x12ce235846709b5 0x12cc0a88623031d 0x92c1e0812f02e6 0x87c13a82930522) (w 0x20a443e880d05b6 0x1efc42687d50fe6 0x2532149c0f70f6e 0x286c50e8a0916b2)) (q (w 0x83c06b834f06aa 0xa4c031824b0272 0x17a418280bb01ea 0x123c03e40bb99a6) (w 0xeac259815102e6 0x1f3c3f9884710fa 0x18c09780f70f6e 0xab41258191031e)))) (q (q (q (w 0x9ec13882ab0552 0x17a418886270176 0x2c9c51940bb99a6 0x290c51d8a03148e) (w 0x200c3fc80ba82a3 0x11c445987f1102e 0x5440d582af0bda 0x2c9c4ce40bb8bd2)) (q (w 0x26944d389a1131e 0x1bac39185e90176 0x2ee38a80bd0e3e 0x20ac10f87bf1019) (w 0x11bc0f186050496 0x1c7c37587230bd2 0x11a43a680f7019e 0x237c66981370272))) (q (q (w 0x228c3f88817115a 0x2f638a88a91142 0x2c007801111a5 0x346c2b584a50baa) (w 0x28044fc8b15163a 0x2c720a8c9ff13ca 0x285c50a8a1d169a 0xd4c1a783551436)) (q (w 0x6144394173860a 0x11a40c2ccf70e86 0x1ba437586ed0c06 0x205c45688e30e9a) (w 0x83c12588111026 0x33c23781e302e6 0x1c5409b813901ea 0xf020c7c1510e8e))))))))) (q (q (q (q (q (q (q (q (w 0x62c1c3827f109e 0x216c2d7418b8322 0x3f40c287b10c02 0x7b4378818b01ee) (w 0x6160a881e3047a 0x22ec439814f0f75 0x180c33c85b719ee 0x1ba437586ed030a)) (q (w 0x1fec47284690e9a 0x1fa43f787f1115a 0x2a426b818f0fd6 0x6ac38a80bd0bda) (w 0x2ec16982d700ca 0x269c695898e8153 0x2a616781510152 0x17b405dc0650979))) (q (q (w 0x1fc445688a5026e 0x1d3447388dd11ca 0x6ac054872701fe 0x1e943cf801b0082) (w 0x182200dc7150f56 0x33c2020c491092a 0xd544b740a9852a 0x1d1c1a9834b023e)) (q (w 0x327468a40bd860a 0x182437c867d1056 0x10467f8cd50c06 0x2c0208fc7f119d2) (w 0x33f43be414f8d32 0xca43858778830b 0x341441188c4831f 0x15fc06f423d8cf2)))) (q (q (q (w 0x2adc58a8aba81bf 0xb3c0d5810e84e3 0x3384504410f8f3e 0x54469b816a84f7) (w 0x286c58a8a1c84ff 0x642149c1511966 0xa4a156c2ab055a 0x160c65d42af8afa)) (q (w 0x143f080df08e6 0x4e407c81030f82 0x1d3447387f1026e 0x1ac43c940df8e4e) (w 0x2b2455585650207 0x34d469242d79582 0x1e4c3538c988757 0x26142b283d505ae))) (q (q (w 0xeac0c783c19592 0x4dc09c80ff019e 0x239c46d87f116ce 0x91415787270e9a) (w 0x9162be871503c6 0x92a157cd0b04f5 0x2024032808d043e 0xab445d818b0152)) (q (w 0x180c13f82951a0a 0x1043a686eb0e46 0x22b43fd881311ca 0x1fac3f487ed0fde) (w 0x2362be82710e2a 0xaba054cd0b02d5 0x5440468133019e 0x18144158d06811b))))) (q (q (q (q (w 0x1043a68cd30dd6 0x2e445688e30152 0x4e44088813019e 0x33420c5c7150496) (w 0xc143a3816b195e 0xd446588400843f 0xabc13d8321055b 0xd5415642af8afe)) (q (w 0xabc239858304f6 0x62c03180650f82 0x334c07b857d04e2 0x34120c5c0f5043e) (w 0x1814301882b04fa 0x22b4471874d0dd6 0x9ee38a88111026 0x281c13ec4ef015d))) (q (q (w 0x2462156ca17120e 0xd445618a5f04fa 0x92c02c8065055a 0x12b423180a304f6) (w 0x83c1678cd30316 0x1d1c2be829302e6 0x3d410f80f70306 0x22fc68240a382a2)) (q (w 0x18c37587b70c06 0x2394020824b0e9a 0x1fb43f788ad1026 0x3dc05180fd0fd6) (w 0x32140b9820f043e 0x1d1c04680f50526 0x15f438a823b02a2 0x1812046c5e7048a)))) (q (q (q (w 0x4cc37c83031a12 0x10467487f11a2a 0xe2442483ac8147 0xa54682823d118a) (w 0x17fc06b85630ac2 0x10446f80df023e 0xccc15487f10272 0x28c40b824b0662)) (q (w 0x1d3447388dd115a 0x182206fc7150e4e 0x1edc45f8d051a12 0x28c07c804119d2) (w 0x161a07bc7f10272 0x17fc06b8d051122 0x4e406f846b01ee 0x1fc42be82710622))) (q (q (w 0x239c46e88ad0082 0x37e39387150e9a 0xaac1e182751a75 0x341430186f9066e) (w 0x9040028465109e 0x3fc06f806300ca 0x22b402080a301f2 0x210c3f8881719d2)) (q (w 0x1c9c3a688e711ba 0x1c540878245011a 0x6c3cf857d04e2 0x23658a89a6800b) (w 0x2c5452340a3934a 0x15f405180051486 0x1182002c79f0036 0x1c8c638401b89de)))))) (q (q (q (q (q (w 0x163d580048147 0x334206fc6791a41 0xcc20640f7860a 0x163d2800481f3) (w 0x2a8207ec6990415 0x1745f0410f8f3e 0x5ce00e824a823f 0x2c008800f111d)) (q (w 0x2fa464784cd0317 0x1a5c34c858f159e 0x2a8439f8b1d162a 0x2a643d2879f153e) (w 0x91654d824194ca 0x1600287ab141e 0x93a138c6b10f2d 0x31a213dc1ed00c6))) (q (q (w 0x175c689427d8e46 0xa4e4c08ac314b2 0x2872154c0ef1179 0x204c12642ad8f3e) (w 0x4e45eb824e855f 0x1cfc358863c8663 0xe263cf8a5e8667 0xeae37a8531162a)) (q (w 0x2c541d6c79f14e5 0xeae3d283ab14e2 0x25c45e44658afa 0x2ae418383090516) (w 0x3fc04a8984812f 0x33c0708133117a 0x2d404080970652 0xbdc0378c930166)))) (q (q (q (w 0x258c48b81c909de 0x1be03280591582 0x242c4b982f70309 0x25e52e8a5914ae) (w 0x2822070c7ab19c1 0x332a070c0e10f56 0x78c3044185942a 0x1eac3d28a1a88df)) (q (w 0x26142b28b2288e3 0x9dc53944919592 0xb5e65482d684ef 0x61224ac0ff0675) (w 0x163c39f8b830d6e 0x285c69a8a1d0b3e 0x1e7c3d584711412 0x1bd46478986897b))) (q (q (w 0x5446578747194a 0x1be0378a5c89af 0x135c03787df04ed 0xebc16b8cd68ac3) (w 0x1a3c65f86f9066e 0x216c393824903ce 0x54c0b842d79176 0x1a3c13a82990536)) (q (w 0x1fcc16b823f0c12 0x330c3d887b71176 0x1fc4421805d00c6 0x22b447387f9102e) (w 0x1c54393874d11ba 0x12ec20c8c9904eb 0x2d9c2d5846308d6 0x330c3d8885b11b6))))) (q (q (q (q (w 0x1c9c3a688e70fe2 0x12ee031805d0e2a 0x5c216bc0a305ad 0x182434782990536) (w 0x159c20c82d7047e 0x12ec21a85c308ce 0x219c44a885b1176 0x11a466187b50f62)) (q (w 0x1fe44568b670ac2 0x236c42187f1102e 0x1c9c3a688e711ba 0x1c542d588e109ae) (w 0xfe20b8c05d00c6 0x1bd4149890305ee 0x5446578355194a 0x25d42d1894285af))) (q (q (w 0x1bc2b082770bae 0x54a037c06505ae 0xcdc097816d070e 0x32fc097c6f90676) (w 0x9240f3807d0d1e 0x118c393806500c6 0x2c743ed415388d6 0x182430286890bea)) (q (w 0x15940a9820f047e 0x11ac2588c9904ea 0x22b43fc884308c6 0x1f3446d8b6711ba) (w 0x16bc3db87f31176 0x1fc466187b110b6 0x239c40b8c9f00ba 0x18c38a87270e9a)))) (q (q (q (w 0x180411f812e82a7 0x12cc246848f0c12 0x1fcc2d7815309b6 0x1ec43db887b10b6) (w 0x17b40378cc30f6a 0x22b44528c9f08d2 0x210c3f888170ff2 0x1d3447388dd11ca)) (q (w 0x1940b882d70e4e 0x1be38a806300ba 0x25fc07681d5172d 0xa4c05480a512ea) (w 0xb5c1aa8ca50dea 0x1f7c37a40a982a2 0x3c4b8412f99ae 0x12942eb85d50016))) (q (q (w 0xc243bb87db0d02 0x1594194870b0e1e 0x83c10a812f0ad6 0x93c12680cf03c6) (w 0x239c3f888170272 0x1bc05487270e9a 0x1c542f2812d097a 0x1be3d2879f0f56)) (q (w 0xa741fc83cf19ad 0x32cc685802f0416 0xce2054c15106aa 0x323c34483af0c56) (w 0x1252097c73f163a 0x335a0a9c2491a3a 0x1c9c38a86f5025e 0x1954199412f81fe))))))) (q (q (q (q (q (q (w 0x224c46688d5081e 0x1294005800f0022 0x15ac58e85d50d02 0x1c0432a863c82db) (w 0x1f6c5568439099a 0x5b452f8ac30bbe 0x1bd40a9820f042a 0x4cc067812f0ad6)) (q (w 0x237442187f1102e 0x1c9c07f874d11ce 0x1bc0c180e10152 0x1eac38a823b0bca) (w 0x2e0a037c7a50f3e 0x319411a40a98d6e 0x2f44c289870242 0xc141aa8ca5043e))) (q (q (w 0x9fc0a88caf0c3a 0x1194002806e817b 0x22dc47140058756 0x3494070c74d00df) (w 0x1c540b58d350e4e 0x3c0088970825f 0x175c34084a50016 0x1f7c58e856b0baa)) (q (w 0x5ae60e828a82a3 0x6ec3d2879f025d 0x9da097c0050356 0x236c5b383c102a2) (w 0x1e9405e87270e9a 0x6c41d587150476 0x4bc00281ab0376 0x1eac50740058f3e)))) (q (q (q (w 0xff2097c005017b 0xf540df8c7d05da 0x14122812e82a3 0x1432480bc800b) (w 0xff40a786de817b 0x316412080bc825f 0x2082002c0050c92 0x18da05ec2d105aa)) (q (w 0x282a0a7c6b5045e 0x32620b6c0050f56 0x1ac44f78a790e4e 0x323c5c183d90d4e) (w 0x2a020b8c64914f6 0x87e2be8b150f4a 0xf3c69582ed18f9 0x326453c42418e82))) (q (q (w 0x5c43c9873d0d4e 0x233a0b8c7270c92 0x29ec008800b001e 0x3fc05d8136848b) (w 0x17b412285d912ee 0x22940b885ab0ad6 0x23943f888ad16ce 0x1d3447388dd11b6)) (q (w 0xfe41aa89ef0e4e 0xfa438a8649059e 0x29f46728acf043e 0x2c5458e84a514f6) (w 0x3840b840bb9502 0x90463e89ef0e3e 0x339456787150c92 0x33c0a940e194f6))))) (q (q (q (q (w 0x210c3f888170266 0x27bc473821501fe 0x1cf43a0874d14f2 0x1adc4bb878f0e3e) (w 0x3842b582450bb2 0x2c7456784a50176 0x2a0458a875d19ca 0x192453d8a7d0f4a)) (q (w 0xfe205dca770e2a 0xfe2070c3550796 0x5c61aa8153879a 0x2ec10fc79f1505) (w 0x87a05dc00502da 0x25dc48782f719de 0x6ac0dc89551416 0x29f405d81b10376))) (q (q (w 0x6f403f4005800a 0x2ee32a8a5a80ff 0x1e420b6c7070f2d 0x87e3ae8ce507b2) (w 0x296a13ac4fd0a59 0x1f4c0484277800a 0xa4e3988c9884ff 0x31ca168cacf18f9)) (q (w 0xb5617682e3159e 0x342a16bc3d50f25 0x2f6c19a433381da 0xeae3af8990870f) (w 0xf0617b81c307f9 0xbdc27781c3025d 0x9dc0028ce2825f 0x326425b8628800b)))) (q (q (q (w 0x85439885f70c8a 0x19543588c0084ef 0x118e35882d50873 0x1eca232c57d0bd9) (w 0xa2a233c13715ba 0x1d8431d8635058a 0x1df43bc86990e0e 0x119e07f846688d3)) (q (w 0x2642235c6a70f09 0x2b12246c4df09ca 0x1d843bb448f8f36 0x2e0c1648c828963) (w 0x1225dcce51952 0x2f2c10544bd976a 0x18f226bc35b1786 0x1a643bb44fd8d6a))) (q (q (w 0x3e22b1c28b0ac3 0x1c1c31b4567801e 0x15fe32986b10f1a 0x14a43c687070c69) (w 0x15fe329857f0d62 0xcdc2c1c8431171 0x16de3dc880e8b0f 0x170e55e8011199d)) (q (w 0x177e52f85d712e5 0x4c22f3c7a914b9 0x2f5c09b41318fde 0x17fe2cf800e8bd3) (w 0x182617682e30515 0x2b3a311c8390fd1 0x5d4079462799ca 0x18ae30483f881e7)))))) (q (q (q (q (q (w 0x17b233cc42f0a59 0x22b4300467d9142 0x1bb617b84008dd3 0x2ac4008800f1199) (w 0x1d0e072840e8de3 0x8ca3d9c3070651 0x1ee631d8635058a 0xc922fdc6850bf5)) (q (w 0x331458e47bb990e 0x1f362b787688f7b 0x12f6002853d0979 0x2bca3e8c6b90f1d) (w 0x1e3a3e9c6970b3e 0x29323eac6b907c6 0xa8c5e847db897a 0x135e3ae84d70eee))) (q (q (w 0x1f6c25e8bb70009 0x12f607f8976800b 0xc8a315cc1d0c55 0x1c143bb87bb01fa) (w 0x1a2c30040fd8dfe 0x3fc1da83388fb7 0x1f86250842a8fbf 0xcea3f2c05904d1)) (q (w 0x20743df8c950436 0xa5c0f947f39042 0x3fc1da833483e7 0x1fce39887f2852f) (w 0x18d429cc5390c6d 0x2223fac7350efe 0x8e05880b30046 0x2b3a044c4c7089d)))) (q (q (q (w 0x1d045f440b19826 0x1fee34887748ff3 0xb52401c3cf07f5 0x1dc2404c73d0d62) (w 0x1a4c36f481f8d16 0xfe43668b1c904b 0x18cc11a482797d2 0xfea414c055058a)) (q (w 0x3232415cc81159e 0x183c10540fd81fa 0x313c30b460f8066 0x211e27f85169073) (w 0x212634a82030c29 0x1d42426c7370ea1 0x216639b884f8ca6 0x14a631a85290c6d))) (q (q (w 0x1d4242ec87f0a45 0x17e430948658cbe 0xb2463148678c9a 0x1cec63b8bd290d3) (w 0x189c413486d860a 0x21ce028823490df 0x1cdc32685f90a51 0x21ee36983f890f3)) (q (w 0x222e3488afd10c9 0x2ba441c8830c51 0x2246163820b1876 0x300a44ac735191d) (w 0x2d4a44bc87f16ce 0xaec11a4899878a 0x226644c8bc2913b 0x1b7a450c5970ef9))))) (q (q (q (q (w 0x74c5e048a389d6 0x7740ef83369173 0x22fe0838524866f 0x230e1fc80e11865) (w 0x236a470c367166d 0x17e4388490395b6 0x27de06c8132920f 0x6ec0994a138362)) (q (w 0x2bf635c8792946f 0x2c6e3c982cb0335 0x17ca591c8db0e99 0x1cf41384b2789e2) (w 0x2ca621d863484e3 0xcaa5a6c73d0d7a 0x1e325e5c36d03fe 0x1e4a5e7c73d0d62))) (q (q (w 0x2f5e35b8bd38b96 0x100e008800b0805 0xcaa5edc2a30411 0x2c725f0c1ff06ce) (w 0x184428b4c038d22 0x1adc2ec87929867 0x1a7e34f8b1c9877 0x1f5262bc6311165)) (q (w 0x1f1c4594c598eba 0xdc61b8832498c7 0x3362638c36b0649 0x210c5784c7385f6) (w 0x321e1df8c7298ef 0x2102649c1cd0be5 0x15245114c959002 0x327620f86129933)))) (q (q (q (w 0x328617d871b0631 0xce2523c79f148d 0xc6264ac18d192a 0x150c5114ca585f6) (w 0x173c2f94cad943e 0x32ee17986de9963 0x1d3265fc6490e99 0x3c2014cc18e4e)) (q (w 0x12c634884b08807 0x100a65fc727197d 0xa9435144039472 0x17143b1857a9987) (w 0x13042618792998b 0x332e1b587508987 0x220264ccc99143d 0x28cc28f86430dd2))) (q (q (w 0x1cfc39e85ab144e 0x1c5435b8be90f26 0x1a645178403159e 0x310c2cf858f0d12) (w 0x101c3ae8b15163a 0x102c20284091472 0x279c64c8a3f0e4e 0x101626f86dc8807)) (q (w 0x28ac5118403148d 0x290c64c8a3f195a 0x32b451587a51406 0x28ac3d58c99147e) (w 0x28ec64c8a3f195a 0x102635d86d88807 0x1c3430b8bdb0c25 0x147e46e874c8817)))))))) (q (q (q (q (q (q (q (w 0x1ba61e78741104d 0x2bca440c3cf0691 0x8a41a749e78b2e 0x289e0738d0a9407) (w 0x2a228fc8ad0a3d 0xa8410440a98b96 0x28ce3a08bf2945f 0x226a51ccaed0675)) (q (w 0x29ac007800b0022 0x291e1ed8c9a9477 0x20e2cd808302f1 0x7fc0bcc3070645) (w 0x2cd616e8b3497b7 0x2fce11282df04d9 0x10b264cc7450695 0x18d228ac0310a2a))) (q (q (w 0x1d143e14c9b8e7a 0x1ac439e863c8f87 0x333e0198208995b 0x1b8637386e10671) (w 0x2c007801111ad 0x39406648d79272 0xf643fc4cd18a02 0x334e38b874c8ff3)) (q (w 0x1ccc66acaed0671 0x337643f8adb020e 0x1bc6558800b0de1 0xc7e060831f061d) (w 0x1b0a670c1a113ed 0x10da165c2cb09a2 0x15244ca44d1895e 0x4cc03d874c99c7)))) (q (q (q (w 0x338e671899299cf 0x214c674c0e51329 0x33b6073899499d7 0x251408d80e910a5) (w 0x2fc0d481af12ce 0x214c077899481d3 0x33ce3d0898e99e3 0x264a67bc6611341)) (q (w 0x3bc4224cf98a7e 0x150c3d28998908b 0x264c4ca8ce31346 0x7dc12d88c299f7) (w 0x96e1ab899f1966 0x33f64d0866d1325 0x31946728c4302d5 0x26843ae8305133e))) (q (q (w 0x33f467d89a502d7 0x33fe3d5898e99fb 0x338c4d18cfd06aa 0x340e3cf89a699fb) (w 0x33f667189a319fa 0x1945cb81d1123d 0x76c0ee824b1342 0x34364cf88b9120a)) (q (w 0x265467b85971921 0x26941aa825b1326 0x96e67e899919f6 0x23267bc7a1134d) (w 0x338c4d185970f42 0x33f44cc8cfb134a 0x2364ca825b131e 0x266212dcced123d))))) (q (q (q (q (w 0x21144ca4cfd8f3e 0x344e03d81389a1f 0x33a4687cd0f10a5 0xd5c182834f044e) (w 0x7f4012826a99d3 0x33de67b898e9a2b 0x9b40fb889907b2 0x3454429804504d6)) (q (w 0x338c4d1899f068e 0xd1e05f8357011a 0x343a44cc7a71349 0x2fc1a3834b00a2) (w 0xd1e1ab830519d2 0x7dc4d082f31185 0xc141918357133e 0x1d044d38cf306ae))) (q (q (w 0xd1e67189a3068e 0x230e11380c50249 0xd5c674c3050649 0x26921a3c3471a1f) (w 0xf2c6794d158f32 0xf2c1ef8cf699e7 0x33de2a5899487bf 0xd2a613c22f184d)) (q (w 0xc143a2822f07be 0x33c268bcce31346 0x268c1ef834b045a 0x319c05f830519c6) (w 0x1e0431243df99d2 0x1fa443f8b670a46 0x77467381330dca 0x2682633c72303c2)))) (q (q (q (w 0x3a44c7899f172e 0x33c07a8c67033e 0x345c4ce864719d2 0x1d044d383471312) (w 0x268c1ef8747132e 0x33cc1a440e999c6 0x269c67189a301d2 0x33a412d83df0e82)) (q (w 0x3bc072885281d3 0x33a4074822d132a 0x269435c87f881d3 0x26843d087a7134e) (w 0xa0467189a3133e 0x3a60748355131e 0x12c430a82030515 0x3a4046899f0d22))) (q (q (w 0x19244cd85f91342 0x338c4d18647133a 0x3142046c3471312 0x269c4cc88090d62) (w 0x1e643d2898f01d3 0x267c04689a50f4e 0x191c4ce89931342 0xd1c4c486491336)) (q (w 0x266a046cce31346 0x1c4c38a89a50d22 0xd646768324845b 0x5ac4d3425b860a) (w 0xd1c67189a30f3e 0x165c6038c6e82d7 0x1d7458a82a316da 0xc8c192899f163a)))))) (q (q (q (q (q (w 0x5ac4cc83050f76 0xf7e032813886b3 0x20540cf89050fde 0x26846868b971172) (w 0xd644d387a1131e 0xc94067816b1332 0x247c0468305133e 0x338c4d183471312)) (q (w 0x2414032824a86b3 0x239c5cb81d3102e 0x1d344c789991342 0x269438987a70f4a) (w 0x76c4cf81dd06b2 0x96c48f8725011a 0x338c4d183471312 0x440058852811b))) (q (q (w 0x16642c585cb140a 0x26843a08b15043e 0x1e9c4d38999134a 0x268c4cf87a10f56) (w 0x1724120421f99c6 0x1e944d389991342 0x265c67189a30f32 0x87c4c78355011a)) (q (w 0xd6429d89988483 0x265c12089a502d6 0x87c4c78355011a 0x20fc45b8624811b) (w 0x87e2cb877482d7 0x1d34120c9030675 0x1dda12dc1df03ba 0x26521a3c5990d42)))) (q (q (q (w 0xcea1acc9930a86 0x80c5ea4747820e 0x28160e083fa902b 0x338c4d1835919f9) (w 0x310c0028988980f 0x1eac4c789a106ce 0x338c4d183591332 0x247c60389a70eba)) (q (w 0x8b465f899a98a3 0xd9c58e8c431312 0x1d743d5898f1342 0x2b6c46d83591332) (w 0x247c62881070676 0x263467189a30e4e 0x8b60ef81dd011a 0x340a628c6e50a45))) (q (q (w 0x268c1ac8999045a 0x1cf45f4422d99c6 0xda467f4c678d62 0x268c1ac8999045a) (w 0xbcc315422d99c6 0x8b44cf83f91886 0x33fc3ae899f0c4e 0x268c1ac8999134e)) (q (w 0x14c44c9422d99c6 0x1e7c116462b932a 0x338c4d183591332 0x41c12d422d9342) (w 0x33a62d5879298df 0x19ac3a84cf18d4e 0x33f6250842899e7 0x1d1e0ef81dd0e8d))))) (q (q (q (q (w 0x338c4d1822d1131 0x1c2433c862c9133 0x7743c987910d4e 0xa2a316c73f03c2) (w 0x1a54133822517b6 0x263c1b3899f05e6 0x17e40ff86151132 0x89427e46798ca2)) (q (w 0x26343938c6e89fb 0x338c4d18713011a 0x2e92637c22d134a 0x2664358843909d6) (w 0x267c3cc87a5134e 0x338c4d1822d134a 0x195c44c898f05e6 0x247a21cc9930cf2))) (q (q (w 0x210c19d810719ee 0x1c9c0ef81dd11ce 0x2344c68ce31346 0x19e64c9862b132e) (w 0x1e643d280e91335 0x2344c6899f197e 0x269467189a30e26 0x264c44c898f045a)) (q (w 0x268433c84391312 0x10e63588bb881d3 0x4e233cc36717b5 0xa44294bb9835a) (w 0x9bc0238a25189e 0x2cd44d0866304ce 0x263c1b3899f0cf2 0x33aa014c1ff1132)))) (q (q (q (w 0x99c0238029004a 0x2cd44d0866304de 0x267c1b381ff0cf2 0x2412014c899131e) (w 0xb3c03283f70386 0x259c40b8c9f1a5e 0x96c3a680ff11ce 0x8b44d287130e4e)) (q (w 0x2344c68899131e 0x268c074899d0c8e 0x214e014898919c6 0x42c676814512cd) (w 0x22644c7808d131a 0x33e44cb414581ea 0x205c6978059028a 0x1c9c12d874d11ce))) (q (q (w 0x263411689a50e26 0xa44c48647011a 0x338c4d180e9133a 0x96e56d8b22828b) (w 0x247c42983af066e 0x26943898727028a 0x191c046898d045a 0x3a44ce80291312)) (q (w 0x33020a2cce31346 0x263411689a50e26 0xa44c48647011a 0x338c4d180e9133a) (w 0x21ac41682da90a7 0x18a403284b7086a 0x2d9c64f8d2f0c4a 0x214c47388db102e))))))) (q (q (q (q (q (q (w 0x9cc0f0800303ba 0x247c637872704f2 0x22644c7814506d2 0x2624323808d131a) (w 0x268c074899d0052 0x8b468a400399c6 0x18b2014cce31346 0x259c1d780f50bae)) (q (w 0x2d9c24a83370676 0x77447388db1086 0x31bc4cb872703be 0x3a44ce899b0c86) (w 0x338c4d18029134e 0x1d34001808d131a 0x1c4c046898d0e4e 0x266c321822d134a))) (q (q (w 0x268c074899d0006 0x744415400399c6 0x1e643d289a71332 0x8b44d2899f1342) (w 0x247c1b48ce31346 0xe44c898f0006 0xa6324854d1345 0x145a046c3cf16e1)) (q (w 0x1adc20240e9883e 0x7862a38998828b 0xd2a116c6b10fe9 0xa9435042738616) (w 0x168c4a242798952 0xb6e18d80d90ef2 0x1d32202c7090a2d 0xff221ac81311c6)))) (q (q (q (w 0xdcc502462d8382 0x26543d581e0905b 0x2682429cce31346 0x22663cf89a71806) (w 0x26944ca85471332 0x241667189a319f6 0x26241678029193d 0x70440b882d07fa)) (q (w 0x267463389a68053 0x1d34321879f1342 0x24144cd802911ce 0x214c4c785471332) (w 0x1c5c4ca8cfb134a 0xc4c58ce31346 0x42c4b38337075e 0x247c0ef81dd0676))) (q (q (w 0x2b3c633899c8053 0x2c744cd86990c86 0x1e7c4d389a11132 0x26643d5874d131e) (w 0xa456d88db0a8e 0x33ec4d28995133e 0x262c67189a30e2e 0x2682014c91f0006)) (q (w 0x1e7c1af89a70dd2 0x33ec4d287ab131e 0x268c014898d123e 0x247c4ca81e119c6) (w 0x7763a28c268053 0x1ac44cd86431339 0xf3c5f489a11132 0x1d344c6898f0e82))))) (q (q (q (q (w 0x2b6c46e87470f56 0x33ec4d2882f16aa 0xa4001898b0e2e 0x301c4d38ce31346) (w 0x1d7416d83591332 0x77c0148c07134e 0x33ec4d2899503b6 0x262c67189a30e2e)) (q (w 0xa7c35040038006 0x1c7c42789a08053 0x1c944d1872f133a 0x114c4c941db8006) (w 0xd0c1ec8cad1736 0x1ac43fa87070f1e 0x1c7c4cf89a10ca6 0x1cac4d3872f133a))) (q (q (w 0x263439289a303b6 0x8b2001c0030e66 0xcc21441db8ca6 0x1a5c27386de83bf) (w 0xc315899683c3 0x8b62548cc28007 0x21b216dc49f0a29 0x1cd4665433786b6)) (q (w 0x10a639e884e86b3 0x9f2051c6430145 0xbdc698427d8c86 0x15fe39e857e8a2b) (w 0x32fa294c7370a51 0x1cdc483462b8e2a 0x1d1e32b8bf28dd3 0x13f2041c1cb0105)))) (q (q (q (w 0x1ccc4d741cb8cae 0x213e38e892889fb 0x34fa429c1a31211 0x1d743de486d8c86) (w 0x226639988be8f7b 0x118a45fc355172d 0x1cbc44b44638e7a 0x23de38e88f6912f)) (q (w 0x1782482c7331471 0x18f22eec5dd08fe 0x21922f0c6390e02 0x191414946398e6a) (w 0x118e23d84628527 0x2a5225dc73f0975 0x290231ec6470c92 0x32ca484c9c300da))) (q (q (w 0x34079491f83ee 0x1c7430240f3800e 0x3322494c5f703d6 0x30ca4a2c00301ae) (w 0x1de43be818f0e12 0x159a4b3c0ed0b46 0x1b7435d85678022 0x10ac12f825908ae)) (q (w 0xcc250820b0d42 0xa8c28b83250516 0x1c2438587610ebe 0x1de40c7877d0d0e) (w 0x26c24c4c5a301da 0x305c495498b987e 0x190c28f8928931b 0x9e40c0451f8e46)))))) (q (w 0x105c41b42798efa 0xc5c15583830172 0x2e3419d82490636 0xbec42188170f8e) (w 0xaae00182150e62 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,35),(2,8412530502476195242009),(5,1053962173398220933),(7,1053962173398220935),(8,1053962173398220947),(9,702641815212294172),(13,72846340826363998915141768),(17,515044718053547161499015979150),(20,1080994217999302833),(32,107598678058756989990314020),(55,3088743),(61,3088665),(63,5030552625516973389041000359534712),(65,8301958157414907936913),(68,1035950524204638342),(70,77077913200372033325965472),(75,66498299645716785763958800),(80,113260906021007),(81,13208413748962578186278),(84,9408979023553701355727),(88,631420149317294897153206124692),(93,1117025214377287800),(94,122105418783587037975224354),(100,100067639189659),(102,7748447747163028619411),(111,13134604256868827963428),(112,869295345544593583),(116,8449599694789079015572),(121,8154415732221512163463),(123,9076667383459068944534),(124,108312969494662),(126,9335165015761668710568),(129,1148550411634589886),(135,1144039657798664289),(143,10330424401798990340103),(147,963870386419859607),(149,70730462351584870983368863),(151,626470506293155372630224920721),(152,15827450544176243048456),(162,9408924972659309617328),(167,74357830281905344559374511),(168,77078097884006443927199901),(169,869295895434625183),(181,93998336402091954316001318),(182,9408947493957323702462),(184,869295345544593567),(185,89464347758918367367462917),(188,102816686710948),(194,981897982156210240),(195,299617157098853675141968347144),(197,8634103167071704154212),(199,1139531664151838868),(229,9076883578782177681577),(237,1148554810352263394),(238,8781695141208258961583),(239,954875284611965093),(240,9335137996365679403184),(249,10773389459995748507652),(250,10773348923201055662084),(270,10847144907794660253702),(271,1139548160517742805),(278,138554573168781),(286,307042075775525141743355133986),(288,13909376486572957155350),(290,981902380337037398),(291,10921269651312637935624),(301,1400686012485501032),(312,9408965510005369061566),(313,9076653871010986516646),(314,9076798001594171441302),(315,13208332683068297371689),(316,76473413554722347943174292),(317,89464348029139843910148101),(318,13208413752811003355174),(319,14462598659849064669190),(322,72846562326915467196104877),(329,13208364209366676987945),(331,11437274089914821238809),(340,76170185763930494244798588),(341,324041769382434650827282816288860712947259152053600260),(342,1144019866589339712),(343,15680200863405396246536),(351,9408965512751396298927),(353,8523404684932469547160),(357,131957436235919),(360,77078097884013042943402156),(362,77078097884015242771964081),(363,1148548761762930847),(365,125359158239381),(373,1053948428160475281),(390,9224480046622218576019),(394,1387141674136010772),(398,1116976830227611700),(399,837771247731761301),(408,257506036793989633953746812936),(409,959372835784401053),(410,1396149973036613654),(411,1121500773102297223),(414,6715326459403781218327),(419,76473782543651420071764140),(420,855785096552431766),(424,1148524020133961878),(428,1148554809747972277),(433,833201119059836952),(440,1121495824964198548),(443,833250051756556328),(451,18740379517029239962648584),(452,139651399491681),(456,136904768413877),(457,1108009767241474203),(469,9335183041156771053688),(470,139652204798049),(480,1085473625820356753),(492,1148546560659218604),(495,10330361346455935025169),(513,1491011),(514,1130524467044843668),(516,8892393620597305114799),(517,70126147096801536703266948),(518,108311694327940),(519,109411205955716),(520,116008275722372),(521,124804368744580),(523,108203214755541699262603271),(524,178125984538628),(532,1148554810352263352),(533,1026932878649892996),(534,1026937276964839556),(538,1337635617702314088),(539,1468229558850871302),(540,5172638443557390542735124527972524),(544,968384434159108228),(549,963883583378350214),(550,1035941177416278150),(551,1035945575865442438),(561,9408924972109419585729),(562,12987503176741796053024),(563,38385424085766964454301704),(564,626472017708693332192862634182),(565,115461233888888550155075646),(566,224305472905220),(567,107600485893723258083909700),(568,138551350992993),(569,15053020595190753755202),(571,112709740839044),(574,113809252466820),(577,120406322233476),(579,70730683699002957085638806),(582,9150670547930928717944),(583,1135043454063018081),(584,623997346740324037168890609694),(586,93696104699460626340372505),(588,130567973429475023482552332),(593,887303695062114436),(600,139104396026043),(601,184724061036560),(605,77078356138430074877304991),(606,7895918079571503816727),(609,140201759989950),(616,1468229559052197894),(619,77078356174455570743861416),(638,11437373174605322534943),(644,981902380739747986),(650,1148550409083936913),(655,36574286151893924671037481),(656,1540282755446259734),(659,1265563178176659478),(660,9187550532977523703905),(668,616568497283720817802066059390),(688,139105000104109),(689,9335178533710731886766),(690,9298163434072474353694),(691,8634058124478226407589),(692,126941712488478997090025498),(697,12654997889560707645462),(703,9408961006405741690977),(705,2941239),(707,13245293703768039637030),(722,139104395829405),(727,178126320082948),(731,10957897438628055236646),(735,122407650373614628820762655),(737,1144034165945630846),(750,1144037465621446814),(751,1004420927826411550),(752,1071984270166769830),(755,138551887667265),(756,1337586683192983560),(765,15436906723),(767,76473192162267170082504839),(772,1085496166010273969),(775,1049447026616762533),(785,84931392507254564823752729),(787,9408979020804452262079),(789,1693419987123232809),(790,869299193499607193),(791,8560320698774472663204),(792,15975348768584749072420),(796,1148554810352246968),(798,1035953266741813289),(828,1031430430090764457),(830,15348127970173423058976),(831,14499708363666732302394),(839,1639378441399271468),(847,140204712960173),(848,1080994217999302828),(849,1135039063399170220),(850,1135037413527748780),(854,1648378493358686254),(855,1648386740299874350),(865,1080995317645164718),(866,1144046262788145326),(867,1144045712428351662),(880,1396180210076278806),(884,9224493560170953719986),(886,1085473625417711761),(888,131956026753228),(890,16913195132),(894,130568490055422470280331314),(929,7859209291241918349444),(931,8892371076208741654664),(941,9335169515514951041052),(948,1144052860663316666),(969,140203706269886),(970,8486322015906839584791),(984,14351864145614343290884),(985,102816485245076),(986,14499438098204019703812),(987,14647012050793696116740),(988,609136625549358428175966994566),(989,101167217918085),(990,17114833101),(991,14942159955973048942596),(992,15089733908562725355524),(993,9224412492627606724791),(994,3514653),(995,3547445),(996,15237542059880044871702),(998,1144052860663341242),(1000,9408965512754818957487),(1001,1148557009375371469),(1002,9408965512754818834591),(1003,8412724170455587283040),(1004,3318031),(1005,881451091183166767883663024196),(1006,3481873),(1007,93696104744499372198453273),(1008,1067478469435760772),(1009,9408924972660920287408),(1010,8560081976655523119113),(1011,107598678076773038438522948),(1015,3514649),(1016,3547417),(1017,28317776302989068642130713059196548773031746617348),(1018,9408961004756541432034),(1019,2150158270771006118241827568320546),(1020,9408979019155184738476),(1021,1139548160853319900),(1024,3514655),(1025,1148524020201087136),(1028,9408924973760431792305),(1033,3481897),(1034,9335097462319832539309),(1035,3547433),(1036,14499618255385133416482),(1037,32039854998555396720312336),(1038,14610298719827390726178),(1039,940872213290279993158461399100),(1040,14905446625006743552034),(1041,15089914065743839068194),(1042,8892375604549595537584),(1043,77078356160951919358492856),(1044,131404995559591),(1045,9408924973757881581728),(1046,869299193029845145),(1048,2531609),(1052,70126147029240945290018964),(1054,3449143),(1057,3547447),(1058,7859141737249454235781),(1059,990912328840544404),(1060,8892375604550803300525),(1062,136904768807096),(1063,107598382910851808959569961),(1065,26296534901074886576562205),(1067,3547457),(1068,136905372786872),(1070,15237542081323005001750),(1071,3252549),(1072,3318085),(1074,1121531563320582328),(1075,1121526065091354820),(1076,9076874545743393079471),(1078,544994935452770340),(1079,77078356160951922109980856),(1080,14610298737421724516418),(1081,1035923583082487959),(1082,126035018231867610875183154),(1083,3187055),(1084,1121527164602982497),(1085,8892398124745748889784),(1087,3383639),(1088,9408708773487305867414),(1089,103669742931986839857840166),(1090,3514711),(1092,3219821),(1093,9335174030110769250488),(1094,756685010740740136),(1095,1026900988382969956),(1096,2542568099300820069856105198197536802735267980),(1097,109960961769604),(1098,1148557009912316094),(1099,124825649627337670324174870),(1100,12617964804669589348377),(1101,116558031536260),(1102,1035925232349929606),(1104,139104060448981),(1105,8892393620598513279152),(1106,3514721),(1107,864771401797632064),(1110,3416421),(1111,3481957),(1112,2924825),(1114,2941225),(1115,3481959),(1116,8634089642527450128529),(1118,1134987379439861884),(1119,8892384591955963060384),(1120,869283249036984350),(1121,529893651406141811864989008023),(1123,1143994578694602878),(1126,131951194325124),(1127,963850593599782998),(1129,819735405523927094),(1130,1035908187637710950),(1131,981897982155882520),(1132,1008886589873487968),(1135,3449209),(1136,1085473625216458912),(1140,810728206269186100),(1141,657604719426961424),(1142,77077654945953351655039141),(1143,3416445),(1144,38884340957047103400135936313234882695),(1146,3383679),(1147,881506399244266231986032812052),(1153,3088695),(1154,103374594981762691779313686),(1155,9224480049372071608498),(1156,74960817064825511073480744),(1167,869295345544569001),(1172,107598235332395619655786537),(1186,14942159953224739758086),(1191,1026930674324283433),(1203,1139536614101786781),(1208,711649014467035166),(1220,1139536064345972893),(1221,1035937876733272169),(1222,900803498021822473),(1224,1117012568181407864),(1254,8560329705973257527462),(1267,1148557009039925461),(1268,8560329705973257527465),(1275,10330415389651731947542),(1281,74357461130824696754151574),(1289,10330613559580208341014),(1296,11437553330685045284895),(1298,8449437547607555735699),(1299,959372835784401049),(1300,77077654905422054654574742),(1302,125358553636981),(1303,810740302977540228),(1304,32519705015408352836630375904680141983094006906914),(1305,9408965508355497320607),(1306,9408924974860010840240),(1307,10330613566177009647636),(1309,119860996194508),(1310,9408924974859943280809),(1312,1116972980930379896),(1314,631425893670432554441829171358),(1315,9408965480315199152285),(1316,139654889152577),(1381,828761848581095557),(1382,828761848581169285),(1383,1148546560793501868),(1384,28412966809682178847457288),(1385,3579060201952221798408),(1386,108313439240333),(1387,12618009843414641926169),(1388,7261870196598804012851693875413014),(1389,3383607),(1390,2547993),(1391,292172589650934328110566522900),(1392,28318010464902690997973752619012672195767316824068),(1393,131401304367238),(1394,1071984270166614182),(1395,1080990362527146085),(1396,140203706269907),(1397,10367601645863683375126),(1398,1540282755446104086),(1399,11437512784544503603222),(1400,11437373172956055117855),(1401,140204713017564),(1402,93091568025196665124397081),(1403,11363568183911840456729),(1404,1067452076055625780),(1405,130306355986532),(1406,1148550411030347951),(1407,833265441161150488),(1408,1053948428495978655),(1409,108203214782563847118823494),(1410,12080578612),(1411,16711680064),(1412,12885884992),(1413,2039961),(1414,1253496),(1415,16711352344),(1416,983064),(1417,12080848948),(1418,17114833116),(1419,1148557009375502556),(1420,8117324066447155822632),(1421,77077212210581484134981782),(1422,17114833132),(1423,1253472),(1424,1843353),(1425,1855549574849921128),(1426,2548021),(1427,8892344075504718184593),(1428,74357719601440902302261449),(1429,475424592240896690130000224279),(1430,12886155328),(1431,12215066678),(1432,138553766912117),(1433,135802035544212),(1434,1053948428160475305),(1435,1085473625417785504),(1436,106115221545127),(1437,11363739315200122454036),(1438,139104396026076),(1439,16980476083),(1440,1148550412171165868),(1441,117110337872019),(1442,1085473625820561577),(1443,828761848849703060),(1444,9408695262688423854230),(1445,125356406153333),(1446,9408884439714182586569),(1447,139654620700759),(1448,1139539363350585518),(1449,1053947328648847525),(1450,3416373),(1451,10367592619970448998420),(1452,140204712829085),(1453,571989054014914226403918659716),(1454,7010591510958125162646),(1455,140204444549304),(1456,1121531562716209321),(1457,72846340790327503502999688),(1458,16980344941),(1459,3383655),(1460,140204712927445),(1461,8523301086745796616327),(1462,139104999973021),(1463,8560158544446727987336),(1465,9335137996364538290345),(1466,703187724824897537175839735820),(1467,7932928714643804045462),(1468,72845197092194933510815880),(1469,869295894964707481),(1470,16712073429),(1471,116561118470241),(1472,8560320698775009566884),(1473,1148557009711120606),(1474,9408965512754617892927),(1475,11363716799950899028004),(1476,136903493091352),(1477,9335097462319832735940),(1478,11437512784544503603238),(1479,2810167),(1480,89464348029142593159110694),(1481,1053942930132549804),(1482,9335160511064878760114),(1483,8892384591956030185632),(1484,77077913371533558647488681),(1485,1085498367650955437),(1486,107598678076773038303895588),(1487,93393799696301145501483044),(1488,1400671166997774358),(1489,11437512780696078565398),(1490,623994626362167588914137268428),(1491,140204578291884),(1492,28412966809694825110355993),(1493,8560320698775009263749),(1494,139654688579710),(1495,17047691390),(1496,4888650045273936068615042003173520),(1497,990878240020201493),(1498,16711868616),(1499,136903560601686),(1500,10330307299411780313096),(1501,1085498367650693201),(1502,67102393593621030745907350),(1503,10330361346455935041553),(1504,8633945522391504650385),(1505,101167352160420),(1506,8634116660276118233255),(1507,139652204601409),(1508,9408830389920510238877),(1509,1031423831812808852),(1510,1144046262788087982),(1511,1148555360108077278),(1512,136901480063140),(1513,1148548761964372158),(1514,9335097462319832473764),(1515,1148550411231813822),(1516,864776896871931929),(1518,26297162157928486757777430),(1519,9408965512754617655479),(1520,1031430429688012948),(1521,7121298997547969536145),(1522,1126004372998119578),(1523,11437373174605322436639),(1524,1148557009711120574),(1525,16712016084),(1526,9408947493956987871391),(1527,136903493484630),(1528,16711745622),(1530,10330415389651463372805),(1531,10367606130769331109908),(1532,990909030104334357),(1533,9371909852130196578344),(1534,8264789916147530276873),(1535,136903426383968),(1536,1085498367650930864),(1537,140204713058533),(1538,11474397264393022095380),(1540,9408893426019897442449),(1541,1139511872942645421),(1542,1121523316177813670),(1543,963857191877664901),(1544,9408915966561176993964),(1545,7121271974300736553108),(1546,136354543083640),(1548,16711950536),(1549,954849988259815447),(1550,1026923531727184040),(1551,1013416031379914909),(1552,9076694401758298259591),(1553,990909030103941189),(1554,7261949424761318277198634274832406),(1556,16712032489),(1557,8892384591956029997215),(1558,9372081014208897974367),(1559,138001058799764),(1560,9076843046387409543207),(1562,9224227823600260079773),(1563,9408708773487305965734),(1564,68009752068147399820951688),(1565,1148550410023714975),(1566,8117409653534122811540),(1567,1035937873579024425),(1568,138552693170293),(1569,139105000104165),(1570,138552693219449),(1571,101167217803285),(1572,9334921797192333394068),(1573,1148553160883462334),(1574,124806919266468),(1575,1022418282630906004),(1576,12618104435501102194710),(1577,1067447680156934276),(1578,9150620954448621805607),(1579,13171443669380897226788),(1580,9408979023553700946079),(1581,129204764221589),(1582,1080963976730959895),(1583,1148524019664027807),(1584,1148555360443285615),(1585,2924853),(1586,9408978989464948195503),(1587,1148557009375518910),(1588,108203214782563847118823462),(1589,8523251547150365401238),(1590,7121271975400382398614),(1592,1121502422235496596),(1593,93696104730988573517668377),(1594,954848893111279751),(1595,15975272215088604815391),(1596,8892375604550803497161),(1597,138551887863873),(1598,9408947495606255337644),(1599,9297978755151536250903),(1600,1085473625417818272),(1601,77078097852481245260644511),(1602,125355601207437),(1603,93696437024583479422345241),(1604,626468390451434468412533047456),(1605,1080994217999442085),(1606,9335165022361691291829),(1607,1148557009710989502),(1608,9335079442970702160040),(1609,8302034753246813757597),(1610,2393557084698662332589892580884502),(1611,10330320812410021150725),(1612,8523251547150365376678),(1613,9408911461862038323398),(1614,8707908163813708046537),(1616,11363757332347545362452),(1617,8412584592957100097704),(1618,11363716799950899027988),(1619,1148557007630352543),(1620,1148557008100319422),(1621,17114833005),(1622,9408924972660920205478),(1623,869299739899117598),(1624,9408852908468268695711),(1625,106115154485412),(1626,11437512796089845473302),(1627,16980345019),(1628,1148557007630377119),(1629,8892393620597372362921),(1630,10330424396851120906248),(1632,1693419988130267191),(1634,9408852908469007302810),(1635,9408979024651333779576),(1637,1121531562716307637),(1638,93696104699460626541625351),(1639,887308094182588581),(1640,959366236768223379),(1641,1693419988264484917),(1642,846844682976075229385384714262),(1643,17047412862),(1644,93696104730988573316341785),(1645,2555846072693576652367855465283614),(1646,15237433991081979469849),(1647,106114684551231),(1648,10330415389101976133654),(1650,140204713058477),(1651,299617157098853675141968347156),(1652,140203706007647),(1655,1148524019664019613),(1656,140200484135007),(1657,1121531563320213673),(1658,37480722203628425615786028),(1662,1067469673342738564),(1664,262462633281657466569179283472),(1666,1639378441399271473),(1667,22972136520616394549673988),(1668,2804215866271247515654),(1669,106115154485396),(1671,100617462030484),(1672,9408979023552425943199),(1673,1697874653382606856),(1683,138552895250556),(1684,1148524020201087152),(1692,108203214755541699464142895)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728368,get4 s2728368 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728368 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaac1248291062d 0x85417d88170f8e 0xadc2db82488523 0x85439886451a72) (w 0x2e43df42ab8526 0x181419d801f082e 0x2d544568adb0636 0xbec38e8811101e)) (q (w 0x1cc42fb832d0806 0xc10a864503d6 0xa4400a831a803f 0xcb420182fb0f8e) (w 0x6424984188523 0x22cc3028603082f 0x218400f824b0522 0x854322871d1042))) (q (q (w 0x7ac17d82ab0bee 0x16de00182930cf6 0x13ee3ac84fb0df9 0x124c438885f0831) (w 0x1bf427d8d068dfb 0x180c24982950b6e 0x1c7414888b30c0a 0x19ec13b832d0806)) (q (w 0x92c01d82490526 0x1cc410a86450c52 0xc6a13bc0030bee 0xd943a844fb83e2) (w 0xbbc36f43658e76 0x17ec388467b8d32 0x1d66250877c8dfb 0x20de56d887f1209)))) (q (q (q (w 0x184c30a849f03bd 0xd920efc6911116 0x318c302485f8cd6 0x156a430c71d0636) (w 0x3442438c5f309d6 0x1cbc55449058e82 0xa4c4db498f8e4a 0x4d24c9c9f1150e)) (q (w 0x1e645614995820e 0x43c54249979582 0x26662e0897a821f 0x1c420c5ca990315) (w 0x26763ae899b8e82 0x34224cfc6990ef9 0xc09c81370172 0x268607d85228173))) (q (q (w 0xce24d1c649138d 0x269607f874d1206 0x145a3a1c0ef0e85 0x14b24d3c74308a2) (w 0xcea4d7c73f0a06 0x236a502c1090606 0x28e6083862b106e 0x297a5b8c54b149d)) (q (w 0x39c5654bdb8f36 0xbcc5584acb86d2 0x1bc259acb3517e7 0x2af2603c5d90ba6) (w 0x10ac28b4c178f32 0x16e42da8a828857 0x25dc2d989868b73 0x1e6452f45b98b72))))) (q (q (q (q (w 0x30ce55f8ac1184f 0x295a631c79f1591 0x1c9c4f74c6f8a96 0x1ccc53f4c9f8e4a) (w 0x17fa64fcc9f13fa 0x111c61987790b1e 0x9b4338863f081e 0x10041648acf0282)) (q (w 0xa2459c82dd07f2 0x1c145f0854d0a96 0xc94184870f0e16 0xda4073832b03ee) (w 0x504558828a8283 0x7dc19283071596 0x5061b480e70656 0xfe456783891619))) (q (q (w 0x7dc0a082f318de 0x152c1b480e70656 0x1e94560414196e2 0x18fc3418c10888f) (w 0x4447545ff8e7a 0x19c6489800f0016 0x23ae273859b0be5 0x2b2e1e6835d0691)) (q (w 0x304626e85cb0be5 0xcd2619c8ad11ed 0x148a65fc3bf0216 0x10da2dec1010b7a) (w 0x1c3428b443790d6 0x28c60018a309987 0x1ed23d8c0030f61 0xc3e047b58006)))) (q (q (q (w 0x1ede00187b68f83 0x20823dfc0030f7d 0xc41148218006 0x2076001881c9047) (w 0x1fda40cc0031031 0xc05e47f78006 0x33260018d00817b 0x8f2671c0031a11)) (q (w 0xc66d423d8006 0xe00187f299b7 0x26ca3f9c56b0bb5 0x296a675c9b50a66) (w 0x203410e4ced8cda 0x7ac4da480d8f7e 0x124c3474cf794ee 0x1c742fb89290c06))) (q (q (w 0x1ec43e54cf983d6 0x1efc403406780ce 0x1cd45c141f583ea 0x1cd439b8aac8f97) (w 0x2c00788d8900f 0x1b5a67dca8b0022 0x11ca67fc69709ca 0x133446b4d018f82)) (q (w 0x12941688be90ad6 0x24e43138b1d162a 0x144c4964d0399ca 0x24f443681e30652) (w 0x24d468187050e6a 0x2c5449c862718ce 0x310c4998b1d0d12 0x7241fe4d038eba)))))) (q (q (q (q (q (w 0xcec37c86249a0f 0x239c46d884316ce 0x340e681893a9a13 0xf544928af11239) (w 0x1d62686c3af079e 0x1d7c2d3449f893e 0xc6a3acc7770efa 0x9c1334d1183d6)) (q (w 0x3644a94d1584da 0x346615281809a2f 0xc5c18c801d03e9 0x7d614f83fc803b) (w 0x2e4a5e1c3571785 0x28a61a48a290442 0x280a5c9c3d90f2d 0xd5c4224a038e8a))) (q (q (w 0x1ccc08383389a37 0x152452b4d1d85f6 0xbcc4df4d1f94d6 0x13ac36b4d219562) (w 0x1dda691c6810d06 0x2ac2692c6810d0e 0x33ea695c91305ee 0x120423d8d2d8f4a)) (q (w 0x2ae468f8ab5090a 0x1242254d2f9a4a 0x295c32a8d229a63 0x2ac2697cd2f1562) (w 0x192c31b4d338caa 0x18dc02a86349a6b 0x18ac31888e69a6f 0x34ee2a68a6a8c63)))) (q (q (q (w 0xc6a637cc6f14d5 0x8545c64d3d964a 0x151c6968ab89a7f 0x1214240847b1a4a) (w 0x1a0c17b8bb09a5b 0x2ec6340848108f6 0x2ac2696cd2d14d5 0x154e2aa85531762)) (q (w 0x2ad25d8c6471a41 0x2ad22a9c5531a5a 0x154c6968d419852 0x34b607f83348aa7) (w 0x1946954d43842a 0x210c6a18d209a8b 0x25fc4fc874d11ce 0x235c1d783d5079e))) (q (q (w 0x11ec24084850aa6 0x1c4c6978aa50e46 0x2ae460b8d251572 0x1a0464e45539a4a) (w 0x348c5584c178d0a 0x34865458a57193b 0x34bc5528bb10aa5 0x2ec668f8ab48aa7)) (q (w 0x305c53545538aa6 0x1ddc55c4c1794ae 0x348e34086870e26 0x295a697c1a7026d) (w 0x2a645588c170cc2 0x351e39a878e982f 0x276c1b48c5b064d 0xb3c31881e303d6))))) (q (q (q (q (w 0x27e410a8a391272 0x1cfc3a085ab14f6 0x19143c787930e0a 0x154c6a38ab5137e) (w 0x18c660b86870d06 0xd2a51cc2151471 0x34c6714a7b846a 0x18c43cf8abc98b7)) (q (w 0x352e6a289be9a93 0x1e6455c821f14d5 0x1a043438d491516 0x93a10fc631157a) (w 0x1e7c67d4d499a8a 0xa641cd88209a9b 0xc5c301801f0556 0x203c5aa88ad16ce))) (q (q (w 0x1c740f582491022 0x276c10a82fb1572 0xd841b589f91a4a 0x19142fb8677059e) (w 0x16da00fc9bf182e 0x34fc18b83b90532 0x2b6c5aa872905f6 0x22b4301880f16ce)) (q (w 0x19142fb81eb1022 0x19de2998a6a8557 0x20461a588730699 0x120424286770489) (w 0x87e10f8ab508f6 0x180a33bcd4511ad 0xc1453d4c5798ae 0x31a219bc73b066e)))) (q (q (q (w 0x2d9c41b83350f06 0x194126880f15b6 0x8543948645020e 0x29ec69d893894f7) (w 0x27e455882f70ce2 0x11ec14482cf066e 0x18742a984850902 0x18c455e8c17137e)) (q (w 0xb3c6a44289843e 0x1c543a688e7102e 0x19143188abd0e52 0xd2a19bc9bf182e) (w 0x3de18280f710e6 0x235c19b81e31965 0x11ec240848518de 0xcd219bc289156a))) (q (q (w 0x41c14987838f06 0xcdc4fc82151472 0x239c46d884316ce 0x11ec63788d70e9a) (w 0x26fc32284850902 0x87c3188abd0e52 0x305c1448ab50e2a 0xc6c27c8ce28513)) (q (w 0x25fc2e08aed0a46 0x3d46a589390226 0x93c10782170692 0x205c3e3887f0492) (w 0x21b424988e711b6 0x154c167851f0e9a 0x18c455e87290c8a 0x305c0f5871d043e))))))) (q (q (q (q (q (q (w 0xcde14489db137e 0x2ec2439c7ef19c1 0xaac1244337866e 0xcdc4fc821512ff) (w 0xa244ed871d03d6 0x26fc60b8645059e 0x10d2144c631157a 0xcde38a87290c8a)) (q (w 0x8544fc835f0ced 0x7ac19b8249049e 0x1214240847b059e 0x18c455e89bf0c8a) (w 0x305c144801f156a 0x27e453d8d2a803f 0x276c1b4835511ae 0x2af410f8289003e))) (q (q (w 0xb3c4df8c170c62 0x2fcc242848108f6 0x14a42a78a8a803f 0x1a143418a570cb2) (w 0x1e3a10fc01f154a 0x32746a642498e7a 0x1204242821f156a 0x2a941248abd08f6)) (q (w 0x1a1c3418553003e 0xa260838836843f 0x295a19bc1070a41 0x144ed421f843e) (w 0x10de3e08436886b 0x7c5528d3314ad 0x1bec44c401f843e 0x195452b421f8676)))) (q (q (q (w 0x1854667861288f7 0x121608485228903 0x2a2a2a9c0510465 0x1eac55a46318f56) (w 0x1a1665a88988cef 0x21fc4738843020e 0x1e8455a472991b6 0x29ee07a8ce693b7)) (q (w 0xcd25f9c2590651 0x1eac690451d8a3a 0x2ec65d8801f142a 0x8540f5871d12fd) (w 0x434612497f8c8a 0x30a433b4c178866 0x19de5d8801f142a 0x1a044f387a71571))) (q (q (w 0x2a2c535801f142a 0x19de5d88d410cee 0xc8a5d8cc291761 0x2ec44ed4c258e0a) (w 0x19dc55e801f142a 0x19de3368a56803f 0x31a2468c82311a1 0xc5a45acb91116a)) (q (w 0x1b625c8c1eb0e3a 0x7c340868308f6 0x1a1c3a08bde88f7 0x19dc36c46878d06) (w 0x19de00f86810d06 0x4dc0f581070869 0x244c03281b90496 0x190433084ef1532))))) (q (q (q (q (w 0x239c3f8881714ae 0x190469186db0e9a 0x1a04341801f0db2 0x85468f8ab50e46) (w 0x1a1c4fc8677137e 0x295a21ac47b154a 0x10d4545847b89d6 0x7c34086830db6)) (q (w 0x2af43cf8a8a886b 0x285468f8ab5086a 0x1a0c36d847b1562 0x24e4558801f0d02) (w 0xcde2d98336803f 0x7ce30281f30c01 0x28a21ac2fd062d 0x2ad210bc2170866))) (q (q (w 0x11ee00f8d1f0f4e 0x29aa33bcd1f13b5 0x2ae433b8abd13ce 0x18c4340801f08f6) (w 0x7e68f8ab5003e 0x11ee40e82130f6d 0x1f02318caed0635 0x87a33bc0fb020a)) (q (w 0xe6083803b0072 0x87610e88191015 0x13f210fc59d0ef9 0x1a062da810b15da) (w 0x1eda341c3af19d1 0x86c60b4687821a 0xac415b86249017 0x17dc148824a8c4b)))) (q (q (q (w 0x834134429183d6 0x7c2a58a6a9227 0x173c482401f94ae 0x6a40808ce69273) (w 0x10cc29249bf8e4a 0x113a4edc6770f82 0x118405984cb012a 0x1184275855893cf)) (q (w 0x2856032824e93f3 0x9e252bc84b0785 0x29ae0e6859d10e2 0x2a2e0df81cd12f1) (w 0x2a664ff8b151401 0x21a552c155032d 0x156c26e84ed0016 0x604152869d0ebe))) (q (q (w 0x167410f87790be6 0x220226ec01f039a 0x340c4a0488186be 0xd32558c923127e) (w 0x18ea55ac35f079e 0xf2c1454ab98462 0x2af600f834d078a 0x1df40c7868908dd)) (q (w 0x5ce00a817288df 0x10025d8c6551959 0x18fa5efc36903a2 0xa643474c178d6a) (w 0xa660f588f7062a 0x7ac17d81e515c1 0x1e843cc8a1a95c3 0x1ac42fc8c9a9853)))))) (q (q (q (q (q (w 0x1d0455a4c698c96 0x31be3a08352956b 0xf623fcc01f0ff1 0x327663783d9803e) (w 0x32d634886610c35 0x24a21ac39b0869 0x59c1f74093856a 0x278c6858a00856b)) (q (w 0x33a61b4832a999f 0x261268fc75f0b85 0xac5174d218b6a 0x1d041e78c8e8057) (w 0x2794482896e945f 0x7941d283149a47 0x34ae35882489a4b 0x1cf42fc86b11a69))) (q (q (w 0x1d041e787909a67 0x34ee08a88bc9a6b 0x184a6a0c4c90dad 0x1c043094d458e0e) (w 0x352e32586129a93 0x1f0401080190495 0x2c41fd4021940a 0x2c600f836903a2)) (q (w 0x2b3a6a5c5f91a95 0x7c1454acf803e 0x23c600f88f08517 0x23b2580c01f1601) (w 0x7c24348ed803e 0x2e9600f8ba4890f 0x22fa615c01f1855 0x7c5a948bf803e)))) (q (q (q (w 0x2e5e00f8b9696a7 0x320a095c01f0255 0x7c0054c83803e 0x322600f8c888017) (w 0x30225e0c01f1781 0x7c5a84c09803e 0xbae00f82ea96a3 0x42007c01f001d)) (q (w 0x7c0974011803e 0x12ee00f84ba825f 0xb52234c01f08d1 0x7c2b142d5803e) (w 0xb4600f82d08ac7 0x1822437c01f10dd 0x7c4154609803e 0x189e00f86269057))) (q (q (w 0x22e2404c01f1011 0x7c2b348b9803e 0x10e600f84388acf 0x2f125c9c01f1725) (w 0x7c5144bc5803e 0xd541b48924803f 0x24c40e2891c9453 0x2c4744d4d9182)) (q (w 0x353e1d9882091d3 0x3546005801111a5 0x23526a9c0111179 0x35560058011001e) (w 0x4ae1798c810255 0x10041738acf07f5 0x255c0e289429aaf 0x3c4744d599516))))) (q (q (q (q (w 0x1a5430a48e98022 0x186a6adc66303f6 0x357633181fb0d2a 0x31f263bcc7711cd) (w 0xfda6afc74107b2 0x2cd26b0cb01166a 0xcac19288ed060e 0x358e3138b4491db)) (q (w 0x223600580111119 0x2d4433c8761068d 0x238416e8c0b166a 0xf1459a43478802) (w 0x320a6b2c40107f6 0xf8c57e47d58faa 0x359e2fb860295fb 0x29126b4c3e30515))) (q (q (w 0x320a522c705060e 0x7dc25286a118b2 0x2c743bc8705148a 0x1d745e583250656) (w 0xf643c84bcb9a1e 0x2d043cb4c598e82 0x230a687c70b060e 0xc2c1ca834b0326)) (q (w 0x64e3a0801f0516 0x354a41cc6671071 0x186a461c00b001e 0x18126a9c6630d22) (w 0xb2c0cd4d6b8bee 0xa2c39e83db0f26 0xf8c58d42cb9906 0x35b635387929637)))) (q (q (q (w 0x9b2165cb1b0595 0x242a58dc2f50cda 0xba41454b27964e 0x19b41348d6f85be) (w 0x35ce0808ce09ae3 0x339a6bac1c512d9 0x1c946bbc1010342 0xf741eb828a9af3)) (q (w 0x35ee558892687bb 0xfe416e82e70325 0x13243c64193879e 0x176a6bec44f098e) (w 0x35fe6478be9099a 0x1dda00fc3d9003d 0x17640c24d818d2e 0x3c0094d838ba6))) (q (q (w 0x20e26c2c00b0022 0x176467d483983fe 0x19b436e4d878ba6 0x34ec4ff4d8989d6) (w 0xe740f783169a77 0x2cac6578b48873b 0x2232595c10101ea 0x3c6a8488d801e)) (q (w 0x362e1e2828a9aa3 0x27a6501870f13d1 0x8a464c4d8d8cba 0x35860aa8d609b1f) (w 0xbc40434d9182f6 0x36440bb83f7094e 0x27c2043cd611602 0x30bc3bc44a79aea)))))))) (q (q (q (q (q (q (q (w 0x35860e28d64985f 0x19e43338b3504dd 0xb9c5804d7583fe 0x362a173c82d0802) (w 0x198c106482d8796 0x17ca6c5c26504da 0x195c4f44d9189c2 0x198c3488d4493d3)) (q (w 0x8341334d458ff6 0x2d6c6c64d939a2a 0x363626f86c696b7 0xff226ec4dd14d5) (w 0x45c5204a6b8c12 0x34c41364d958236 0x196e32d884c9a63 0x2f52426c44f08c1))) (q (q (w 0x1cc58d4bd583f6 0x2b345a380869637 0x2b3635a8636810f 0x291e1458ba7148d) (w 0x4ca441c8831131 0x17346c84899820e 0x1d7c34b8990968f 0x9441914d978efa)) (q (w 0x366e2e989909b33 0x185c30a803119f9 0x2d8639a8b6099fb 0xcac18381f70515) (w 0x1bfc3a84d9d864a 0x28942064d9f8ef2 0x71420048399072 0x368e35b89909b43)))) (q (q (q (w 0x29026d2cadb0dc1 0x1cf45c14da7844e 0x106c30d4da98d7a 0x17646cd4dab8d26) (w 0x36b61ed8d6e9b37 0x155a6d7c56b0b4d 0x1cd46794db18cde 0x113c039801a9b67)) (q (w 0x169c580847f03aa 0x129434c80f305b6 0x1ddc5998c4302ea 0x155c37f840107f2) (w 0x33cc58382f31b3e 0x6e1b7865b0cd6 0x3ce36f84570c25 0x2b942648d6f1a61))) (q (q (w 0x8a450189e90616 0x169e380861685b7 0x8e24f4c8310265 0x46c45e4a038576) (w 0xac466d4ae5822e 0x2ef61ed8bbc99b7 0x4ca698c4e50dbd 0x10bc2304db58352)) (q (w 0x19941b24db780b2 0x199633287509b73 0x340621984311a01 0x353a04dc09b0165) (w 0xf8c5f44d4f8762 0xb9a1f1c73d0d7e 0x2b3414542e78382 0xf741a9870f0616))))) (q (q (q (q (w 0x20b41fc4dbb8e8a 0x36f61ae82f30d32 0xd746b2875d0325 0x370603989e69b7f) (w 0x36d26e1c7e90265 0x36c41b24db58202 0x37165b382769b63 0x148a570c1e915c1)) (q (w 0xaf45a845738ae6 0x3726027844a9b8f 0x2a56329865f1529 0x22cc45588171b89) (w 0xbec2fb81eb0c06 0x372e34f8ace9b8b 0x1b3c16a4dcd8f22 0x1e3c2668c8e8d9f))) (q (q (w 0x6e45df4dcf8eba 0x2d544568298977f 0x37460dc83de8533 0x3f25e0c1c31781) (w 0x2ce44084dd386d6 0x1f1c18a4dd58696 0x2d965b288f69baf 0x2c741fd829f159d)) (q (w 0x17820e3c1c716f6 0x10b42304dd98d66 0x2b86570831a9bb7 0x4d26eec699159d) (w 0x1a645804ddf9062 0x3ca6f0c77707f2 0x319a079c69105e6 0x1acc36e4de38c4e)))) (q (q (q (w 0x264424686091bcb 0x106c3bb875f0ec2 0x193c2fc86910c26 0x37a62b589909bcf) (w 0x1ac46338ddd0db1 0x81c30b4deb9012 0x14431d44238846 0x159c26f86de9bdb)) (q (w 0x184c3af86090836 0x19245424def8c2a 0x4ec16d4df1936e 0x4ee114826d00ea) (w 0x9b264cc30b1931 0x1c1c6f74df3966a 0x37be3488c430962 0x35fa4d1c9a31541))) (q (q (w 0x372c58a8c8f0ad6 0x1afc31b4dcb8e7a 0x18f46218aa69beb 0x19244d44df78eba) (w 0x192455049d793ae 0x37ac52f89c71bde 0x3f44374df98c82 0x2afc6f78a9c9bf7)) (q (w 0x25ea6fec6410c8a 0x31b26ffc9731bde 0xcc2636c1c10226 0x37aa198c065035a) (w 0x19846f74deb8caa 0x1b8c0b5833a9bdf 0x319407b416b8dce 0xd541828741079e)))))) (q (q (q (q (q (w 0x1b8e1ae8d6081ef 0x27ca48fc91f1059 0x31964f589fb1bde 0x2a345278def1509) (w 0x38065808a6a9ac3 0x345403bc04500ed 0x2c00788929c07 0x4042534e058022)) (q (w 0x37bc52f4e07820e 0x67c66f4e099542 0x382e1ae83f899bf 0x31946df8e091585) (w 0x36fe6eb88e698cb 0x364e1ae82211b25 0x1822706c8310629 0x1acc0c24e0f8962))) (q (q (w 0x127c62186d90ebe 0x18542408613053a 0x285c50886910bf2 0x8ec3248647141e) (w 0x10ec6ec449f8c82 0xa2c5e28df49bb3 0x106c5c54df58e7a 0x379626f8de49717)) (q (w 0x1dcc4c8843b08d1 0x164c3bc47738ebe 0x1dce37f87729c23 0x14a4709c6b50515) (w 0x385634c87070ec2 0x170a70bc7730ef1 0xa2a70cc6b10d66 0x53c3be8e1b8d32)))) (q (q (q (w 0x38763bc87070ec2 0x1b7205dc6530175 0x114c5d842e585ca 0x2ca25cdcb9b0686) (w 0xaec36c4b298d66 0x388634b85c29c3f 0x387a6b3c6451acd 0x37a43c84e1f858a)) (q (w 0x1a5c3fc83d90d6e 0x1d7458e87790d32 0x366c4824de98e82 0x389636487f89c47) (w 0x1852713c29d0dbd 0x1dea714c481053a 0x38923bdc75f0b26 0xf6c6b44e258d32))) (q (q (w 0x38ae10785e09ad3 0x2412361c6c317d1 0x361c4824c07980e 0x38b63f58dd0920b) (w 0x38be2e985d91c09 0x4da5c7cb8f0a45 0x373c3614e3180ba 0x38ce66e87e88d87)) (q (w 0xa2a71ac6bf03b9 0x79418b4bbd977a 0x32c2bc850883cb 0xc2c3e183950197) (w 0x128e01684a28a13 0x346a2bcc5d1135d 0x19846d549af860a 0x36ae32a8dd89a37))))) (q (q (q (q (w 0x2812494c6451251 0x1c5c6604a058e66 0x23b61b388ec9983 0x367a6ecc3671ac5) (w 0x1c5c6524d9f86d6 0x53e3a2814e994b 0x12ea594c6551651 0xa5411e44bb8bae)) (q (w 0x147e38a851e847b 0x13ea2dec4f70b79 0x1d045c944fb8e3a 0x34fe3988d3e9727) (w 0xe7221bc407086d 0xd9c6ba439d8e3a 0x35961ae8d649aeb 0xd1a6abc3671aad))) (q (q (w 0x7345cb434786ce 0xb9e1b982e69c6f 0x241270ac6531c29 0x1ccc39449059272) (w 0x202e399880a8e53 0x291249cc3671689 0x1c146874a45860a 0x4ae1b3812a9a1f)) (q (w 0x3402043c367010d 0x197c0ef4407880e 0x5ae398816a83bf 0x22d267cc64519f1) (w 0x1ccc01c48b58c8a 0x340606c8d788073 0x3712595c32d1655 0x1ccc2b94dc58c8a)))) (q (q (q (w 0xb6e32b82da8ae7 0x276a13bc1eb04ed 0x64c6b249db8e5e 0xdb61b68bca8327) (w 0x2324b3c9671311 0xd7c401408d86ba 0xaae38e82aa9313 0x21a095c1c50255)) (q (w 0x1dfc5954087837e 0x2f2e38e8dc49657 0xdb20c9c35d0325 0x19a43a8436d91da) (w 0x219438081de9b8b 0x38e61ed856283bf 0x1de43be87611c35 0x137c35d86dc9c37))) (q (q (w 0x1ddc01484009c77 0x1bfc38583528053 0x5146d687929c7b 0x160c3144dad8d6e) (w 0xf8c71c8c668c53 0x6bc09943e38eba 0x1f263e487e89c73 0x8ca0f4c1e90635)) (q (w 0x19546d58de50576 0x38fe1af8b968577 0x2a016c02d0859 0x1182720c0070576) (w 0x36ac15d8e43808e 0x137c720842d0586 0x220c37c8bdc8587 0x25c2441c1070e66))))))) (q (q (q (q (q (q (w 0x2c008800f1906 0x1cd45c186b70d72 0x39162d585b51907 0x25cc3ea87bd1c5d) (w 0x1f5667287350eba 0x17e432686bd0fe9 0x42c5c78cbe8feb 0x6325c7c7330b82)) (q (w 0x2b6c4008855056a 0x32220d1c1a31082 0x38be0e882b586d2 0x18f44dc86431375) (w 0x26dc3238a869c8f 0x392e32389c09c93 0x39364e386471559 0x1d74633856107b1))) (q (q (w 0x1d7c59485c29c9f 0x1bfc5664e518dfe 0x1c04387834c9ca7 0x1f5e3eb8a869cab) (w 0x395e49986431269 0x294a65bccb70515 0x396e5288e598c86 0x3c008800b0825)) (q (w 0x397e38387789cbb 0x39866da810115d5 0x293a731c0651229 0x399e5258e658a8a) (w 0x2d965aa88ad16c9 0xc6a575caeb0265 0x39a617f80fb13d2 0x3ee27c80fb15d5)))) (q (q (q (w 0x30ca293c5270265 0x2ffc5374c3396aa 0x163c2cf888c9cd7 0x39be1e78dce9cdb) (w 0x6844888bc112f1 0x168c3be4e71835a 0x379e6f3855c9ce7 0x18c273ac2f707f9)) (q (w 0x1fac3f48b5510fe 0x39de60a8a8e8c63 0xb845a84e7994de 0x2d461e582e187fa) (w 0x38763a286551c39 0x24645618655025d 0x39d4486412f94be 0x23dc54d4e7b94da))) (q (q (w 0x150c52f48f793ba 0x39fe3248c329cfb 0x28ea25ac4b5086d 0x2e022c5c58b0b32) (w 0x4e22ccc5f90c9e 0x150c4d84bfd97fa 0xee01d84369d03 0x371e1fd8dc70801)) (q (w 0x99c68a82a30419 0x163c2cf89909d07 0x385670a87789d0b 0x2cd468a865d0ab9) (w 0x2b2c1a58d950616 0x8a43a2835d079a 0xbcc6de86de9597 0x196e1ba865a9a2b))))) (q (q (q (q (w 0x36162c7859f1b09 0x16762cb859d12a5 0x171e51d85c710e1 0xe5e1cb83a31041) (w 0x16ec27b87550ad1 0xe641d288208ad3 0xef427c880c8b77 0x21fc66e88370a46)) (q (w 0x41c19684030e66 0x298c5ac8a928eab 0x41c71c8a3712ae 0x344638e8d1090e3) (w 0x2b826cacc1514dd 0xee429186e509f2 0x84c19684030b66 0x2b8617d87330676))) (q (q (w 0x1cf458a8dcf1d09 0x34741d78ae1158e 0x1fa45aa8adb10fe 0x29bc55981070fd6) (w 0x3a262b58a3a9d0f 0x1482745c549139d 0x1ccc086833b0086 0x3a3e2d187789d1b)) (q (w 0x109400780110819 0x2ec36e4425884e 0x3a460e68dc6884f 0x18d4594864f04f1) (w 0x28ec26384cd0ab6 0x5ec0c085770952 0x73410f84dd1cbe 0xb8213cc9530b3a)))) (q (q (q (w 0x60468c8ad5105a 0x13362a189ce85c3 0x101226ec1051c61 0x73410f877905c2) (w 0x10c19b42e18b46 0x41c43f88370eaa 0x385473944058b66 0x16c401d455b8b46)) (q (w 0xcf201dc5230a4a 0x17643e5433d820e 0x11d423c85da8b63 0x145c34c84a28eab) (w 0x178c3af84ff0eea 0x17cc05a80b3099e 0x263427881d305ee 0x1212251c59700b2))) (q (q (w 0x8445c6448589f2 0x4346664ad5877a 0x2a140f58602821b 0x4ea666c6890d22) (w 0x4ee1af865705e6 0x1df43b086991c01 0x3743df4e018ef2 0x55c51d40d581aa)) (q (w 0x35606a85ba82af 0x2d1c2d2815702f5 0x33c06a859d12a6 0xbec5c8415794d2) (w 0x59c5aa8d1082f7 0xbec5788c951076 0x1d6c3bc41678216 0xf3c413475b873e)))))) (q (q (q (q (q (w 0x20b2413c74106be 0x38561fc86df0d32 0xca2718c7411cdd 0x37427d4e738416) (w 0x35fc2c787789d27 0x3a563ae8741079e 0x32ae0f58cab10d9 0x2b0e55f879f1585)) (q (w 0x2d7274bc7ab157d 0x28bc1ae86c3032a 0x6561ea87411aca 0x4ca361c215106d) (w 0x41c17d82150f92 0x187c24a8c649acb 0x2b6c43f8ad715da 0x34043f48e4b15ce))) (q (q (w 0x146408085b51ae6 0x2a9c49d87170e4a 0xcec1d28cda95cf 0x2d5456d8ca51a3a) (w 0xbec09987eb0fd2 0x336e06c8725020e 0x1a743e388ad11ed 0x2bcc47388dd0d12)) (q (w 0x2704725859f19a6 0x336c4fd8195180e 0xc445538ae71302 0x36455787250efe) (w 0x285c5ac895f0362 0x37413b41959276 0x2d5440988b71a22 0x1a7617d883b107e)))) (q (q (q (w 0x218441988130041 0x28143da80dd09f6 0x19142fb869d021a 0x218610a82fb03d6) (w 0x1b9441183a50631 0x337429183bb076e 0x1fac3f48b5510fe 0x40406c82fb1ae6)) (q (w 0x107c52d48238b6a 0x1c740f18a9d1aa6 0x270c5aa8319062a 0x36471c8d650fd6) (w 0x2bda47bc2fb020e 0x35cc73087eb16aa 0x2b5c6ff4aaf81b2 0x2b6c43f833b0c3e))) (q (q (w 0x339c3f486410c86 0x1c9406c81b10266 0xcb419e82fb0e2e 0x21b41898ce695cf) (w 0x2c744ac86890c86 0x2bce38b875d1886 0x2bde09988311949 0x198c6c286b70db1)) (q (w 0xa6a9cb170d22 0xc5c31283b703de 0x210c3e38b6719ba 0x17dc66988e711b6) (w 0x34c6a989590c86 0x6ac5798af701b6 0x2b9c4ae89430b6a 0x100c17d87170e4a))))) (q (q (q (q (w 0xbcc196833d16b2 0x3a341dd821c92bb 0x337441b83a50732 0x1fa457b8adb10fe) (w 0x16d40d28d7301b2 0xbec551897d12b6 0x251a579c32d067a 0x2d645798ae712ba)) (q (w 0x334c481849492bb 0x2b9c32382151286 0x256a6a9c2fb0e4a 0x354c6fb897d1a02) (w 0x25765ac871712ba 0x2a8c6218643152d 0x3640d88ce719b6 0x354e08387170e4a))) (q (q (w 0x191c10a824119a5 0x163c58a424185f6 0x2bc41d783f89bef 0xdcc17988e71086) (w 0x2c746ee83f89bff 0x30ec7368b149bbb 0x163c0c54e3987aa 0x1f4c3ae8b151886)) (q (w 0x3a36680894a9cc3 0x14646ee819306c6 0xbcc11d87170eba 0x1dfc3218c6486c7) (w 0x24921b1c51906c6 0x2b3c6bf87411d1a 0x2c5458e858f0d32 0x31965ac87170a32)))) (q (q (q (w 0x2c643a08e6f1cd9 0x319432386431356 0x1dfc2f2876b06c6 0x37dc6bf436396b2) (w 0x32bc4b687411633 0x1dfc2f2851906c6 0x31960f5886c86c7 0x37bc54e4df78d12)) (q (w 0xbcc1b983f89cdb 0x21fc62883189cdf 0x4cc3f587e916aa 0xbec08381b101b2) (w 0x136404980aa98a3 0x1fdc3ec805f00f2 0x10c427b85bb0006 0x148429183bd0436))) (q (q (w 0x21fc66e88370fba 0x4cc3f487ed15b6 0x3641d2839901f6 0x70c4b0891518a2) (w 0x2acc51f819f037e 0x41c0c182fb0b66 0x25843f48a1280bf 0x38041d785a319ba)) (q (w 0x24f4083805f07fa 0x1e62d982e705e6 0x24f41be805f1855 0xc6202fc32d0622) (w 0x21fc2918aed0dca 0x24e3f587e916aa 0x2dca055c4df14b5 0x3a1441680ab19da))))))))) (q (q (q (q (q (q (q (q (w 0x36f41ae877d07f2 0x344473640ab85e6 0x2d5443f8aed14b6 0x36467087eb0fd2) (w 0x16ee49e81011386 0x8f2049c0930265 0x344419882fd1a72 0x37f454e81eb1866)) (q (w 0x17b426c8a5b1bde 0x1fc45aa8b671152 0x1dac6e887eb0fd2 0x6c406c857d1386) (w 0x38b2198c5a312c2 0x31444fe47dd96ca 0x14641738acb127a 0x7ac3184a138bca))) (q (q (w 0x36454e8d730e3a 0x146449e8de70202 0x37469246319386 0x1ab446487b51032) (w 0xf437987850572 0x64429085230972 0x2d54400888511f2 0x210442181490296)) (q (w 0x42c5788c951076 0x87206ec2fb077e 0x337441b8001077a 0xe6409987e9080a) (w 0x284c06c81b1074a 0x8ec30e85b31566 0x179456589fd020e 0x6173893d0a32)))) (q (q (q (w 0x5262d181bf1c01 0x8760838e870265 0x3a1410782471bc9 0x2ec07a8e1d06a6) (w 0x344417c8aed14b6 0x1fb45aa887f1026 0x1946e887eb0fd2 0x1d141e683c1122a)) (q (w 0x2a740f5821d13fa 0x24f46f380d90362 0x5244b085e50a32 0x190c704421d9386) (w 0xef663b8cc0848f 0x297c33684df1a29 0x1df42c7859f0b86 0xebc1de8a011b7a))) (q (q (w 0x1c5c68089411cde 0x1b0a1dec247130e 0x38645dd46ad8216 0x15f42c7859f0bda) (w 0x1de437f84688d87 0x2b5c234c42f0d86 0x1fa43f8887f1152 0x1482464c1a51ae6)) (q (w 0x210444288a508d2 0x4ec500810b15e2 0x39bc1b983af0802 0x14640d288c91282) (w 0x394a09dc65705e6 0x386c3bc8e5f044a 0x195c09d89650b46 0x28046578e0a8277))))) (q (q (q (q (w 0x5244b281b119b6 0xfa417382f31282 0x2462234c1831576 0x336c6e88caf0782) (w 0x60c55d83e901b2 0x1e8c50c48c98362 0x1eac1564a13958e 0x208c58842ad9426)) (q (w 0x327c5ac89611566 0x208e6f489fd0a32 0x284e1ea8c3b198d 0x240450988231305) (w 0x1dfc1f4876b0f5a 0x347443988409047 0x208c55f48738216 0x3640d88d649047))) (q (q (w 0x235c57383629427 0xbcc33681451aaa 0x179428c81950aba 0x2c542cf858f07d2) (w 0x152c6b18a589577 0xd8a55dcabb06e6 0x256c1f4891b12ba 0xdcc6b1436396b2)) (q (w 0x2d6455d895f06c6 0xfec17b81d486c7 0x35fc3a0837d1bba 0x2c742c78699159e) (w 0x14645ac8311162a 0xd8c1f481950bca 0x37740a183fc92bb 0x50e58e8699159e)))) (q (q (q (w 0x25cc59786ad1361 0x1b343c985ab14a6 0x2c7434c8acf0286 0x262c3a688db104e) (w 0x296438b87250a96 0x50e1b1895d0a96 0x21cc52c854b1275 0x35fc74a83af13f6)) (q (w 0x257c4c08b150b1e 0x14640a1873d1bc6 0x35520a1cb590bca 0x2c54730858f1956) (w 0xf5461d87d31c72 0x35446a988d686c7 0x2c540c9858f1b0a 0x1dfc1f4851905ce))) (q (q (w 0x1f4c0c18b590eba 0x64e1b183d51876 0x64c0ca854b14b1 0x167c378419387d2) (w 0x378c58a8dcf0b1e 0x50c1ea81930e7a 0x152c52f41439046 0x386c0e48b508327)) (q (w 0x2efc4b289190b46 0x64c4a081011ae6 0x236c3f886ad1402 0x271c726874d11ce) (w 0x14642dc8aad0e2e 0x38ec68f4195930e 0x168c2d28e1b0ef2 0xd8c1de896486c7)))))) (q (q (q (q (q (w 0xbcc0c9855d0cda 0x2d3c2f28519032a 0x41c1204195955a 0x5244648964877b) (w 0x239c3f881931282 0x11a44e38e4d0e9a 0x1c5c5618b4f032a 0x64a0cac1430f3e)) (q (w 0xb8c1b148238f3e 0x34044b285a31c36 0x25042ae86551bf2 0x2b0c2f285191046) (w 0x50c4c381950e2e 0x16e44c3813b0f3e 0x50c3cf8ac30a32 0x1ec464413b832a))) (q (q (w 0x5246fc89650e9a 0x11a44e381931282 0x1c5c3cf81950276 0x1ee0a18ac3169e) (w 0x1fc422c8bf90265 0x359c4c888b31c76 0x1c740f587090ebe 0x2a743bc868905c6)) (q (w 0x168c2d2877d1c36 0x4040d589611bde 0x2c3449e85bb0aba 0x16cc2f285191386) (w 0x42c5d08af08277 0x38ec1d54195877e 0x168c2d28e1b0ef2 0x27f41df887312c2)))) (q (q (q (w 0x24f42ae866d0156 0x146409d82f3161a 0x37209dc9830bca 0x1df206ec5b3034a) (w 0x19542d185a51c2e 0x1de434b877286c7 0xbcc6f28e850efa 0x19541b189610c62)) (q (w 0x4ec5548b0d0aba 0x16cc2f285191306 0xcc43ee413b958e 0x27f41e683c1122a) (w 0x874554805f0c8a 0x258406c85b31386 0x27f202fc93d0292 0x455480790156))) (q (q (w 0x37bc4b08a9d00be 0x4ec586855d0292 0x2d3c561807b158e 0x62f285190286) (w 0x190c1d78c6715e5 0x249c6808873093e 0x1adc3fc89e5165a 0x163c507894d030a)) (q (w 0x1de462186990b46 0x1d74188896f163a 0x17e50b87d30e2e 0x25346a98b2d124d) (w 0x360c5e78d231d1e 0x285c3e9805f0306 0xab43ae877f0f56 0x2abc588405f8002))))) (q (q (q (q (w 0x1de464f85a312c2 0x14644c185b51bd2 0x2c4203cc75d1432 0x27f428c8c9f11ee) (w 0x25840da875b1c46 0x366c5e78aa91d1e 0x3a5c03c875d0fa6 0x4156805f1432)) (q (w 0x17e22b86dc8003 0x1e658983691665 0x117c16688f1046d 0x13bc71d84cf0cda) (w 0xff43c981d50bb6 0x1f9203dc2e30d72 0x26a409b82f30cda 0x78c47383290fe2))) (q (q (w 0x190c51c886d0e9a 0x39ca055c7250e2a 0x4ee58e86991bb2 0x25ac57c81ab0155) (w 0x2400682390276 0x1ec145839502ba 0x1e42ae8d7b067a 0x1dac5678d7f0e0a)) (q (w 0x1d7462185191bc6 0xcb458e86990d12 0x5741ca40ab8bca 0x4ec03d80090516) (w 0x2ac03c89d914a6 0x35fc3a087051bc6 0x1a643ae8c43159e 0x1e628c85e5163a)))) (q (q (q (w 0x27cc19481e310d9 0x1ee38289c913ea 0x25ac35b800b0275 0x1e42d585b50f26) (w 0x35fc382874100f6 0x144c3448699159e 0x2c5458e8c430b1e 0x1f4c5ac875d0bca)) (q (w 0x236a03cc5191bc6 0x2ae315807b8d5a 0x1d3437386e50ae5 0x392c10a86ad11b6) (w 0x337449d413b8e4a 0x18ac15188db19d2 0x35fc54d86a1075e 0x4ec553873d1b96))) (q (q (w 0x23b44fd8c5d1382 0x27742f285191a16 0x2a9a09dc9810b6a 0x35fc3a6873d0c3e) (w 0x148429183af0dca 0x21fc41b8cdd11ca 0x146409987e90fde 0x50e4c081010e4a)) (q (w 0x24ec0a18e3113f5 0x1bc409d80cf01ce 0x16d458e858f0b3e 0x257c4c08b15034a) (w 0x17945ac807913ba 0x1e63cf87ab0002 0x305a09dc0ab1c11 0x267c72f8cb70dfe))))))) (q (q (q (q (q (q (w 0x2f8455041438ef2 0x4cc3a680cf0e2a 0xebc66e87e911b6 0x271c0a089391282) (w 0x42c39282470276 0x170c6d58a5e8277 0x10bc0a1858f0b3e 0x21fc41b8521041e)) (q (w 0x30ba0c1c62b11b6 0x227c09986c3019e 0x25041d78cdd0fd2 0xbcc32b83671272) (w 0x384a0dac5e50282 0x383c25886d9102a 0x2a8434885f90c96 0x2ab40da89c70306))) (q (q (w 0x6942f2810b0276 0x4ee4f1896712ca 0x43c4d1871519cd 0xfe4416891f0406) (w 0x7544a082f70202 0x32cc45f8a27019e 0x4ec5008ccf06aa 0x261c4b38965034a)) (q (w 0x1e44f18ac30b72 0x1c9400085e50a32 0x21fc66a40798f3e 0x1d3447388db1086) (w 0x4ee1d7810f8e4a 0x60e38a8649021d 0x30940678ce715fd 0x1c5443681e30652)))) (q (q (q (w 0x2fa20dac7050c86 0x190c05581b50276 0x2c74344810b0e4a 0x1d746218a0f0e2a) (w 0x2c542c781850d6e 0x3662055c7d31396 0x178436e870f04aa 0x60c4d686571936)) (q (w 0x2f3c1d784c70982 0x1adc0558a1118ce 0x310c2c78a0f030a 0x1f4c3ae810b162a) (w 0x25340d285b5142e 0x2ae4b789cb12ce 0x35fc35c858f196d 0x27943a083d90ff2))) (q (q (w 0xab450b8ce50156 0x42f2851900f2 0x16ac2f640798f56 0x1a9c43187930b5e) (w 0x180440582930042 0x22b443f8b67114a 0x23940f68843102e 0x21b447388dd11b6)) (q (w 0xcb420182150c56 0x17dc32187150e4a 0x8407b88d28043 0x2c0d98dd91c72) (w 0x3c6aa88e90022 0x163c6c286890ce2 0x2c7428a8e610afa 0x1f4c6f18c3b162a))))) (q (q (q (q (w 0x2702055c3d516b2 0x7d41b3819f0042 0x15f42fe86a1191a 0x1cf45538689162a) (w 0xb2c0e08d028043 0x1d320dac0f5020e 0x6d40b5c16b1a12 0x19e44e08e4b042a)) (q (w 0x8454d869f0516 0x1cf435386c1154e 0x17646e789fb0f26 0x163c2cf86f1180e) (w 0x2ac4ee8b15163a 0x2efa010c72507aa 0x152c4a080ab820e 0x18ac47387f114be))) (q (q (w 0x24e41e089c71232 0x7dc19141b593c6 0x64c55841ed86ce 0x28c28e876b1472) (w 0x239c46d884316ce 0x7b44e382150c56 0xf1c1e885630e16 0x278c0da83af1602)) (q (w 0x1c2c0f641939c12 0xd9c49c8de11602 0x70415a41b585e6 0x41c5df812e83eb) (w 0x239c3f881f51282 0x4be4e385fd0c56 0x1b642c7859f1c31 0x1a443258b3d1c1e)))) (q (q (q (w 0x64c556812f1542 0x4be01089e3036a 0x64e6058e0f0415 0xd54659817101de) (w 0x6d40978a01199e 0x401089e31586 0x30ea010c0790f3e 0x158c0c2812f87b6)) (q (w 0x360c58a8afd0b1e 0xab450b875d0fa6 0x863d580790042 0x1fa408f89450265) (w 0x3f41b486ad127a 0x310c55488ff1b9e 0x378c3d689c3198e 0x1dac1f486271bb2))) (q (q (w 0x1dfc4b38961147e 0x37a44fe810b0eba 0x2443ec80bc80f3 0x14840a584b9007a) (w 0x221416c818d0322 0x215442083ef1002 0x42c10a86ad17ce 0x21fc340403d876a)) (q (w 0xe8c468409195b6 0x52c15c803d0d5e 0x2004149818d0322 0x2f9c41f8841116e) (w 0xf61da810b042a 0xc1c31f82c107c9 0x390452d41f58e1e 0x24f210ec3290416)))))) (q (q (q (q (q (w 0x874067831d10e2 0x319c5e784c703ea 0x2a7401e8aa90e7a 0x310c23f84ad0d6e) (w 0x270c04887e9198e 0x6942da8ab30bca 0x1dfc4b389611306 0x27f467287d30eba)) (q (w 0xf650c89df1bd2 0x145c2ae866d00bd 0x130467686dc80bf 0x39c6ce836d05be) (w 0x331c35b823b06ee 0xc1c5f941f593be 0x1b7416f8d6f1b3a 0x17b406784d519da))) (q (q (w 0x33743f4889f1b6a 0x6942da81f5127a 0x27f41da896712c2 0x15f466386b71bd2) (w 0x286401e89df162a 0x260c0d285b500f2 0x44ef896712c2 0xf60108abf0042)) (q (w 0x9fa03cc54b14b5 0x1ed40c886ab0d52 0x19440088f90f0a 0x1bcc27c806300ba) (w 0x2e3c23388411086 0x4041df82151a86 0x2bc035867483eb 0x3a1427180991c2a)))) (q (q (q (w 0x20b44cf82030542 0x75452082f707f2 0x32cc45f80e501de 0x7d44fe83551a16) (w 0x260c4b38a3f0c3a 0x32da04cc93d1386 0x1b7433d8e850d6a 0x296c05d84ef1bca)) (q (w 0x1fa45df891505ee 0x4042da83bf19ba 0x138c35986da843b 0x50c4168e850d32) (w 0xbdc1188c2107f2 0x39407781d51482 0x342c18288bf0e8a 0x2aa410e89fd06aa))) (q (q (w 0x270c03c893d0132 0x260c0d285b50bca 0x1de203cc96712c2 0x23c204cce851b2e) (w 0x12447841a580d2 0xc240fe84d31482 0xcac14082c9058e 0x11fc23a8d9d064a)) (q (w 0xa0414183e68093 0x290403488f1043b 0x138c02480e501de 0x247c04c847508fe) (w 0xd9c470893903aa 0x2b1c03c814105e6 0x2d3c56182ad0bba 0x259c2f28519007a))))) (q (q (q (q (w 0xf6000802113be 0x2bf4742812f0515 0x1f4c6728d9b162a 0x12601e8021157e) (w 0x7041b480e71891 0x70c17b809a80f3 0x2efc09b891500b2 0x20dc52d87e9091a)) (q (w 0x26e23f8107042a 0xc140b887bb0325 0x64e0da83551966 0x83c2f6857d0285) (w 0x1fa43f888371152 0x138c25f898d026e 0x50e08384d509be 0x1b4c2178e2b106d))) (q (q (w 0x2efc3bb8ad10fd2 0x182448a876100ca 0x1acc0a1842705ee 0x27f4083809b1552) (w 0x1e449e81b10326 0x6d404c85b31386 0x12456182ad158e 0x277c4b38961007a)) (q (w 0x31f2000c0010042 0x1a642c78acf0bb6 0x8639a8b1d162a 0x146401086271b9d) (w 0x8600087350bca 0x267201ec82f1721 0x243f040498616 0x1e618f830f0a2e)))) (q (q (q (w 0xf64641887311a5 0x2c00788d7075e 0x36146bf85db0022 0x1de434c85a30b1e) (w 0x1d742f28519163a 0x2662a687d30e6a 0x20ec5aa8b9114a1 0x26e17d89b11a7e)) (q (w 0x26ec54a80910079 0xbec04d8a1112fa 0x27ac33486530cd6 0xf9415e86dd0cd2) (w 0xfb4503403d875e 0x263441f8813049a 0x26e4d882151a7e 0x50e4f2839f1295))) (q (q (w 0x26c508839f12b5 0x8c1c5803d0286 0x142c32086d30e22 0x21646e287510bf6) (w 0x373c1d787d306f2 0x1f2c26084cf0e6a 0x1a6462180990d6e 0x1de42d181d7163a)) (q (w 0x1794000854d0eba 0x1cd46e783d90042 0x458e86990132 0x32b41c586fc8047) (w 0x142c16f825507ca 0x19ac42f8db30dba 0x13043bc8c430046 0x1adc6e787cb098e)))))))) (q (q (q (q (q (q (q (w 0x439a875d0132 0x43a58b050042 0x251c62889208043 0x42c083891c8047) (w 0x2665be8000807b 0x1bbc5fb40218042 0x224a049c0930266 0x44005800f0a92)) (q (w 0x2c542c787d31876 0x50e35b85b08137 0x26c1ed83e1061d 0x104c39a84110e22) (w 0x443ae800b001e 0x1f4c58a858f0286 0x8604c80210002 0x256c55180dd1375))) (q (q (w 0x26e38f880712fa 0x32fa0ebc87b0eed 0xefc43942378d3a 0x1f1c0b98d10848f) (w 0x2f2c6b388b3102e 0xbec38e864503d6 0x26c45288173842a 0x168c344809b0a92)) (q (w 0x1cdc37f87790eee 0x338204dc73b0806 0x1a244a58d671162 0x7ac3bc87770b46) (w 0x27d44d581010e3a 0x26c4b6892513e6 0x26e37f873b0e6e 0x9364ac8a9701b9)))) (q (q (q (w 0x25a44a382471241 0x8dc48d427f938e 0x8de10a8941123a 0x250c0fac1ab03e9) (w 0x14642dc8a1312ca 0xa8619684030e66 0x8de15082371265 0x250448e80dd1235)) (q (w 0xcb42018733126e 0x33844188d1081bb 0xbec4a882a181b2 0x25ea15ac973020e) (w 0x37415a8aa1049a 0x1ccc13f82370a92 0x38ea06ec32d0806 0x223470d89b10cd2))) (q (q (w 0x25ec0fa8932846f 0x14642dc81731542 0x7d619684030e66 0x47c06980db086d) (w 0x12b466e87e90266 0x35540ca83bf0356 0x2ab44be89350f2a 0x1d7c304823703ea)) (q (w 0x1df43bc86890ec2 0x3742d1855b0b4a 0x37628c85b9065a 0x26ac1b08dc51361) (w 0xd846e2892a823f 0x21fc5764195924a 0x4043f482a103eb 0x7d43f442379ae6))))) (q (q (q (q (w 0x8dc2a4895083eb 0xd846e28972846f 0x14642dc823712da 0xd846e28a50846f) (w 0x47c0ca823713e6 0x375208fc09b01ba 0x15244f58361105a 0x1df43bc86990e16)) (q (w 0x37408f85a30ab6 0x1c1c621409b8136 0x1a4432f85110c26 0x153404d80dd967a) (w 0xac400184048137 0x2b6c41b8cdd09f6 0x4cc3f587e916aa 0xe941cc810701f6))) (q (q (w 0x248401180d90362 0x2fec4de89471372 0xbec3998519138e 0x1eda011c32d0806) (w 0xee440e8cc900c2 0x28140868ad5052a 0x1a740b98b8d0496 0x854155897f0c8a)) (q (w 0xcb420182fb0e66 0x1d2c588406183d6 0x6c44f48d1081f7 0x15244a8811f81b2) (w 0x21fc5708cdc832b 0x1fac3f48b5515b6 0x16cc06c81b10266 0x6545508a9712b2)))) (q (q (q (w 0xbec01180fb020e 0x15244f540238292 0x375211bc73b032b 0xf343a881d70e16) (w 0x152430e89eb06c2 0x294a0ebc023046e 0x15244f5836110b2 0x153404d802303ae)) (q (w 0x840008e8b01ba 0x297c3d18a068047 0x8c01080010a92 0x26e70681388047) (w 0x254206ece830eed 0x41c41b87e913ee 0x297c2d980fb13d6 0x1bfc747854910be))) (q (q (w 0x10040cf820f19e6 0xbcc06e82f306ea 0xdd467986ff0cd6 0x8de288861283af) (w 0x370a126c6911116 0x9340eb42a1906e 0xdd43358cf30e02 0x297a0ebc549139e)) (q (w 0x2d5c51b42ab8042 0xad617d839f01b2 0xaae00085490555 0xaac15cc7a31611) (w 0x8c01081d70e96 0x1d7c21240218002 0x18a2011c7fb1a8a 0x75e5ee833b0dee)))))) (q (q (q (q (q (w 0x39ca010c0210131 0x32dc1198513000e 0x15345c442ab8582 0x1cd41b5886e857b) (w 0x6340a580bc8597 0x28dc40089450346 0xe1c3f4884100ba 0x16d41da8091052e)) (q (w 0x29544a882150faa 0x259c5ec85491362 0xb2c2018107160e 0x10aa05ec32d057a) (w 0x112c70280070b1e 0x28dc2f080cf098e 0x1c3c38687e90556 0x76c63386b10122))) (q (q (w 0x294c3ea857f0ca6 0x152467287d30a32 0xcb41658107160e 0x24660182bd017a) (w 0x300c04884d713d5 0xfac15740918a92 0x2f609b83870fda 0x52e44186fb03ad)) (q (w 0x840488bad0001 0x160c14940918002 0x1f2c1d786a7066a 0x2620d1c215112a) (w 0x22440ea40918122 0x37842b186990da2 0xcac3858c850eee 0x182428983f918e2)))) (q (q (q (w 0x374c60e8c911996 0xdac2a689671912 0x2194380824c83af 0xdac0eb865f049b) (w 0x2443d18b7d160e 0x24601080010bca 0x75e6cf851318e1 0x297c14bc7a3160d)) (q (w 0x36cc679870503ae 0x841b785490cd6 0x604c80010122 0x26dc5428c65150d) (w 0x1fe2010c9d5151e 0x1a3c35b89f1051a 0x33ec28f88610926 0x2a1454389570042))) (q (q (w 0x27545158a8f136e 0x263c58a85970b1e 0x1dac3e98de316b2 0x24647e88891202) (w 0x33c06c82e112c9 0xdf44a088dd16ca 0x2d2c2cb85470e9a 0x271c5498aa11346)) (q (w 0x2445a78ac713c6 0x2a146558a868123 0x2da44ea8a8f136e 0x3645b240999bc6) (w 0x3a444a088dd12ca 0x2d2c2cb85470e9a 0x271c5498aa11346 0x2645a78ac713c6))))) (q (q (q (q (w 0x228454940918122 0x1ebc04886911806 0x2461f480010ed6 0x1a2428b8415109d) (w 0x1de43be80998e12 0x23744568b65019e 0x1c5c0ebc72b0e9a 0x27c41af89308557)) (q (w 0xc5c18a82fb01b2 0x6405c8930855f 0x5343d8835f02ca 0x33d445d89f10ad2) (w 0x33e410b80610926 0xfa454380210a3e 0x1fc446f8a891456 0x236c5b388dd115a))) (q (q (w 0x239c3e382af074a 0x7ac3958df10e9a 0x2a3c38b89b7150a 0x43406a402193aa) (w 0x1cac17d8ad51676 0x17d466686d681ab 0x157459484df0caa 0x3544f8835f0e8a)) (q (w 0x22b415780210d66 0x239c46e88430f8e 0x1cac28c876b0e9a 0x1c5c6f88a891456) (w 0x275454281eb151e 0x255c67d84ad136e 0x15f42d1858f0b3e 0x26dc5428df10556)))) (q (q (q (w 0x24400089d5151e 0x228404c87788043 0x22b42cb8b65019e 0x1d3446e8a510133) (w 0x296c2a18b4b129e 0x1cac0108e810a86 0x8601084cd0122 0xbec18b8b251441)) (q (w 0x2a140eb89b681ab 0x25e20a6c0011be2 0x2e5c61589f11442 0x34440b4816682cb) (w 0xbec06a85c116aa 0x27c44bc83af1076 0x2e5c61583fb02ca 0x3520b2c1eb0e56))) (q (q (w 0x1cac4f883bf02ce 0x2ca206ac5c103d6 0xebc23541678e8a 0x2ca43048dd50db6) (w 0x1c1c38587530ec2 0x2a1a0b4c7770dfe 0x33346b385f502ce 0x137c0b481eb0d12)) (q (w 0x236c45688f5149e 0x17046f8872b11ba 0x5940cf88c101aa 0x26dc5428a8f1696) (w 0x37c4395874d13aa 0x2ff206aca8f1696 0x239c7038bc10fe2 0x34043a68ce712f2))))))) (q (q (q (w 0x67c06a893101b2 0x167c4ab8cfb02ca 0x2d2c0a685a30b1e 0x2a3c4db8a851be2) (w 0x244395800113aa 0x20b44d540d58042 0x714304827f07f2 0x1de46e386990ec2)) (q (w 0x165c3bf8e911142 0x26446e414d8a8e 0x59632480998e9a 0x25644bd887313e5) (w 0xebc41681651266 0x1d840e2860907f2 0x22843bc8dc70d32 0x165c3958b4b1d22))) (q (q (w 0x5360a68e790a8e 0x4dc06785430945 0x25ac08081a119ce 0x1fc44a4877f0a32) (w 0x151c491874d11ce 0x71461541658e56 0x275c5a58e9102ca 0x165c0a689df1352)) (w 0x244000802101aa 0x43 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139102515896407),(1,3456759802610970293228846808983953707041439748),(2,8412530502476195242009),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(13,42041886283444080424131499067933130816),(14,419247151880939454853230208444748456411142),(15,9408668240540165546134),(16,5132063720829551472326859455529047),(17,76473450452714098546819241),(20,626473226597592421681140793504),(21,98967322140813),(22,1026937276964839565),(28,103374594950219900188172295),(29,56826890396707472139193784530286747652),(30,711652309847171095),(32,107598678058756989990314020),(36,9408979012556504391863),(47,2765620476368585733339975628168716985769853076),(48,21103644623549703239168210948208271389),(51,19948751844240868136501252),(55,3088743),(59,7379382259649973657732),(60,322625571301587072201745016780799788613811),(61,113945058951344181303648287),(63,5030552625516973389041000359534712),(65,8301958157414907936913),(67,7121258456903845126292),(68,1035950524204638342),(70,9408924951217222000800),(73,232759023736076107084845989908),(75,66498299645716785763958800),(76,42041399436257817201997702186079264809),(77,18135842811238431282331656),(80,113260906021007),(81,13208413748962578186278),(84,9408979023553701355727),(85,84628386433217748785111057),(88,9408852893623049724052),(92,84627611588889214233673734),(93,132506789404792),(94,2109531547609123647395826059362312),(100,100067639189659),(101,117661972979867),(102,7748447747163028619411),(110,5132068669869625389103507121184934),(111,13134604256868827963428),(112,869295345544593583),(116,8449599694789079015572),(121,626470506219354899280937099433),(123,77078356088867936370335912),(124,108312969494662),(125,2039832),(126,9335165015761668710568),(129,1148550411634589886),(134,93696104843578564000686087),(135,299616552193177004301131112470),(143,250093206342352544623625445398),(147,963870386419859607),(149,8892344059559182409887),(151,1148550410023690399),(152,15827450544176243048456),(157,472929669293171658688748249110),(160,8265100717857529208985),(161,9408979025202968649887),(162,9408924972659309617328),(164,9335137985918171078813),(165,2393581855892118372950694416293910),(167,8892375605650314944687),(168,77078097884006443927199901),(169,869295895434625183),(171,2821372337204673260558649942057368267209744390),(181,299617156877492785292129910806),(182,9408947493957323702462),(184,869295345544593567),(185,3984960646211910934569),(188,102816686710948),(189,11363649245956488470569),(193,299612018352387029025778114582),(194,981897982156210240),(195,299617157098853675141968347144),(197,1026940575633997924),(199,1139531664151838868),(201,9335137974922383892639),(202,136903493337142),(209,5172640921854877449831331848855574),(210,4422080338314117699586947598655623),(218,9335137974922249576607),(227,9408978994412817457305),(229,9076883578782177681577),(237,1148554810352263394),(238,8781695141208258961583),(239,76473745654667421163258040),(240,9335137996365679403184),(242,93091568025196665124528169),(244,93091567993669817861308421),(246,869294245831614633),(249,59156568563266547544185103954687098884),(250,1265563178176503830),(267,108203325431501441642864647),(270,1144019320927789214),(271,139104060448925),(278,138554573168781),(283,8707908163813708112085),(286,4575283464424686755886),(288,36574359938844929735073814),(290,981902380337037398),(291,38386604753960420403027993),(292,1148555359906750654),(294,76473745654669071571656888),(301,1400686012485501032),(312,9408965510005369061566),(313,9076653871010986516646),(314,9076798001594171441302),(315,7261835529744121302002566739337220),(316,344406966381903816223429405373518174126108),(317,89464348029139843910148101),(318,13208413752811003355174),(322,72846562326915467196104877),(324,15237433991081509568537),(325,12483674284),(328,4828598669015099560052797649971023293461110822),(329,13208364209366676987945),(331,136902083600481),(332,8458666062551884109352313714712596),(336,232759023551541112353339916308),(340,76170185763930494244798588),(342,139654621298785),(346,287231407963658335234835030038),(348,105561640075361),(349,72846303959899097588367494),(351,9408965512751396298927),(353,22016455613198549334353988434453447192413432250520),(360,9408947495606255362220),(362,9408947495607329104049),(363,1148548761762930847),(365,596756922297743321976731410582),(370,8892402627796626956433),(371,106114214781081),(373,106115355779217),(390,9224480046622218576019),(394,1387141674136010772),(398,1116976830227611700),(409,959372835784401053),(410,1396149973036613654),(411,103367843486942513972305945),(414,819741999438700567),(419,9335065917328211648672),(420,855785096552431766),(424,1148524020133961878),(428,1148554809747972277),(434,136904768413865),(440,1121495824964198548),(451,18740379517029239962648584),(452,139651399491681),(456,136904768413877),(457,1108009767241474203),(459,14905446628856040898589),(462,11363649248705133297709),(470,139652204798049),(478,299617156619161780678117629977),(480,1085473625820356753),(492,140200551833772),(494,105015642783903),(495,10330361346455935025169),(497,1148557009375518879),(513,1491011),(515,262474421489161483201370275844),(516,8892393620597305114799),(517,70126147096801536703266948),(518,108311694327940),(519,109411205955716),(520,116008275722372),(521,124804368744580),(523,178128199131145),(524,178125984538628),(529,8560320698774204096645),(530,1031444175731146949),(532,1148554810352263352),(534,1026937276964839556),(538,11363757363134139375652),(540,631425591254555267487008948396),(544,968384434159108228),(547,138554572218465),(549,963883583378350214),(550,1035941177416278150),(551,1035945575865442438),(561,9408924972109419585729),(562,12987503176741796053024),(566,224305472905220),(567,7221164283057471540100131386597444),(568,138551350992993),(569,15053020595190753755202),(571,112709740839044),(573,17613609726801645310645872814238875652),(574,113809252466820),(576,71335183677961894102401192),(577,120406322233476),(578,12618104422856248451091),(579,8523251547150365327510),(582,9150670547930928717944),(583,1135043454063018081),(584,623997346740324037168890609694),(586,93696104699460626340372505),(588,130567973429475023482552332),(591,76471642451064060195110953),(595,7121262956101197283358),(601,184724061036560),(602,3763563672035219521540),(605,1148557009375387807),(606,7895918079571503816727),(609,140201759989950),(614,123709353787444),(616,1468229559052197894),(622,10330568516987066195975),(637,11363649242107861958661),(638,11437373174605322534943),(644,619039843447665090482360770743),(650,1148550409083936913),(655,4464575992129231691817),(656,1540282755446259734),(659,28412966809682178847457300),(660,9187550532977523703905),(668,616568497283720817802066059390),(681,819750800968704151),(688,139105000104109),(689,1139548160852967598),(690,9298163434072474353694),(691,981897982156251301),(697,28412966863738020437475350),(700,1148538315932745878),(703,9408961006405741690977),(705,2941239),(707,13245293703768039637030),(709,1139534415615656142),(716,1040457422299799716),(718,139103322218524),(722,139104395829405),(723,1112516666678870180),(727,178126320082948),(731,886396201694690895436865437737),(732,1144031963700273247),(734,12618104421206980812825),(735,122407650373614628820762655),(737,1144034165945630846),(739,337600155543030895470603947192690024898712),(750,1144037465621446814),(751,1004420927826411550),(752,1071984270166769830),(755,138551887667265),(756,1337586683192983560),(765,15436906723),(767,77077544414117043620905126),(772,132504104681649),(775,1049447026616762533),(785,84931392507254564823752729),(786,108203214755541699262930991),(787,1148557009375207615),(789,1693419987123232809),(790,869299193499607193),(791,8560320698774472663204),(796,1148554810352246968),(798,1035953266741813289),(813,136904701386921),(818,1121531562514907305),(827,15089828501747556081668),(828,1031430430090764457),(829,9335137996364538290321),(830,15348127970173423058976),(831,14499708363666732302394),(833,140203705229375),(834,6937351642939749948146845980237846),(835,119989097627488584571437060),(846,93997782959210404992327709),(848,1080994217999302828),(849,1135039063399170220),(850,1135037413527748780),(854,124825391327875843876003871),(855,1648386740299874350),(866,1144046262788145326),(867,1144045712428351662),(871,9408947495606993559729),(880,1396180210076278806),(881,1013416031312748703),(884,9224493560170953719986),(886,1085473625417711761),(890,16913195132),(916,13909236883231651323929),(929,959376134184804486),(931,8892371076208741654664),(938,1008928926440464542),(940,9335115473968623616156),(948,1144052860663316666),(957,139104060399773),(961,93696436993080272397582358),(969,140203706269886),(984,1751936540138848260),(985,102816485245076),(986,1769950938648330244),(987,1787965337157812228),(988,609136625549358428175966994566),(989,101167217918085),(990,17114833101),(991,1823994134176776196),(992,1842008532686258180),(993,9224412492627606724791),(994,3514653),(995,3547445),(996,10367601624420723245078),(997,1148557009912447198),(998,1144052860663341242),(1000,9408965512754818957487),(1001,1148557009375371469),(1003,8486529217774857560160),(1005,881451091183166767883663024196),(1007,93696104744499372198453273),(1008,1067478469435760772),(1009,9408924972660920287408),(1011,107598678076773038438522948),(1015,3514649),(1016,3547417),(1017,8265145769249180598430),(1018,1148554809681158351),(1019,262470492037476332793191841836),(1020,1148557009173799084),(1021,1139548160853319900),(1024,3514655),(1025,1148524020201087136),(1027,136905774579814),(1028,1148550411634352305),(1029,108211478896886720403791879),(1030,252559716987521837668862312452),(1032,609136019573626447386241253544),(1033,3481897),(1034,9335097462319832539309),(1035,3547433),(1036,1769972931565568044),(1037,32039854998555396720312336),(1038,1783483730447679532),(1039,940872213290279993158461399100),(1040,1819512527466643500),(1042,8892375604549595537584),(1044,131404995559591),(1045,1148550409084141728),(1046,106115691372716),(1048,2531609),(1051,15237433991081509568534),(1052,567037293304356864596162691204),(1054,3449143),(1057,3547447),(1058,7859141737249454235781),(1059,990912328840544404),(1060,8892375604550803300525),(1062,4706088545150464936051577227116678),(1065,26296534901074886576562205),(1067,3547457),(1068,136905372786872),(1070,15237542081323005001750),(1071,136905372393641),(1074,1121531563320582328),(1075,1121526065091354820),(1076,9076874545743393079471),(1078,544994935452770340),(1079,9408979023553701093560),(1081,26296424220610443178385433),(1082,126035018231867610875183154),(1083,3187055),(1084,1121527164602982497),(1087,3383639),(1088,9408708772936409096342),(1090,3514711),(1094,981897982156013608),(1095,1026900988382969956),(1097,109960961769604),(1098,1148557009912316094),(1099,124825649627337670324174870),(1100,10330568524683647590420),(1101,116558031536260),(1102,1035925232349929606),(1104,139104060448981),(1105,8892393620598513279152),(1106,3514721),(1107,864771401797632064),(1110,3416421),(1111,3481957),(1114,292187098531873319065309487142),(1115,3481959),(1116,1013416031379972241),(1118,1134987379439861884),(1119,1085473625350774944),(1121,1135026966690889852),(1123,1143994578694602878),(1126,131951194325124),(1127,963850593599782998),(1129,819735405523927094),(1130,1035908187637710950),(1131,981897982155882520),(1132,1008886589873487968),(1136,1085473625216458912),(1141,8892344075503711551645),(1143,3416445),(1144,4422080338314117699579800034803847),(1153,3088695),(1154,9408979000460064317536),(1155,9224480049372071608498),(1156,74960817064825511073480744),(1161,4706083583113257583045430704406660),(1167,869299743725363369),(1172,13134545706772720951337),(1180,1085473625820537001),(1186,14942159953224739758086),(1191,1026930674324283433),(1203,139102516584605),(1208,711649014467035166),(1215,38387195256937462955900969),(1220,1148524020133789849),(1221,1035937876733272169),(1222,900803498021822473),(1223,136354877857879),(1224,1117012568181407864),(1225,886434589627921210525738639456),(1226,10330568524683177787400),(1227,139654890127481),(1228,8412426936178380103767),(1229,9408965501757622247602),(1231,139104395952301),(1232,103367511432038389123325971),(1233,9371972902526926135401),(1234,2454463750953809441887488074571801),(1235,66498779337646440900370566),(1239,959367338091946117),(1247,299616552193145467007030992916),(1254,8560329705973257527462),(1261,8296352310013454361379438493581316),(1267,315820256148460409418912161102249963167880),(1268,1391629878721429524),(1275,10330415389651731947542),(1276,41210956504515735694680840013048119432),(1281,1035927981732978822),(1282,1396163716931960851),(1290,89464347790445215033270289),(1298,8449437547607555735699),(1300,869296445055221784),(1302,125358553636981),(1303,1148557008100139191),(1304,3969690553638714945877731433676775144420655140),(1305,9408965508355497320607),(1306,9408924974860010840240),(1307,10330613566177009647636),(1308,299612623073582792313586130969),(1309,119860996194508),(1310,9408924974859943280809),(1312,1116972980930379896),(1314,77078356052838589461323934),(1315,9408654724793481027741),(1316,139654889152577),(1323,118479379190005248588890142),(1333,1085473625820577952),(1341,373894466224182261681051869204),(1349,869283249305419806),(1356,990891982036369462),(1362,57430876234641815261855886),(1368,7121127828872801714200),(1370,9408708772937214402710),(1372,74357498236005667501957255),(1374,74356059178275094828253334),(1382,74357830281905344559308966),(1383,140200686117036),(1384,28412966809682178847457288),(1385,3579060201952221798408),(1386,93696437024583479422476329),(1387,12618009843414641926169),(1388,7261870196598804012851693875413014),(1389,3383607),(1390,2547993),(1391,292172589650934328110566522900),(1393,131401304367238),(1394,9297983259302731743356),(1396,140203706269907),(1397,292182262238213470250569220116),(1398,1540282755446104086),(1399,11437512784544503603222),(1400,11437373172956055117855),(1402,93091568025196665124397081),(1403,299599625423736802445373915156),(1405,130306355986532),(1406,1148550411030225055),(1407,833265441161150488),(1408,106115691282591),(1409,108203214782563847118823494),(1410,12080578612),(1411,16711680064),(1412,12885884992),(1413,2039961),(1414,1253496),(1415,16711352344),(1416,983064),(1418,17114833116),(1419,1148557009375502556),(1420,631425893670441573737523822750),(1421,8892235968219517862033),(1422,17114833132),(1423,1253472),(1424,1843353),(1425,1855549574849921128),(1426,2548021),(1427,72846082666534654052663312),(1428,9076883578784056991945),(1429,631405037375556232685008658455),(1432,138553766912117),(1433,135802035544212),(1434,106115355779241),(1435,1085473625417785504),(1436,106115221545127),(1437,11363739315200122454036),(1438,139104396026076),(1439,16980476083),(1440,1148550412171165868),(1441,117110337872019),(1442,1085473625820561577),(1443,8892344074404334141599),(1444,9408695262688423854230),(1445,125356406153333),(1446,9408884439714182586569),(1447,139654620700759),(1449,105015844151461),(1450,3416373),(1452,140204712829085),(1453,69822882502625414171771012),(1454,7010591510958125162646),(1455,140204444549304),(1456,1148554809747873961),(1457,72846340790327503502999688),(1459,3383655),(1460,140204712927445),(1461,8523301086745796616327),(1462,139104999973021),(1463,8560158544446727987336),(1464,123159597752416),(1465,9335137996364538290345),(1466,703187724824897537175839735820),(1467,7932928714643804045462),(1468,72845197092194933510815880),(1469,869295894964707481),(1470,16712073429),(1471,116561118470241),(1472,8560320698775009566884),(1473,1148557009711120606),(1474,9408965512754617892927),(1475,11363716799950899028004),(1477,9335097462319832735945),(1478,11437512784544503603238),(1481,9408965508355497320620),(1482,9335160511064878760114),(1483,1085473625417900192),(1484,77077913371533558647488681),(1485,42374031015688258422060771272803410093),(1486,107598678076773038303895588),(1487,93393799696301145501483044),(1489,11437512780696078565398),(1490,76171219038349435975893196),(1491,140204578291884),(1492,28412966809694825110355993),(1493,8560320698775009263749),(1495,17047691390),(1496,9408924972109151125670),(1497,990878240020201493),(1498,16711868616),(1499,136903560601686),(1500,10330307299411780313096),(1502,631416521838774196876183052438),(1503,10330613552982870114321),(1505,100617462030500),(1506,1040433780048076967),(1507,139652204601409),(1508,9408830389920510238877),(1510,1144046262788087982),(1511,1148555360108077278),(1512,136901480063140),(1513,1148548761964372158),(1514,9335097462319832473769),(1515,1148550411231813822),(1517,139651399524449),(1519,1013416031178588313),(1521,7121298997547969536145),(1522,1126004372998119578),(1523,11437373174605322436639),(1524,1148557009711120574),(1525,16712016084),(1526,9408947493956987871391),(1527,136903493484630),(1528,16711745622),(1530,10330415389651463372805),(1532,990909030104334357),(1535,136903426383968),(1536,1085498367650930864),(1537,140204713058533),(1538,11474397264393022095380),(1540,1148524020200898705),(1542,1121523316177813670),(1543,963857191877664901),(1544,9408852908468201922720),(1545,7121271974300736553108),(1546,136354543083640),(1548,16711950536),(1549,954849988259815447),(1550,1026923531727184040),(1551,1013416031379914909),(1553,990909030103941189),(1555,139651399524473),(1556,138551351042169),(1557,1085473625417711775),(1558,9372081014208897974367),(1559,1139531664353304724),(1560,9076843046387409543207),(1561,126034501659974902867107860),(1562,9224227823600260079773),(1563,9408708773487305965734),(1564,68009752068147399820951688),(1565,1148550410023714975),(1566,8117409653534122811540),(1567,1035937873579024425),(1568,138552693170293),(1569,139105000104165),(1570,138552693219449),(1571,101167217803285),(1572,9334921797192333394068),(1573,1148553160883462334),(1574,124806919266468),(1575,1022418282630906004),(1577,1067447680156934276),(1578,9150620954448621805607),(1579,2353026940507877404979661744947236),(1580,1148555358832615596),(1581,2804215876716876439558),(1583,1148524019664027807),(1584,1148555360443285615),(1585,1144052852139696225),(1587,1148557009375518910),(1588,1148550411634647238),(1589,8523251547150365401238),(1590,7121271975400382390425),(1591,9408695262138332397718),(1593,93696104730988573517668377),(1594,954848893111279751),(1596,8892375604550803497161),(1597,138551887863873),(1598,9408947495606255337644),(1599,9297978755151536250903),(1600,1085473625417818272),(1603,93696437024583479422345241),(1605,1080994217999442085),(1607,1148557009710989502),(1608,9335079442970702160040),(1609,8302034753246813757597),(1610,2393557084698662332589892580884502),(1611,10330320812410021150725),(1612,8523251548799699968166),(1613,9408911461862038323398),(1614,9408663734191759081622),(1615,136353804632183),(1616,11363757332347545362452),(1617,8412584592957100097704),(1618,11363739317949035880468),(1619,1148557007630352543),(1620,1148557008100319422),(1621,77078355597926093459726377),(1623,869299739899117598),(1624,9408852908468268695711),(1625,106115154485412),(1626,9335137994714801275044),(1627,139102986289324),(1628,1148557007630377119),(1629,8892393620597372362921),(1630,10330424396851120906248),(1632,1693419987324559413),(1633,1022438075987951764),(1634,9408852908469007302810),(1635,9408979024651333779576),(1637,1121531562716307637),(1640,959366236768223379),(1641,1693419988264484917),(1643,17047412862),(1644,93696104730988573316341785),(1646,15237433991081979469849),(1647,106114683756577),(1649,342311506240749574),(1650,140204713058477),(1651,299617157098853675141968347156),(1652,869294244891926676),(1653,136900472651816),(1655,1148524019664019613),(1656,140200484135007),(1657,1121531563320213673),(1659,8412679160296561352741),(1661,1008926177124515936),(1662,70126147164364328548991125),(1663,9335137999664684048585),(1664,299616552193145460409961259033),(1666,1639378441399271473),(1667,869299193499590801),(1669,106115154485396),(1670,767599900499239686596781842456),(1671,77077913330979720920457388),(1672,11363649242107862130708),(1673,1697874653382606856),(1675,954848886466486293),(1676,8744747577974843482260),(1677,1085493418036633764),(1678,11437373172956055117849),(1680,9297870650066969813079),(1683,138552895250556),(1684,1148524020201087152),(1685,1148555360108077246),(1686,11437260579115939127321),(1687,10330316306611169271816),(1688,8892393620597171101872),(1689,1148550411634647206),(1690,1148555358832697527),(1691,9076870068535266394247),(1692,108203214755541699464142895),(1693,76167972019532010070442038),(1694,11474397260544529956884),(1695,11437445230550093045801),(1696,8892393620597372477639),(1699,1148555360645005502),(1700,1112518865903722692),(1701,1085497268072390852),(1702,869283245211238424),(1703,14905446628856175190060),(1704,981897982156128310),(1707,1148524019999645856),(1708,869283245211238428),(1709,1085493419445690537),(1710,1085493417432424617),(1711,1148550411030290604),(1712,1139533863979876448),(1715,107598678076772488547999780),(1716,140200551743647),(1717,107598678058758090038738980),(1718,140202632265839),(1719,132503634845865),(1720,72845197060661489580671112),(1721,10330568523584068886553),(1722,8449514115399096279176),(1723,2454463750953809554464283209965588),(1724,299616552193145448315199102996),(1726,77078245480481431196590214),(1728,139105000104141),(1731,9408848406517640323168),(1732,8892402623947866505385),(1733,4888516330822665503396764843049092),(1734,76775681952659249403863214),(1735,8523251547150365376681),(1736,8892344075504718569632),(1737,4706083587042524787242653369860265),(1738,16644841592),(1741,9408956492908697215096),(1742,828761848916811924),(1744,1013416031379914911),(1745,77078171670992086292332664),(1746,1860050971695439894),(1747,74960153085638142573183096),(1748,1148557008704356559),(1749,1085494517682479270),(1750,631422266376464884737781342367),(1751,8265145769249046364316),(1752,75263897376242568776720536),(1753,1148554810351878313),(1754,10330568530181138620436),(1755,8560226109437797523465),(1756,136904567087273),(1757,596757225156310956348273844374),(1758,9335137999112310808745),(1759,1697890048424574996),(1760,315820256148460409418912161107197832716433),(1762,1121531563320352952),(1763,1139531664957309088),(1764,963883583378350223),(1766,77078356178969069063225537),(1767,1148557009710866622),(1768,10330613552982870097937),(1769,76473745681688467896443048),(1770,609136019684333933976354177192),(1771,1950091627557322772),(1772,9408979020801700700329),(1773,4706083592785844875715963922743428),(1774,9408979020801700724912),(1775,1391626030229389320),(1777,1148557009375518913),(1778,8892375605649040023728),(1780,9408979024653212639352),(1781,9408979020804251001025),(1782,74357498236005667501695111),(1783,1139543212245459137),(1784,8412724196295184293984),(1785,70124818818631641123307656),(1786,77077581330138582339649705),(1787,8744301683124866555945),(1789,631425893485992135852119466152),(1791,7647065166012521788121962055639071),(1792,9335137989766461784223),(1793,38551668815298424077125357069942259849),(1794,119860593524936),(1797,869299193969508521),(1799,1139543212245393585),(1800,139104999923869),(1802,626470506219260305545679528112),(1805,139104395952302),(1807,1085497268139057319),(1808,76776124683528066582560894),(1810,9408979020804653916343),(1811,8892393620597372199077),(1812,71335183677961894102442152),(1815,76472970819338938034225305),(1816,1148557007093506231),(1817,10367493555622657843225),(1818,9408884439714383716527),(1819,8892344059559383851165),(1821,8892375592454497632431),(1822,1130507972356915350),(1823,1085473625350602905),(1825,70125372288515545213755527),(1826,42374274431840902709876512034409668695),(1827,1035953269896061033),(1828,8486511172590022500448),(1831,1148557009375518903),(1832,5152358512856390242018981928575102),(1834,1022421581367271574),(1835,8486529178192438960152),(1836,1035937873579024485),(1837,1035953272043544681),(1838,124809201172684),(1839,16980402396),(1841,9150233644879728287753),(1842,136903493484640),(1843,16711745632),(1844,287228385206301860954808418323),(1845,116561722409056),(1847,1085473625820438681),(1848,554655475059872799648183984153),(1850,1085473625820364945),(1851,136353737015392),(1852,16643981408),(1853,954869236626620432),(1854,139653077966974),(1855,126034981293335217824931860),(1857,586853704731351957705168593062),(1860,1004424227167256780),(1863,139104999874717),(1865,11363649242107862032389)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728368 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2284048c5fd1ac1 0x8600080210d22 0x1d0448283d91631 0x13f44bc40d58fa6) (w 0x20bc5e78adb0bb2 0xbec0b98317150e 0x255c67d89f1073e 0x1a642d1858f01aa)) (q (w 0x7ac58e87790d12 0x1c5c4db8519150a 0x2a4c3e9875d13aa 0x310c0008a0d0f42) (w 0x28343d08a930eba 0x5360108001151e 0x2620b2c5c5179d 0x59e4e38aa11346))) (q (q (w 0x26b4507849f0131 0x2d2c0b389e28133 0x1e8404c89ca82cf 0x2d3c60a8b4b02ce) (w 0x5342cb8021162a 0x150c58b8a5e8133 0x1e8450341678b2e 0x150c52d854302ce)) (q (w 0x86010814d0132 0x16ac1b48a391261 0x1adc6e7879301fa 0x3dc5438cfb13e2) (w 0x2c543138de30b1e 0x2663e98a85136e 0x33720a6c10b0305 0x2e0c46d83af0b56)))) (q (q (q (w 0xdfc07e874d17d2 0x1fe44f88b1f1262 0x2c542c78cfb0d6e 0x1c943e98ce50132) (w 0x2a3c54287151be2 0x264c3c08a388133 0x3f64f889b7150e 0x59e07e8b29149d)) (q (w 0x24c43a688db16ce 0xd541b4869719f6 0x397c3be86ff0ebe 0x37c439287791922) (w 0x1e845068a850e2a 0x454780991526 0x2c041e041698042 0x6840d689791222))) (q (q (w 0xaec17b88f083af 0x194527891109be 0x41c0eb813700b2 0x26dc65189f101fa) (w 0x1fc467d896712ae 0x1d3446d8b6711ce 0x1e845068b711262 0x46f88a850e2a)) (q (w 0x40409940fd8e4a 0xd547388979019e 0x4da13fc1931a16 0x9fc0b342ab835a) (w 0xa0c2b186ff0e0e 0x1fc45b380fd0502 0x24c43a688e711b6 0x163c2cf8cfb16e2))))) (q (q (q (q (w 0x1c944b3895702d2 0x283454287151be2 0x8404c8a930f42 0x2bf204cc001151e) (w 0x2c7454940fd8bb2 0x1a440488a0d0f42 0x2460008a8f0132 0xa4c5568e5114bd)) (q (w 0x1d3435788db16ce 0x23ec25682a710ee 0x2a642e18cb70e2a 0x271c55089a30f5e) (w 0x2c541f480010ed6 0x1d7c72f899f1946 0xefc08740998ef2 0x7145a341678b82))) (q (q (w 0x19040b3896902d3 0x1c5427086bb0dba 0x26ac65b8609020e 0x267c57f89b9111a) (w 0x1d7c3b08c9107d2 0x42c0b3427f8ef2 0x24746a68b4682cf 0x28a446b8167055f)) (q (w 0x1de43af8e2f1922 0x1a5c13f86490e2a 0x165c4cf8ca31142 0x25c40e28e00857b) (w 0xb2e007800b0022 0x1c240c7860f0a2d 0x19404b418f8ef2 0x41c0998135033e)))) (q (q (q (w 0x1c24611846e812f 0x150c04b42d98ef2 0x1fc42cb876b02ce 0x25b204bc74d11ce) (w 0x252c6bb84a71c02 0x22b416c80cf012e 0x192415e874d11ba 0x2c545a789670e2a)) (q (w 0x328c450869704fe 0x2baa15ec597133e 0x25ea16cc5c10342 0x25c37282d902d2) (w 0x1b74320818f019e 0x182408384e10d76 0x24cc4f9818b196e 0x26413f82bd12b2))) (q (q (w 0x328c71789670002 0x1d8458a8b4f133e 0x1a5c2cb87790ebe 0x39dc04880211142) (w 0x2da473e40218002 0x1e842a18a06812f 0x24404b80910133 0x2cf40488c150042)) (q (w 0x244a010c0910b2e 0x116c22c82c50842 0xa0428b805f0aba 0x17c384877880bf) (w 0x2c7c70d82f30a32 0x190471d8a4e80bf 0x1a5c3af8ce719f6 0x41c3be877903ae)))))) (q (q (q (q (q (w 0xa0417987150e4a 0x190453d40919c36 0x364c4168e7116ba 0x1c5404889f106ba) (w 0x386c14082f3150a 0x2b343eb40918e4a 0x27c40b382230c82 0x36f44bc86ff11b2)) (q (w 0x3a3c07580e31cbe 0x2444ab877d0292 0x17c0678b151526 0x2a1438a8b1f1262) (w 0x236202fce1b151e 0x3bc67d84e3034a 0x1d7c0ea869701ca 0x1de4470877d185e))) (q (q (w 0x259c1b38141036a 0xbcc70d828100be 0x1f5c6f28a4e80bf 0x137c70a40918c82) (w 0x27c452782f30cda 0xb9c4bc871502ce 0xdcc1798ddd1526 0x163c67d8091150a)) (q (w 0x30ea0a0c2f30b3e 0x337c673414987aa 0x239c42181071a3a 0x54a0b4c72519a6) (w 0x25e40b489f106ba 0x50449880d91a02 0x255c542871513aa 0x163c67d80910b46)))) (q (q (q (w 0x50600082f30b3e 0x25e448f816713e1 0x37640da8a931272 0x167c67d80910282) (w 0x84179805f0b1e 0x45478a850e2a 0x35667280d480bf 0x3644f8810715ed)) (q (w 0x14644ea80d5073e 0x208206aca0d035e 0x1be41808a31051e 0xed43ef85bd07de) (w 0xa9c07e839712f2 0x12b40d78a891456 0x2a1c2608bce81fb 0x97c12c886d0dba))) (q (q (w 0xc1c344832903c6 0x3f46ce8563163a 0x21fc09b8039128a 0x215c42187f1115a) (w 0x239c46e88db019e 0x1c94515874d19ce 0x41c0d7875d0e2a 0x1adc67287f913e2)) (q (w 0x33443dd88d881fb 0xe34387822b04aa 0x2d346b78dab024e 0x24452783e318ce) (w 0x1fe407e86410fae 0x33ec35b80d519ca 0x2c542d1858f12ae 0x2a4c3e98b711262))))) (q (q (q (q (w 0x2a1402f8a0d0f42 0x454780210a32 0x163c2cf8cfa80bf 0xa2a06ac0230123) (w 0x1d845ea8d6f0812 0x3f633186910e0e 0x402f80d51886 0x1d7c710405f8042)) (q (w 0x165c5b487791142 0x297c1e98bd281ab 0xbcc06a86bb1b12 0x1de206ac5971c36) (w 0x5a62cb81418ebe 0x1b6a0c7c5970595 0x5a40c7869709ce 0x150c03c416985e6))) (q (q (w 0x1dd438886c91d06 0x1e62cb875f09fe 0x1e40c786971141 0x1ad416285fb0e92) (w 0xbcc28c816702d2 0x1dfc2cb8e1b050e 0x329203cc32d1696 0x150c4f5416981b2)) (q (w 0x303c03b8d8a831f 0x364c1108b5d0cda 0xd7437188b9105a 0x63a03bc28105e6) (w 0x165c70d807700f2 0x381203cc5190a8e 0x7842cb85430282 0x35403c82f30c82)))) (q (q (q (w 0x396a03cc02100be 0x103c38a81670396 0x354400782cb1b12 0xb2407280ef0316) (w 0x30bc37f875f0d2e 0x1de4450893901c2 0x386c179807906ce 0x8402f80d50b2e)) (q (w 0xb3404f897280f3 0x347419d83af041e 0xabc47381071086 0x13340b38cc105f6) (w 0x362439285470002 0xbcc27086dd0c82 0x27ac2cb8e1b0d76 0x35428c8b4b00ee))) (q (q (w 0x165c70d86bb1b12 0x59a03bc54705e6 0x27e49982af0e2a 0x339c29387151331) (w 0x27ac392809f020e 0x11f41308057085e 0x33c07280ef0646 0x49c385819f058e)) (q (w 0x24e40708c2f1672 0xd9c0da8779068e 0x1b746c4864100ee 0x35403c84e10d76) (w 0x165c00085191c36 0x17c2a3802105e6 0x1de2e2879280af 0x15e02f80571829))))))) (q (q (q (q (q (q (w 0x1e62a185471255 0x34c06d80390f7d 0x25e04c80968073 0xecc1d880391041) (w 0x34741ce8ce7026e 0x1fc442182fb020e 0x236c43f88e70f8e 0x296a01cc7250e9a)) (q (w 0x150c02b805f012e 0x3f4011405780be 0x17c2cb80570ff6 0x41c0a540218042) (w 0x840008a8c8047 0x17e10a802280af 0x15c010854314b1 0x225c1d78d6c8043))) (q (q (w 0x15e08388db0e52 0x347204bc0bf01e1 0x1cbc02f4099980a 0x15240008a4e80bf) (w 0x1b1c36d40018042 0x842a28000813f 0xed47198db48003 0x3561ae8d288043)) (q (w 0x373c58a87bd1d11 0x29bc39a8627112a 0xc5c086815681c3 0x7ac56a82fb1676) (w 0x3f60e287251446 0x4d2093c1d11c7d 0x34040808279019e 0x1d3447387f10a32)))) (q (q (q (w 0x44968a6f0e4a 0x7141e683fc8283 0x93c167814112ea 0x239c40b89b303d6) (w 0x1d1453787250e9a 0x35dc2ce41418002 0x64c64880cf12ea 0x25d20a5c3551a16)) (q (w 0x210c4d9816701fa 0x1c943a688e70f8e 0x2a42c58b1481fb 0x172c6d441578e82) (w 0x35617980d48317 0x2b6c43f842f0d09 0x4dc10787e90bc2 0x63e0838733070e))) (q (q (w 0x1ad40c9c58b1c35 0x3720dac6b3034b 0xdd41798cf30dfe 0x2bec58e40dd8cd6) (w 0x17f43b5879f14e6 0x75e2e28a3a8397 0x162c51d875f0ee9 0xbcc0f086df09c2)) (q (w 0x14820f0c6910cc6 0x236c02b887f0b56 0x45254057820e 0x205c10a829084ab) (w 0x16ac51c892c84b3 0x189c6fd879306d2 0xa4c353825913a2 0x18ac47388db16ce))))) (q (q (q (q (w 0x29943248a2d14d2 0x9546f58a671366 0x32ac4e8425f8002 0x299c12f89ed01ee) (w 0x1e7c5398a6d1bd6 0x29944d98a6304aa 0x38453640f78002 0x28ea130c00101ee)) (q (w 0x1b7c2d2877b09be 0x184167868912a6 0x954534897f02e6 0x453683e91366) (w 0x9e66e98cca80c3 0x9fe39d83611b89 0x3842148c2c31475 0x254c2d282910ebe))) (q (q (w 0x15544968107023e 0x27b403082fb14ce 0x2fac13c89d104fe 0x29bc1308a7314da) (w 0x298c12a8a6501ee 0x952030c0011366 0x1840008a6d1bde 0x3de35c82e480c3)) (q (w 0xcc07b87b30ac5 0x13bc0678461085a 0x36042d5890d0542 0x68c02c8065085e) (w 0x41c05e805f06f2 0x282412a832d042a 0x26cc3228b5f0eba 0x3a22019c00114ca)))) (q (q (q (w 0x1a641ec88951b9e 0x27b458e87bd0ef2 0x439a875d0066 0xa442b587788067) (w 0x15fc72786b119fe 0x1d74536803314ce 0x29cc58881bb161a 0x9545378beb0f46)) (q (w 0x1845048a630f56 0x29b43ae8c430002 0x18450487a314e6 0x25d2019c00114c6) (w 0x37644e882e71bfe 0x401980d513da 0x299c3218cc10ab2 0x3546f589d113da))) (q (q (w 0x1e7c5398a6d1bb2 0x298c12a851914de 0x1860008a650066 0x19c26c84650ef1) (w 0x4dc09980db080e 0x1fa444f84f709f2 0x20dc2b9819f0866 0xbec10784011752)) (q (w 0xbcc00d89d101ba 0x41c53985b314da 0x24b45af86ff13da 0x19bc3a88a671b62) (w 0x1841ba865b0aaa 0x9545348a230a32 0xcc11d800114c6 0x3cc536401b87d2)))))) (q (q (q (q (q (w 0x29bc1ba86650e02 0x95400d86670396 0x6e019800114c6 0x33c230802d02ed) (w 0x7641c68021098e 0x35bc13189750f96 0x50c35b8dcf05ea 0x391451d84df028a)) (q (w 0x1ef43bc86990b26 0x1c7415a8953163a 0x1cd43ae8a6d14ca 0x29cc5b089d116be) (w 0x155449681070f46 0x9545f5836513da 0x28243d5803314de 0x310c0008a630036))) (q (q (w 0x1e8c5398a6d0eba 0x4531801b1412 0x412f80e08037 0x1df434b8a3a8043) (w 0x28bc016c58b0b8a 0x401089ed1c62 0x3f400d40218036 0x1924516802114e6)) (q (w 0xce00089b314ca 0x18651c87810525 0xaec21d809d09a5 0x17340308a67036a) (w 0x7147008b670b16 0x59c3a6897511b6 0xcc4e88e2f125a 0x13ac4d98a2d0c92)))) (q (q (q (w 0x1cac532801b04aa 0xcb4000802114e6 0x6c2f282551cd6 0xb3c13d40338002) (w 0xbfc46283fd13b6 0xa640e283cd0df6 0x340406c89751a22 0x1a24249821f12a6)) (q (w 0x288c3b5892910da 0x6c2a78a6f0c92 0x26cc0f588ad04aa 0x20b473d40618002) (w 0x19448681d30cf6 0x18453386550282 0x1f1c40b88dd09d6 0x1d3446d887f11ce))) (q (q (w 0x1cac5168127125a 0x29bc324802114e6 0x6c01989ed0a9e 0x44d98a6504aa) (w 0x1840a589d080c3 0x29bc4968a2d0c92 0xcc4f6854f024e 0x29940108a730e56)) (q (w 0x6c00089b304aa 0x453682551bde 0x85412d8be68043 0x75a019c6490e66) (w 0x1d740c58bcf1b02 0x162c097856280c3 0x25d42e78b1515fa 0x1d740308a670066))))) (q (q (q (q (w 0x28b43d08a7314da 0x84504801b1366 0x29ba019c00114ca 0x95401980618a9e) (w 0x29ca019c0010036 0x282453687a102ae 0x6c01989ed0042 0x6c12a80610002)) (q (w 0x1adc2c540338002 0x2c5c27586610dae 0x1e845398a6d15f6 0x27603085fd0ed6) (w 0x40108a090066 0x64a010c01b04aa 0xbcc6c481450d72 0x171c4ba40338cda))) (q (q (w 0xe40cf81a91822 0x288c28c8551125a 0x28b43a58a6514d2 0x2f642989748073) (w 0x1d7401c86970ee9 0x6c01080331412 0x2f201cc00104aa 0x172c0a28dad059e)) (q (w 0x19b401c858b0b3a 0x6c01080331412 0x24b201cc00104aa 0xb464740bd8aa2) (w 0x27b43a083d90152 0x13ac5b980010072 0x8412a866d0036 0x171467f8a3a805b)))) (q (q (q (w 0x1d740c58bcf0d62 0x118420a81f28073 0x1ec409b880500b2 0x1fc4456842f0866) (w 0x237402b80d701a2 0x6bc3a68ce711ce 0x27b42a8892d020e 0xb45b6815712a6)) (q (w 0xe453385f70c86 0x13ac33680331412 0x8ec00d82551446 0x28b43928a650042) (w 0x4536875d0002 0x1efc1dc8820805b 0x27b405b8d1d0432 0x1b4038835d1136))) (q (q (w 0x10bc21989f91d06 0x9f45818415041e 0x210c4568b670c02 0x237446d81ef03e2) (w 0xc44669886d11ce 0x1d2c5348a230a32 0x19b41798a2d0e4a 0x190c2fb892d0d12)) (q (w 0x59c4f6403394ca 0xd9c0958e1512ea 0x2994321803313a2 0x19b445184eb145a) (w 0x15441798d890d4e 0x29cc3d08a0914da 0x95400d8021005a 0x37940d240338002)))))))) (q (q (q (q (q (q (q (w 0x19b46c4803314ce 0x1e845048a6d05e6 0x954000802d14e6 0x403080210036) (w 0x2822016c01b04aa 0xb453681e1013a 0x412a801b0042 0x6e1d78cf08003)) (q (w 0x860f580df04b1 0x2262016c6551bc9 0xf5431640338362 0x15e1af8c6c8073) (w 0x325a030c0630ced 0x18c5fa409d80c6 0x2de6718d108153 0x27da06bc1090d0d))) (q (q (w 0x34c3e040dd820e 0x3b404340df81b6 0x199c20f8460810f 0x3ce48f893881c3) (w 0x2de207bc6671701 0x187c29040fd9c3e 0x283a084c87f106e 0xd4a093ca110c86)) (q (w 0x1c3c3808e5504a6 0x50608d8412825f 0x50e6f983c51931 0x339a0a5c4ff1791) (w 0x10cc290415781b2 0x13e44d04105820a 0x62e1e28be482cf 0xa2a0c9c2f117c5)))) (q (q (q (w 0x1d940a78635050a 0x202412487070ec6 0x1a820d1c3cf0d62 0x1ef430682a31c4a) (w 0x6961c88bd1163a 0xfe20d4cd130e99 0xe5430441af84a2 0x84423d41b587f2)) (q (w 0x1f624b807c8397 0x29c40ebc54314b9 0x36fc3a641d99522 0x29c20f0c717073e) (w 0x8ca0f9ca630f36 0x84631b863500aa 0x87e37f87051869 0x339a119c72d190d))) (q (q (w 0x4505425181fe 0x9660008a6084ab 0x453085371495 0x150c2978a4c84bf) (w 0x2d7212fc25f0002 0x6b40d4426186ba 0x1541a9426380ca 0x9fe2e28d3484f3)) (q (w 0x3442142c7171a01 0x334c37786eb173e 0x2a0a148ce7f11ba 0x19469742998e42) (w 0xad64818b8c855f 0xcd215dc73f1705 0x4247425b84b6 0x52e2c8814a857b))))) (q (q (q (q (w 0xb0e35e84451935 0x4ca0b4c3a902d1 0x8a162c137002a 0x8e399821b0866) (w 0xb2e27782ef0169 0x18d216cc1d30165 0xb8639b85f90c9a 0x15663480551a65)) (q (w 0x2eaa0f2c3a703c9 0x185a172c207189e 0xc2c30442e78c9a 0xbd605f812485e3) (w 0x2d8a04cc2fb0131 0xd9c6ce431f8cd6 0xd8e00089d28663 0x224a1b2c6470e99))) (q (q (w 0x1134296436d8a7e 0x1e443c987090d6e 0x2e7427d43778e7e 0x7c438e8b55115a) (w 0x6de0db83de83e3 0xc141a581af1785 0x2d4c20041af86ce 0x28bc091437f87f6)) (q (w 0xf540c9438b9972 0xe46182899a871b 0x30da1cbc0ff177d 0xc141aa835100a2) (w 0xe7607383248733 0x39a21cfc0d30f69 0x2b1a1d1c0d303d6 0x17a412743a5975e)))) (q (q (q (w 0x8542fb8c56849f 0x2d426280ac8757 0x1cec1b088648767 0xf063498612876b) (w 0xf4655e830b0515 0x2b221edcded0f71 0x1e9454943df8f4a 0x45648a5f0a86)) (q (w 0xf8e1d28cd71506 0xea418a43e594e6 0x15c40b043e781b2 0xfae2498ce282c3) (w 0xfb635a84550bc1 0x11821f7c39b0395 0x1016277844300d6 0x335c54180011491))) (q (q (w 0x1a7419d43a5874a 0xb9a204c2fb042a 0xbcc13342e78bf2 0x14e4170442186ce) (w 0x103a170c5f9100e 0x34c2060c02f0182 0x198c36f44278d36 0x30c4290442b8d26)) (q (w 0x10b6083887f0512 0x1bb2219c00701e1 0x1cec3a844378392 0x1cd4625852888b3) (w 0x119618081ca88bf 0xfe2233c5d702a1 0x6fc61542f185e2 0x11ae272882488d3)))))) (q (q (q (q (q (w 0x3da237c6931a95 0x154225447b8402 0x1d04168448f98d2 0x127e34a8d4a892f) (w 0x2742251c73f1b99 0x21425544a78a62 0x129c1b144ad883a 0x129e17b8d0686c7)) (q (w 0xaee35b85d50575 0xd8e4f08363139d 0x382258c73f05a1 0x145a070c06d087a) (w 0x10f620f850101c6 0x2e4a219c00d0865 0xb2436244b99682 0xe7e06d839e897f))) (q (q (w 0x6f417583c71549 0xd4c0508196898b 0xa62050c30b02aa 0x3644aa4299969e) (w 0x6420c44cd925e 0x134e0008ac08033 0x135e3a284431571 0x1a8c2b78b291185)) (q (w 0x184c1018517094a 0x166428080e5061a 0x108c45e8745083e 0x193c53885f909ae) (w 0xf6425f8636861b 0x1d1428483250686 0xd1406644fb860a 0xd4a066c305064a)))) (q (q (q (w 0x1d1411781dd0592 0x112c63c84fa83bb 0x17e44e684c90022 0x14043848283001a) (w 0xd1628380c30a0a 0xd0e18283430649 0x13ee3518b290021 0x140438485f90a11)) (q (w 0xd1431b44fd8a0a 0x1d1406184fd0686 0x31e422543438bf2 0x13245e681190022) (w 0x344e6863706a6 0x1c445d3838f0ece 0x1d142fc83050686 0x13ea143c283050e))) (q (q (w 0x33f430b86150942 0x39405f8c6b0642 0x1d9c1c78287019a 0xd0c38883930ec2) (w 0xc142fc87450506 0x11fc5a68768819b 0xd0e4cb8a6e850f 0x1c4414380110ec6)) (q (w 0x2f4407280c319fa 0x185425086950652 0xa2c10188150c2e 0xc142fc8745045e) (w 0x1a5425f4287819a 0xa2c19087870c2a 0x7741a9834f0e22 0x33418280bf0186))))) (q (q (q (q (w 0xa1c31b89cd0992 0xca2061c7450bf2 0x1d7c00843458406 0x269c1a1434f9716) (w 0x112c388834f0f9a 0x7741ad8119018e 0xa2c71a8acd10d2 0x18dc26480c3068a)) (q (w 0x340668287139a 0x30e18285f90e8a 0x81c2118cfd0651 0x226c26b8a4a818f) (w 0x17e40618305018e 0x10941e0800e818f 0xd4c1c7871109fe 0xc14319844b00a6))) (q (q (w 0x17e40a788490516 0x3363598745018e 0x46630b8bab0819 0xa1e08c82071125) (w 0x30c066863b0462 0x3363a280c70bf2 0x8c420782070231 0x30c2fc86370c6a)) (q (w 0x23321a1c745018e 0x185a08cc119040e 0x1c4410183450a1e 0xd4c5e6878707b2) (w 0x8c44e6805303ba 0x30c18285f90232 0x4661a18745018e 0xc342a1879b11b1)))) (q (q (q (w 0x107c1f286130d22 0x33435884d70846 0x17e406383430232 0x33629880c78186) (w 0x3342fc80c3050d 0x1d142248ab8819b 0xc407c83288233 0x81c44d4031881a)) (q (w 0x30c18280310c2e 0x17e40638119019a 0x30e2818b948063 0xc4327864b14b1) (w 0x31e3b285fe8063 0x33641682031965 0x1e3a07cc0011499 0xac25541199c7a))) (q (q (w 0x8c63d48a8e83bb 0x2ee2143c41f093d 0x13743db430d81b2 0x1d946fa409d813a) (w 0x193417043438e0e 0xa663a5829885c3 0x361a048c5970121 0xa6c03e43458b9e)) (q (w 0xa6e30e82e080fb 0x1212130c3cb04c1 0x3bc17242e18e66 0x9fe3b1827e85cb) (w 0x11aa18fc375063d 0x1954202434f8cc2 0xe3e39983bc86b7 0xd92086c7330219))))))) (q (q (q (q (q (q (w 0x1d040d143658e46 0x79638d81e48347 0x9da063c707018d 0x1cc4120427785f6) (w 0xe4e0698e688483 0x55a0b5c73102d5 0x41c15041578e2e 0xeae32283aa8543)) (q (w 0xa42010c6450041 0x190c54f42918e2a 0xd746c743bd9556 0x77468d43c1905a) (w 0x5640c541dd8d26 0x106c237418b8ece 0x5963b18164880b 0x9ca206c58d1925))) (q (q (w 0x19244e2427387b2 0x20243f14425953e 0xff458085e28893 0x1a6c23c81cd1926) (w 0x26ca225c6df094a 0x180a235ca670c8e 0x6cc485428f851e 0x66c0a3809502de)) (q (w 0xea457a416f8332 0xe0c19c419b8e36 0xd845cb41b3870a 0x11be6ad828a870b) (w 0x11ba23fce5516ba 0x11fa237c70f0616 0x64a23fc34d0616 0x44e2419386ce)))) (q (q (q (w 0x1d8c20288c2890b 0x4c60988834893f 0xc9e0f180e5064d 0x2d5468880db04ed) (w 0x20fc45b88131076 0x29c2250c33b04ef 0x2b62255ca5d0a92 0x239c46d884316ce)) (q (w 0x135e2988a70897f 0x191c10a84bf06c9 0x150c53844bf8e46 0x261416b847089f7) (w 0x16ac2d985b51592 0x1b9c0b585730d4e 0x108422342d78dca 0x2cd4133442188e2))) (q (q (w 0x7fc333842089fb 0xb5c1078215138a 0x2a4438b8b3113c2 0x7fc33c84fc8843) (w 0x6e448b44fd86ce 0x16403981370a07 0x27841cf8b3a80e7 0xb140d88963010e)) (q (w 0xf0c4258a430f6a 0x21d21cfc3e9130a 0x212c292867f0c42 0xcbc1cf83c309f2) (w 0xfa410c81070e5e 0x278449c8ac0865f 0x1d34473884315de 0x2782282c1070e4e))))) (q (q (q (q (w 0x141e38b8b3103fe 0x16cc56483d50a09 0xcba282c107021e 0x2a7a197c5ad0b6a) (w 0x17b42be804101d2 0x33c033840709b2 0x29746738187058a 0xe7c27a84f70356)) (q (w 0xcbc17085230a42 0x41c5388a43156e 0x1f1c10c89c50046 0x21fc46e88ad11ce) (w 0x1d3447288a511b6 0x2972020c79f0e4e 0xcbe08385e50842 0x17dc30183eb1ad5))) (q (q (w 0x16413281ff153e 0x6c401980d1030e 0x27841b3808712c6 0x22b459a8985170e) (w 0xe041db83830f8e 0x1d3402088e711ba 0x29c4393820f065e 0x1064e28023020e)) (q (w 0x16cc2da8301073d 0x1f1c144833b140a 0x1d3447388db1086 0x1040b582d7056e) (w 0x8c0838a710e4e 0xb5c12d4041938a 0x43a12dc1070e4e 0x10419785051a42)))) (q (q (q (w 0x2b02020c9c5020e 0x83c18b81e31ae2 0x24fc03983810676 0x1f1c42181b30a96) (w 0x1d3447387f10602 0x29743928b3114e2 0x19740208aaa8367 0xd9c1328df303c6)) (q (w 0x24fc03981b313c2 0xec450d8b350a96 0x1fc419d8339041e 0x1c943a688e71086) (w 0x29c459883010702 0x2a420d9c9c514ba 0x6ce52e81b309f6 0x4ac3538c2d0f09))) (q (q (w 0x210c61488f91b12 0x2b241dc87570672 0xc0439384eb0fc6 0xb5e1c08d6f0a32) (w 0xd9c1368b6f1789 0x2b240f68438865f 0x1c445e83090f3e 0x35bc1b38b6b065e)) (q (w 0xb5c54884710702 0x6cc3208ac1077a 0x6ce4f089c514ba 0x297216bc1b102ad) (w 0x2972197cac11636 0x20416543818a96 0xe0e100826e8597 0x28f45cc8695159d)))))) (q (q (q (q (q (w 0x2e6c1ec43b185e6 0x2ac48b43b98d62 0xeae0f383aa87d7 0x1e4222fc6b108bd) (w 0x8d227ac7630ba6 0x217227bc8291c86 0x31a463145058dca 0x10942a184551522)) (q (w 0x191c5558ac114ba 0x1cf46314455938a 0x22f42b78309120e 0x17e42118743108e) (w 0x9c2284c4ff083e 0x16cc4c28ac91ad2 0xd0448342718b6a 0xf746dd84870e8a))) (q (q (w 0x41c08089ff130a 0x364138852701ea 0x15bc2b589630362 0x82401780e90b22) (w 0x230c27f850913c2 0x14c4217843b1502 0xd6c22a81d908c2 0x166420f8287080a)) (q (w 0x191c55584250c82 0x27145608a5d09de 0x29c20ecc93f14e2 0x76652e81d90a96) (w 0x174c5f68a33061d 0x82448389850012 0x10bc28484ff15a6 0x31a4358849f1186)))) (q (q (q (w 0x17e45a6873d00aa 0x19420282870b32 0x152c49f81d9122e 0x27143238aab14e2) (w 0x1904560842514ba 0x1d9c27f890683b3 0x2ca414588c30616 0xa1c2fc8745029e)) (q (w 0x764631414f880a 0x7642a18a9083b3 0x2a020ecca5d14e2 0x76652e81d909ae) (w 0x9c62a1879f1521 0xd066348ac914e2 0xbc4b1859101d1 0x14244f0820905ae))) (q (q (w 0x41c2a184ff1522 0x101449f89ff1186 0x1664143854b029e 0x110c540872514e2) (w 0x7641a0843f0876 0x29c216bcac1029f 0xc145bb43418702 0x8546998aaa86b7)) (q (w 0x2e045384381841e 0x8a40a143dd8a0e 0x4cc03081388287 0xa9425486a480c3) (w 0xd8c3d28b048273 0x184431801886c7 0x18626e8ce30172 0xff460483cf06f9))))) (q (q (q (q (w 0x109643488108173 0x2e0221fc7f1055d 0x1156386840b004e 0x32606580c90e21) (w 0x32e1458ba70f85 0x101a1b1c36313a9 0x2b5c0808167058a 0xd32203c5b50356)) (q (w 0xe0a1a6c26108de 0x150c4e8438380e2 0x4042904487939e 0xd8e2438362893f) (w 0x1f8a243c2a518a5 0xa22254c2f30cae 0x239c42188db0f06 0x307430444d7820e))) (q (q (w 0x2f7c1a385079c1e 0x141a1a3c1d106d2 0x2cf4648450785e6 0x29fc2aa8a4c8a13) (w 0x29d4541879f0a17 0x141c1fc8627068e 0xda4415434786d2 0x29342a18a608a1f)) (q (w 0x143e28783628a23 0x84228bc5cb1b21 0x1cf435885f90c96 0xad615a8cc08423) (w 0xd1c4978c430009 0x846218a76868f 0x237446d88ad16ce 0xd8c38b8cc111ce)))) (q (q (q (w 0x29e4323875d068e 0x205c50a402198ce 0xb3c17b88e7121e 0x310c1fe8cd319ee) (w 0x26241aa892f06c6 0x191c01089ef1006 0x29e4391875d136a 0xff2010c62718ce)) (q (w 0x2a04313802105e6 0x29d43d587a51416 0x29d2010ca7d0a22 0x2a0c3cf85118a22) (w 0x3fc0ab40218042 0x1e7c58a8a828a3b 0x24ba293c25f14ea 0x376473783630a3a))) (q (q (w 0x25543938021033e 0x190c0a4897716b2 0x1d743bb869114ee 0x29842cf858f048a) (w 0x2a0c2938de314f2 0x8612f8a750f3e 0x26d40b9834706c5 0x1a243488a770042)) (q (w 0x378c53c875d0eee 0x97c53a879f1506 0x29d43cf8a830c4e 0x167c530402184be) (w 0x38c4517856b048a 0x2a0c293802113de 0x29f412f8a750f3e 0x13ac32a84488043))))))))) (q (q (q (q (q (q (q (q (w 0x2a043d2851082e7 0x19e41b142458042 0x2a0c5b48a60868f 0x2a043d58a750f42) (w 0x9161228a0b0f4e 0x112600087a514e1 0x144627e866714b9 0x83c19d82f90645)) (q (w 0x1d3447388430a22 0xd0449f81070e4a 0x14460ff83670002 0x11c45e80e51449) (w 0x190417284fd04de 0x7fc33c8b350a22 0xaa2172c3670002 0x14461b383311686))) (q (q (w 0x14443a3822507d9 0x2b0452e82f316d6 0xfb61b38641077a 0x78c13281791669) (w 0x239c3f8804100e6 0x13ec1f68a910e9a 0x1c9411d810705ca 0xd9c0008341127e)) (q (w 0xffc2a181d48083 0xd04197833305e6 0x7b4416834915ca 0x2b044d78367060a) (w 0x4555804113fe 0x2cc433384fc8083 0x27fa020c0010082 0x40ff82e51966)))) (q (q (q (w 0x40208a5c80e7 0x5e632884fc8083 0x16cc548812b1581 0x428c8ac9185a) (w 0x2cc41f6874c8257 0x313407b8a5c84cb 0x1fbc472826503fe 0x33c48b81ad1132)) (q (w 0xd9c3928331071a 0x21c4b18341127e 0x5e402040878002 0x8ac112851081ef) (w 0xa24043812a82f3 0x9946bc88db130a 0x2cc41a0893f0e4a 0x3b44b180cf07da))) (q (q (w 0xf02112c0010662 0x4ea172c30503da 0x245c04381930256 0x339c6bc81ad130a) (w 0xcc406780ed12c6 0x3dc1f68b310e4a 0xb944ff810702f2 0x21e0008341127e)) (q (w 0x2034162819f07ed 0xa2417083af0086 0x8ec521810f0a42 0x24fc083861d06ce) (w 0x3722021c87f0682 0xd0c06384cb0cba 0xf4c35f8797059a 0x10c2d5812b0e7a))))) (q (q (q (q (w 0x21c14082a705ba 0x99447388db0fe2 0x2cc41f682e513fe 0x1c9428c817901ee) (w 0xc9c46640438002 0x2a4442285b5073e 0x281427d893905f2 0x29740d9833b066a)) (q (w 0x210c3f887c70512 0x5ac47388db09ae 0x1c941f682650046 0x2aac1b3823b0622) (w 0xd0449f8107041e 0xb0411182a70002 0x104a043c0430082 0xf741c1883901ca))) (q (q (w 0x21c0398a5d0cce 0xd9c00082dd0446 0x2972039c0430082 0x144411280471aea) (w 0x104107800100e6 0x89c28840738086 0x10403989ff0442 0x2972020c0010086)) (q (w 0x22f41cc8ac904e2 0xd545a183050f76 0x394154404393fe 0x2b142a48a5c80e7) (w 0x2a42021c043010f 0x339a063c0050a5e 0xcc0d887e91b4a 0x1d3207bc1070e4e)))) (q (q (q (w 0x1fbc56d88e50dc2 0x75c548410f8fd2 0x24fc6938a8101ee 0x3b44b180cf0682) (w 0x43e393810e8257 0x2542768c391601 0x16452e8917130a 0x22644ca81ad0342)) (q (w 0x41c07b8a91021e 0xebc0954095875e 0x3de0ec8043064a 0x2c041958203018d) (w 0x31e28c8341127e 0x4ae58082030655 0x2a4448b81d31825 0x30b42da82af159e))) (q (q (w 0xd0449f812b130a 0x2544b1412b9502 0x148c09580cf01da 0x236c3a686e51662) (w 0x43c4208adb110a 0x349c54081070672 0xebc3938341127e 0x26140638a80812b)) (q (w 0x24fc19c8cd9020e 0xcaa063c3af0682 0x4ae3a68b31040e 0x22f40638adb11b6) (w 0xbe4184809500e6 0x1c9c0ec89c501ee 0xbac1fc40958086 0x2a445df8917060e)))))) (q (q (q (q (q (w 0x1c9c09588e70fe2 0xd0449f8a81020e 0xc2445e8d2703ae 0x124c03040c780e6) (w 0xcea030c6050c06 0x85412d83c30602 0x148c01d85b30b6a 0x3de03181070e4e)) (q (w 0x3da095c64f05ad 0x21fc14488510a36 0x1d3207bc9451086 0x2b6c471833b0dce) (w 0x1c9c125880f1026 0x25406383248277 0x1cc4e2804303b2 0x2b241c08446818f))) (q (q (w 0x34407b41798676 0x339c15b88e711b6 0x96c0b5874d030e 0x290c10a805f0842) (w 0x6c452e81070e4e 0x8fc03040f79522 0xbe40c9c6f70676 0x22b443f83250076)) (q (w 0x33c06888430fe2 0x239c46e88db00c6 0x2cc4315818719ce 0x3dc555812b153e) (w 0x290c54881b114ba 0x41c39381d9138a 0x2a0427d8341127e 0x10c06380371a4e)))) (q (q (q (w 0x2b02063ca5d07d2 0x53a0d9c3f70c12 0x2b045988aab0cc2 0x19409d8187042a) (w 0x67c0e4891714ba 0xcac18381e30366 0x31c4b180ed064a 0x2546938a81020e)) (q (w 0x7641a0893f138a 0x5e204ac0430e4e 0x1b9c5988adb077e 0xabc0c387e9021e) (w 0x261448b80ff00ca 0x1c9c0cf81bf0392 0xcec1c08c62818f 0x1c9c5df87e915b6))) (q (q (w 0x41c6938a8082f3 0x5e20d9c341127e 0x1c9c0d981870dce 0xd0449f81b900ca) (w 0x41c0c341799522 0x1943938b31000a 0x5e456041b38372 0x24fc54889170366)) (q (w 0x39d456041798682 0x258c54880c702f2 0xd0449f804303b2 0xb2c48b4179938a) (w 0x4dc1cb805914ba 0x261407f81ab021e 0x1e7c5648acf07aa 0x24fc4b180c71582))))) (q (q (q (q (w 0x2a440bc83af0682 0x75c0ec89c50086 0x43e10a816a818f 0x4dc0c385050fd1) (w 0x297427d80f682f3 0x64a011ca810046 0x22b443f803b0df6 0x18c06888430fe2)) (q (w 0x339c47388dd11b6 0x2a7c598862b030e 0x2a440d88a5d0256 0x8c0838aab03ae) (w 0x271452183e91502 0x1c9c0ec8341127e 0x21c69380c70086 0x31242898dc68047))) (q (q (w 0x10e18184648077 0x293c043c79b14b9 0x297c52585450076 0x100201dc36b1056) (w 0x7cc53940c78a0e 0x15241b580c71056 0x29b201dc03b0a9e 0xec07bca590a92)) (q (w 0xdd459b403b86c6 0x24341cb89b28257 0x27b466e87e912ea 0xf241e38a610b72) (w 0xbdc1fd83af078a 0x152409584010c12 0x85453341938a7a 0x75e10a84a08367)))) (q (q (q (w 0x29843cd800114e1 0xcec56e80aa83e7 0x299c17b8215121a 0x1ccc083845f07fa) (w 0x5dc040890c844b 0x254c0a38bbf019e 0x21cc64a87ef0266 0x25d442081ab0b6a)) (q (w 0xebc56783d51a3a 0x4ac4d98669044a 0x29cc399810705f6 0xd8453089ed03e6) (w 0x13642f6412b8326 0x3dc2a4812a8327 0xb246c6412b8076 0x8961f886d90dbe))) (q (q (w 0x34fa11fc623072d 0x4aa125c2fb04ee 0x1fa4055412b8a7a 0x96e2d98107106e) (w 0xa6a132c6cd1c51 0x1d8c70242718d62 0x1a545678d470986 0xb5436c86dd1802)) (q (w 0xc3214dc65f0e6a 0x25ca153c19b1062 0xa9c4a88c35047e 0x242c4c68ba70e1e) (w 0xbdc176860904ca 0x26c417d831107fa 0x1644702423f8d72 0x33c04084e90302))))))) (q (q (q (q (q (q (w 0x4cc525898d12a2 0x2d543f783870336 0x21040d580ff0dbe 0x34fc4b986951076) (w 0xebc1f883d5159e 0x85414d86b7047e 0x197c1388a530e62 0x27ac17d8a510c72)) (q (w 0x8fe52f89b1070a 0x15fc04585ab0321 0x294c0d580ff015a 0x2b3c12589730102) (w 0xff417b83af07aa 0x32f2045c2f700b2 0xff41ea89730356 0x542045c2f70116))) (q (q (w 0x2ac4b98a4d0bbe 0x25ca056ca5f072e 0xff428a83af1a5a 0x10d406980db0396) (w 0x2d5441e8d1103ca 0xbdc04587fd0ffe 0x295450f80ad1216 0x297c39a871b05f6)) (q (w 0x1fcc68c408b83d6 0x1b642998c5f0982 0x202421c87e30afe 0x16dc52980bb0d62) (w 0x79421a8a4b019e 0x1fa45aa8b671a22 0x17943a5808b0fd6 0x297c38d876b05f6)))) (q (q (q (w 0xdda045c1eb0bfa 0x177c1ea816f0afe 0x3fc3e28a4d12e6 0x47c41a80f5020e) (w 0x3641d485850336 0x297c11f808b12a2 0x27ac17d89b10f36 0x4ac07b8b0b070a)) (q (w 0x36cc5ed403b8076 0x3dc01d83750117 0x45f8403b8256 0x4ac01d80ad94ba) (w 0x2ffc525403b81f6 0x152401d8e668257 0x399201dc03b0256 0x7ac1f3416f8a92))) (q (q (w 0x217c4f541919362 0x79616082388397 0xc7c13383f9008e 0x27ac17d831b03c6) (w 0xbcc1ba885f0cb6 0x1d4211fc0d90cd6 0x1fbc06e8a4d0e72 0x3761ba866b106a)) (q (w 0x67c38e823f0396 0x77c34882368397 0x3740cd8a5d0ff6 0x27ac37f870105f6) (w 0x72c5288db90cca 0x3761ba866b033e 0x1bfc39c8e8f0aad 0x22c52e41cb8ea2))))) (q (q (q (q (w 0x25440e68a4f0396 0x22e1ba866b01ba 0x4dc4a881c91319 0x21045aa87ef0336) (w 0x41c10a833b1076 0x376397819f05f6 0x21fc21a85bd1461 0x10c41698b55115a)) (q (w 0x2b4c12787eb0fd2 0x242c4c68101177e 0x67c0df81c912e6 0x17dc397871b143e) (w 0x1fbc03041cb83d6 0x6444198835115e 0x7ac1d181cb12a2 0x1d4452886410bee))) (q (q (w 0x3744f5873b076a 0x21645278a4d14a6 0x287c0cf85450a66 0x292c38d808b1362) (w 0x2fc2030cb0b0076 0x1cc413b833b020e 0x37652882fb042a 0x117c3f185f1149d)) (q (w 0x64459282328397 0x7340e2895112e6 0x72c52f879b149e 0x26c452880dd14a6) (w 0x3fc09840dd8116 0x25cc4c680d90336 0x7340e281d312a2 0x66a098c2fb033e)))) (q (q (q (w 0x3fc17d80d913d2 0x72e0558bf08323 0x294c10a87310929 0x2b6c1198a5f04e2) (w 0x72448581cb0fd2 0xbec0cf819112a2 0x242c4c682a68323 0x25cc0df81c312a2)) (q (w 0x3740988a4f0322 0xfcc4f582fb0e9e 0x26c4030836107ea 0x2b4585803b0116) (w 0x14f42a4825880c3 0xea41df80988117 0x7144a9897501b2 0x298c4f68a73039a))) (q (q (w 0x7cc53940dd8e36 0x298a06ec03b01ba 0x299c539817308be 0x2ac48641318cd2) (w 0x254c0e681c914c6 0xbec3f4882f0336 0x4c43bf80dc8323 0x347419d83af042a)) (q (w 0x41c399819115b6 0x22c5388a6105f6 0x14f44f6803b00c2 0x1162045c9b300c2) (w 0x184334808b06c2 0x298a045c0610a92 0x152406ec54f0f36 0x1b7c6c686d88263)))))) (q (q (q (q (q (w 0x1b4106831e8323 0x2ce411c41c3800e 0xc4474186990386 0x217c32d82f30cd2) (w 0x117407e41c386ea 0x3f617986df0322 0x196c07e86910385 0x19a43bf813114e2)) (q (w 0x18404583750a92 0x4c62a48a7281fb 0x3f409883751b65 0x2c2c58780610116) (w 0x22e000893e80c3 0x29cc2a480dd14e1 0x433483590a92 0x404340dd86c6))) (q (q (w 0x21e5258545149e 0xc9207ec2150541 0xd441cc812501ca 0x122c3f34125860a) (w 0x21f4259881b0d16 0x294068809d0bda 0x67c4a881d50b0a 0x16d438c8a55143e)) (q (w 0x242a052ca4f12e6 0x22ac05280ab0392 0x3f421887e9113e 0x27ac10a805f0512) (w 0x294c4b985b5024a 0xd643208a5d10b2 0x293c31c8a511362 0x21bc6d98c190aae)))) (q (q (q (w 0x67c5878a5f0e6a 0xec06e80870a32 0x1841b1836b1616 0xec1ea83f88077) (w 0x297c39a83590d9e 0xd8c1b580dd010e 0x14f45db403b80c2 0xec030cbf100bf)) (q (w 0x75a043c0f70077 0x29b2052c2fb0e62 0x3760008a7d0a62 0x111c546854314d9) (w 0x2afc07eca5901ba 0x3742234125810e 0x3760438abf14b2 0xa2c5678ba70729))) (q (q (w 0x2c54645832a8263 0x4040bc4191963a 0x37454641798b6a 0x664267819681bb) (w 0x6661aa8362832f 0x70e1ae865d0285 0x25020e5c2f11ba9 0x29ca0ebc93f0f32)) (q (w 0x129435241df8f32 0x8366228a7283e7 0x29e2119cd1706c5 0x109a11bc7250e46) (w 0x1e641f2423f85da 0x118422781730497 0x1c013847509d6 0x19245324265883a))))) (q (q (q (q (w 0x19041328d1b1366 0xea40f58dd684ef 0x254c4d98a6511ce 0x8cc38987250e9a) (w 0x99468d429b8622 0x9dc530829b0cc2 0xa44067818084cb 0x7344d98a6503d6)) (q (w 0x178c0aa860884ef 0x391c0b9844b02fa 0x77434482770c82 0x166c04288eb095a) (w 0x13ac1ae8265039a 0x29c420e847908ea 0x216188825f0a6e 0x19b403881c31099))) (q (q (w 0x5f620e8475000e 0x5f40428e3704c9 0x97c29b8a7109d6 0x25d4157890c810b) (w 0x77a0becc1b1366 0x22fc0e28c0f06a2 0x29c4496808506c6 0x150c29b855104be)) (q (w 0x9fc5eb800a810b 0x97c53881df079e 0x21609280850a86 0x28ea0e1c25f0419) (w 0x70c1e7827f17ae 0x27a132c1250a86 0x20b41e586090d36 0x70a04fc475078a)))) (q (q (q (w 0x150c533827782e6 0x26d4157890e8523 0xb620bec17d12ee 0x11ac3a642a785ee) (w 0x18740be87ef11ca 0xd745bc417d8e46 0x11449682a702fa 0x45408d80510096)) (q (w 0x29c438980f509d6 0x2340e1404b84be 0xa6e14d8a60822b 0x22fc1a783631c8e) (w 0x5f40e982f70106 0x187412f8a710e26 0x17bc24b81de8107 0x20c3368115047e))) (q (q (w 0x45c06280bf125a 0xa4402584770222 0x97c2a18a7101ea 0x8fc00f86c68097) (w 0x19b45ad82611b12 0x7e23a835d05e6 0xa6c041c1cd07f9 0x29c41e7835106c6)) (q (w 0xd3c723834f04be 0x29dc10788b4818b 0x306c68d8c6f136a 0x5f410486a70616) (w 0xbdc17682d50c12 0x8dc53380c5059e 0x1d0412f8a710e26 0x70c1a88363079e)))))))) (q (q (q (q (q (q (w 0x70c231804b003e 0x3140ef4111817a 0x282062c25f14e2 0x346c723829b043e) (w 0xbdc17686090412 0x15444968277018a 0xf340e288bf06c6 0x97c538801f0222)) (q (w 0x14dc2a1804b08ea 0x7e092808504ca 0x26c44c5898d030d 0x1d04613404b9256) (w 0xc140f6882d035e 0x10ac72d828506c6 0x2544080804b05e6 0x7440e681d31256))) (q (q (w 0x97c52e8713033e 0x2e2025c4e70e4a 0x1fc4157890b05ee 0x4044d8836511ce) (w 0x151c2f1892b011a 0x294c02588bf0be6 0x293412f8a5d0e26 0x1654273847908ea)) (q (w 0x2fe4619404b92e6 0x1a243f0870911ba 0x253c36d824919a6 0x1ac440489b114a2) (w 0x178c1e7808d091e 0x1c9445f85f306c6 0x139c23c8475149a 0x68c52f40858b2a)))) (q (q (q (w 0x26340c387990c82 0x97c52e87131362 0x8a4701408d9256 0xbcc32b82db0286) (w 0x24ac080808d06ba 0x2140cf81d103a6 0x293439289730096 0x2e62e78c26810b)) (q (w 0x214062c1c50be6 0x1654273825f14ba 0x2974062804a810b 0x7c2ca84e704be) (w 0xa2a025c087024a 0x1b6c3b2822f0d36 0x1ac440482490232 0x11d42f18c0f079e))) (q (q (w 0x2e43a284e708f2 0x97c52e85f30a8e 0x7c042859509ce 0x2e60258087024a) (w 0x404046835d05b5 0x74c4958973181e 0x2e40cf81d1038a 0x49404380850096)) (q (w 0x12e00f8a4d0e4a 0x3812042c3cf184d 0x214613827f17ae 0x494025825f14ba) (w 0x7c525852f003e 0x12e3d28a5c803f 0x293a042c3cf0711 0x32ac1b1408d8f3e))))) (q (q (q (q (w 0x26c4621835514a2 0x3543ae8a530396 0x23452f874118ce 0x1422042ca4f010a) (w 0x1822046c35501e6 0x12a05cc1bf187a 0x7c5278125010a 0x29c40208094810b)) (q (w 0xd0449f40419502 0x3163cc8a90812b 0x2272088c01f0f3e 0x4561fc89391012) (w 0x30da08bc7a50681 0xf941e78399022a 0xc141aa81250222 0x195404f411186c6))) (q (q (w 0x27e1e784e5084e 0x1a6404f85130eb1 0x37bc1fc81750416 0x31c283808d0f76) (w 0x4440798cb31a16 0x4941b18355060a 0x82046c085003e 0xeb453140218002)) (q (w 0x3ce2988a62813f 0x316a088c00114e9 0x14c404f41198926 0x216042801f0042) (w 0x27e43684171ad5 0x24b20a1c19513d9 0x34c00e41759616 0x1a8c240401d8632)))) (q (q (q (w 0x32e71a80ca82fb 0x292a0cac53314c5 0x15b437441af8a9e 0x77e3e383e68387) (w 0xd8a092c125142d 0x5840bb41ed800a 0x9241dc8a4e82c3 0x76c35884290e0e)) (q (w 0x4255879d1526 0x65453a41778ca6 0x3dc01d8a0d02ee 0x15140d7417793e2) (w 0x2c220bbc177032b 0x3e452e41af8f52 0x14f412c8a7083b7 0x1ea4056c0ad0a92))) (q (q (w 0xee4503420b82ee 0x194c1058a1d08be 0x3dc42c836102ee 0x21641b082b90286) (w 0x50c0bb80f70e96 0xc2407283288287 0x2c1c3d484aa81cb 0x10a406e41778002)) (q (w 0x17945d7817706ea 0x82e064819c82ef 0x100c19c80430669 0xe9c1f74043865a) (w 0xc5c114c32d0806 0x96614f8e28845f 0xd8a130c62f05cd 0x78c5c3426586e2)))))) (q (q (w 0x9fe08384bc84ef 0x982148c00b0821 0x4aa130c64d0bf2 0x3c148412b82de) (w 0x1cdc1b78cf282df 0x14cc0ed429186c6 0x400241db8a92 0x9c40ed89b314e2)) (w 0xa443d487a3175e 0x3ec3a58b0901ee 0x16043812b06c6 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2072663),(1,3456759802610970293228846808983953707041439748),(2,16711999540),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(12,178125984538633),(13,140195182403647),(14,419247151880939454853230208444748456468486),(15,123708011634809),(16,139102583791737),(17,9298118385985264091260),(20,626473226597592421681140793504),(21,98967322140813),(22,1085494517682479280),(24,127008962437301),(25,84628386433217747979804692),(28,1148524019664019609),(29,16712081601),(30,711652309847171095),(32,76170222711481080994562169),(33,6287839163020111044943508718927876),(36,9408979012556504391863),(37,138551887863905),(42,1148550411634647175),(43,869295345141801113),(47,16711753814),(48,2039894),(51,19948751844240868136501252),(55,3088743),(57,9298118379386046562428),(59,1148548761964470462),(60,15101239320),(61,113945058951344181303648287),(62,1207024624592855044),(63,5030552625516973389041000359534712),(65,1013416031782568093),(66,1144053406526529657),(67,2040001),(68,1035950524204638342),(69,83571205922840),(70,106115153993780),(72,1139532216055480416),(73,232759023736076107084845989908),(74,16912449560),(75,6641530511650326749316),(76,287228385538451353318900047892),(77,18135842811238431282331656),(78,8052809885368284702762095335383058),(79,7221340040619737753741982114807817),(80,40877939517238254298639882952757133456),(81,13208413748962578186278),(82,31133566345106709893292054),(84,10330415394599735599109),(85,84628386433217748785111057),(86,2039932),(88,9408852893623049724052),(91,6247232244784786599469680049668102),(92,72845898068465885511917716),(93,132506789404792),(94,123709286850584),(96,896314743211597958),(97,9335160511064878801074),(98,1135030259923492960),(99,9335137974922451001504),(100,619044376919488645341228990619),(101,631419546256508799318075302060),(102,1031430430359216309),(106,1148550409084133545),(107,14647106643980540108804),(110,16107962561),(111,15089733919008555704326),(112,69218862422775455957721223),(114,117110136406163),(116,8449599694789079015572),(121,123159732363360),(124,16980295880),(125,2039832),(126,1966201),(129,1148550411634589886),(130,12618036868861837647879),(132,124825465155388385798840342),(134,11437373169107428777991),(135,36574064795469738422902806),(136,139103255052384),(138,631422264937474719154634547334),(139,138548733747297),(140,4021700985581706846214),(143,250093206342352544623625445398),(146,1966144),(147,8486529200182671515712),(151,8375677594009993519254),(152,9408708770188167053466),(156,138554371768461),(157,299612923607698523470040317960),(160,8375646055617254277252),(161,16711999542),(162,9408924972659309617328),(164,1148550410023739551),(165,1148538315798208669),(166,299612018352387029025778114591),(167,5111763977345377464972581509496953),(168,77078097884006443927199901),(169,869295895434625183),(171,299617156655902133792211673110),(176,547225718318419920411813888140),(178,1148550411634614491),(179,12618104422856248205331),(180,93091900341310668878880793),(181,36574064795469738422878230),(182,9408947493957323702462),(183,981900731069595794),(184,869295345544593567),(185,9408924972110761763009),(186,16711843864),(187,9187518973138468347991),(188,2454463747326773841203913642156040),(189,11363649245956488470569),(190,5111761501465225093726588064071848),(193,299612018352387029025778114582),(194,981897982156210240),(195,299617157098853675141968347144),(197,986394433817075869),(199,4827787959666002072814074915397640),(200,77078356133923174164635796),(201,106389051217826614702506001),(202,2040033),(203,7637807818416556556438),(204,106115288719412),(205,11363757328498918924313),(209,9408924972660920164535),(210,1148557009911996597),(212,299617157098853675141968330760),(215,105561505857633),(217,1035944466219081767),(218,75566755925857045459648666),(219,10330469437794794242065),(225,75567051244920453612658866),(227,9408978994412817457305),(229,609139345595410449758575583400),(235,1144052854018744344),(236,1134999473396588649),(237,16711852156),(238,4888627757516640124024896825491624),(239,15975443346925367304217),(240,299617156655956188533082005524),(242,1035932929870848134),(244,93091567993669817861308421),(246,8412152194057900466201),(248,126034501659974902866935813),(249,1135037413527888044),(250,1265563178176503830),(261,2787928025220572201898313718226258902486532238),(262,139654889898105),(264,77077913371533558110601384),(267,108203325431501441642864647),(270,1144019320927789214),(271,1112493574115811485),(274,5152328797761643523426853911519417),(276,2535563662182935433296210846433284),(278,138554573168781),(279,3434484921033132443516923968822504812766707716),(280,1117015861279785025),(281,954862087518232597),(283,126458199482487),(286,4575283464424686755886),(287,8892375591354986143917),(288,4464575966839457521686),(290,14362288214),(291,38386604753960420403027993),(292,1148555359906750654),(293,17046675577),(294,76473745654669071571656888),(295,257506036793989633953746829320),(296,2454463750953809410349645024141332),(298,139102583783488),(300,70126147164346734819516584),(301,314466089639593433929370247185),(303,2072801),(304,1121523316177871012),(305,2454463750953809347297600570818577),(306,1121494174018994228),(312,9408961006405741748350),(313,77078097640791172657283238),(314,9076798001594171441302),(315,11363937507119301320757),(316,74356280566225577106915463),(317,89464348029139843910148101),(318,13208413752811003355174),(319,963857185367072791),(322,36573843357952170841579545),(323,8892371100950303678637),(324,15237433991081509568537),(325,12483674284),(327,881448370804924729788666880045),(329,13208364209366676987945),(331,136902083600481),(332,139652339015799),(336,28412966742131483441569812),(341,10330307299411914530824),(342,139654621298785),(343,10330361345906179227665),(346,36574359943352377787457574),(349,1148557009375387855),(350,1116962534630105175),(351,9408965512751396298927),(353,9408884439714182652111),(354,1261025489527685125),(360,9408947495606255362220),(362,9408947495607329104049),(371,1121523316177797284),(378,7895918115861831000198),(394,1387141674136010772),(398,1116976830227611700),(410,1396149973036613654),(411,103367843486942513972305945),(414,819741999438700567),(416,16912687228),(418,1148540514217484384),(419,1031430430090666036),(422,4990069518815370949518593885544598),(423,1085493418036633776),(428,1148554809747972277),(429,7932928714644005372054),(433,1474612),(434,1693419988130258985),(438,968358042323173508),(443,5172611205551537461992838841680006),(447,869296995013271712),(449,70126147051758943091368069),(453,5172640913694370318367563439030406),(455,36573806464465124410597401),(456,9408965501757622247605),(457,35062058741003645136085011),(460,1148524020133961863),(462,959367887847833753),(465,287232617701125675311106826259),(466,17046683713),(469,287234733911821991750637297705),(470,139652204798049),(472,9408924972111030132905),(473,7637744768020833730696),(478,9298194966416557285481),(488,74356059178275094559817878),(492,140200551833772),(493,609136625549358428175966994583),(495,1144052852273913953),(497,17047396478),(498,2080894),(499,11363757328497979400217),(501,5679698654328172285917706078986265),(513,1491011),(514,1085494519158907081),(515,465552803321283097726092635656624212795417),(516,292184982837694851586086641686),(517,70126147096801536703266948),(518,8302034752697057943709),(519,109411205955716),(520,116008275722372),(521,124804368744580),(524,178125984538628),(529,8560320698774204096645),(530,609138741132487128346504085672),(532,1148554810352263352),(534,8377244302933689243461209767206937),(537,810733705035423879),(539,1085473625417687185),(540,631425591254555267487008948396),(542,8449599694788474675347),(543,15975065032461302022161),(544,968384434159108228),(548,116556353511511),(550,1035941177416278150),(551,1035945575865442438),(554,4706086068968265568331064403099785),(561,9408924972109419585729),(563,77078097884002595636502685),(564,1085473625417703581),(566,224305472905220),(567,8892362068459999576233),(568,138551350992993),(569,15053020595190753755202),(571,112709740839044),(573,8449626716386238996613),(574,113809252466820),(575,609139345558503447513672261782),(577,120406322233476),(578,92367298945064),(579,130302598029444),(582,9150670547930928717944),(584,623997346740324037168890609694),(586,93696104699460626340372505),(588,130567973429475023482552332),(591,12617996332615759814681),(593,77078356178959722744570049),(595,1085473625820340369),(596,9408924972109620846761),(597,16913473660),(600,9408924967162288283820),(602,3763563672035219521540),(604,77078245457959033134047404),(605,1148557009375387807),(607,36574286151876881368293398),(609,140201759989950),(610,58337201659966613343051918),(614,7895909108658213396501),(616,1468229559052197894),(617,16107143255),(622,10330568516987066195975),(634,1148553159608090783),(635,4848070368971887026478075889385639),(641,9297807599672186118169),(645,117658012811350),(647,9408924951215678365748),(650,1148550409083936913),(651,9408924968811891384480),(655,4464575992129231691817),(656,1540282755446259734),(681,819750800968704151),(688,139105000104109),(690,9298163434072474353694),(691,981897982156251301),(697,28412966863738020437475350),(700,1148538315932745878),(703,9408961006405741690977),(705,2941239),(707,13245293703768039637030),(716,1040457422299799716),(722,139104395829405),(723,1112516666678870180),(727,178126320082948),(734,12618104421206980812825),(735,122407650373614628820762655),(750,1144037465621446814),(752,1071984270166769830),(755,138551887667265),(765,15436906723),(772,132504104681649),(786,108203214755541699262930991),(787,1148557009375207615),(789,1693419987123232809),(798,1035953266741813289),(830,15348127970173423058976),(833,140203705229375),(854,124825391327875843876003871),(855,1648386740299874350),(890,16913195132),(938,1008928926440464542),(969,140203706269886),(984,1751936540138848260),(988,609136625549358428175966994566),(989,101167217918085),(990,17114833101),(991,1823994134176776196),(992,1842008532686258180),(994,3514653),(995,3547445),(996,10367601624420723245078),(1000,9408965512754818957487),(1001,1148557009375371469),(1003,8486529217774857560160),(1005,881451091183166767883663024196),(1009,9408924972660920287408),(1015,3514649),(1016,3547417),(1017,8265145769249180598430),(1018,1148554809681158351),(1019,262470492037476332793191841836),(1024,3514655),(1028,1148550411634352305),(1029,108211478896886720403791879),(1035,3547433),(1036,1769972931565568044),(1038,1783483730447679532),(1039,940872213290279993158461399100),(1040,1819512527466643500),(1045,1148550409084141728),(1046,106115691372716),(1048,2531609),(1051,15237433991081509568534),(1057,3547447),(1075,1121526065091354820),(1078,544994935452770340),(1079,9408979023553701093560),(1084,1121527164602982497),(1087,3383639),(1088,9408708772936409096342),(1090,3514711),(1095,1026900988382969956),(1097,109960961769604),(1100,10330568524683647590420),(1101,116558031536260),(1105,8892393620598513279152),(1106,3514721),(1107,864771401797632064),(1110,3416421),(1111,3481957),(1118,1134987379439861884),(1121,1135026966690889852),(1123,1143994578694602878),(1126,131951194325124),(1127,963850593599782998),(1129,819735405523927094),(1130,1035908187637710950),(1131,981897982155882520),(1132,1008886589873487968),(1143,3416445),(1144,4422080338314117699579800034803847),(1156,74960817064825511073480744),(1172,13134545706772720951337),(1186,14942159953224739758086),(1203,139102516584605),(1208,711649014467035166),(1222,900803498021822473),(1223,136354877857879),(1224,1117012568181407864),(1231,139104395952301),(1234,2454463750953809441887488074571801),(1247,299616552193145467007030992916),(1267,315820256148460409418912161102249963167880),(1281,1035927981732978822),(1306,9408924974860010840240),(1307,10330613566177009647636),(1308,299612623073582792313586130969),(1309,119860996194508),(1310,9408924974859943280809),(1312,1116972980930379896),(1314,77078356052838589461323934),(1315,9408654724793481027741),(1323,118479379190005248588890142),(1333,1085473625820577952),(1349,869283249305419806),(1368,7121127828872801714200),(1370,9408708772937214402710),(1383,140200686117036),(1384,28412966809682178847457288),(1387,12618009843414641926169),(1389,3383607),(1391,292172589650934328110566522900),(1393,131401304367238),(1396,140203706269907),(1398,1540282755446104086),(1399,11437512784544503603222),(1400,11437373172956055117855),(1406,1148550411030225055),(1408,106115691282591),(1411,16711680064),(1412,12885884992),(1413,2039961),(1416,983064),(1418,17114833116),(1422,17114833132),(1423,1253472),(1424,1843353),(1425,1855549574849921128),(1426,2548021),(1427,72846082666534654052663312),(1428,9076883578784056991945),(1429,631405037375556232685008658455),(1432,138553766912117),(1433,135802035544212),(1437,11363739315200122454036),(1438,139104396026076),(1439,16980476083),(1441,117110337872019),(1442,1085473625820561577),(1444,9408695262688423854230),(1450,3416373),(1452,140204712829085),(1455,140204444549304),(1457,72846340790327503502999688),(1459,3383655),(1463,8560158544446727987336),(1466,703187724824897537175839735820),(1469,869295894964707481),(1470,16712073429),(1471,116561118470241),(1472,8560320698775009566884),(1474,9408965512754617892927),(1475,11363716799950899028004),(1478,11437512784544503603238),(1481,9408965508355497320620),(1489,11437512780696078565398),(1490,76171219038349435975893196),(1491,140204578291884),(1495,17047691390),(1496,9408924972109151125670),(1497,990878240020201493),(1498,16711868616),(1502,631416521838774196876183052438),(1503,10330613552982870114321),(1507,139652204601409),(1511,1148555360108077278),(1515,1148550411231813822),(1522,1126004372998119578),(1524,1148557009711120574),(1527,136903493484630),(1536,1085498367650930864),(1537,140204713058533),(1542,1121523316177813670),(1551,1013416031379914909),(1555,139651399524473),(1562,9224227823600260079773),(1565,1148550410023714975),(1567,1035937873579024425),(1568,138552693170293),(1571,101167217803285),(1578,9150620954448621805607),(1580,1148555358832615596),(1583,1148524019664027807),(1584,1148555360443285615),(1587,1148557009375518910),(1588,1148550411634647238),(1593,93696104730988573517668377),(1594,954848893111279751),(1597,138551887863873),(1598,9408947495606255337644),(1599,9297978755151536250903),(1600,1085473625417818272),(1614,9408663734191759081622),(1615,136353804632183),(1616,11363757332347545362452),(1619,1148557007630352543),(1620,1148557008100319422),(1623,869299739899117598),(1624,9408852908468268695711),(1626,9335137994714801275044),(1628,1148557007630377119),(1629,8892393620597372362921),(1632,1693419987324559413),(1633,1022438075987951764),(1634,9408852908469007302810),(1635,9408979024651333779576),(1641,1693419988264484917),(1647,106114683756577),(1650,140204713058477),(1651,299617157098853675141968347156),(1652,869294244891926676),(1653,136900472651816),(1655,1148524019664019613),(1661,1008926177124515936),(1666,1639378441399271473),(1670,767599900499239686596781842456),(1671,77077913330979720920457388),(1672,11363649242107862130708),(1675,954848886466486293),(1676,8744747577974843482260),(1677,1085493418036633764),(1678,11437373172956055117849),(1685,1148555360108077246),(1689,1148550411634647206),(1690,1148555358832697527),(1691,9076870068535266394247),(1692,108203214755541699464142895),(1693,76167972019532010070442038),(1694,11474397260544529956884),(1695,11437445230550093045801),(1696,8892393620597372477639),(1700,1112518865903722692),(1701,1085497268072390852),(1703,14905446628856175190060),(1707,1148524019999645856),(1708,869283245211238428),(1710,1085493417432424617),(1711,1148550411030290604),(1715,107598678076772488547999780),(1716,140200551743647),(1717,107598678058758090038738980),(1721,10330568523584068886553),(1722,8449514115399096279176),(1726,77078245480481431196590214),(1738,16644841592),(1741,9408956492908697215096),(1744,1013416031379914911),(1745,77078171670992086292332664),(1747,74960153085638142573183096),(1751,8265145769249046364316),(1755,8560226109437797523465),(1760,315820256148460409418912161107197832716433),(1768,10330613552982870097937),(1773,4706083592785844875715963922743428),(1775,1391626030229389320),(1777,1148557009375518913),(1780,9408979024653212639352),(1787,8744301683124866555945),(1794,119860593524936),(1797,869299193969508521),(1805,139104395952302),(1811,8892393620597372199077),(1828,8486511172590022500448),(1834,1022421581367271574),(1835,8486529178192438960152),(1836,1035937873579024485),(1837,1035953272043544681),(1838,124809201172684),(1841,9150233644879728287753),(1842,136903493484640),(1843,16711745632),(1847,1085473625820438681),(1852,16643981408),(1865,11363649242107862032389)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728368 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18207bc54917dd 0x377c688412b8002 0x1e743cd8a0c8523 0x180c34580188537) (w 0xcec42d82430c0a 0x18c56d88af0f62 0xa44417883300ba 0xbec19684031a22)) (q (w 0x207a00cc1eb0e36 0x21c584405d8b02 0x181c3468d4f0487 0x8a442d805d0832) (w 0x43419d87bf0f62 0x2b6c45788f31a3a 0x1d2c41788330f8e 0x1c6c17d832d0806))) (q (q (w 0x29a42a78a6303d6 0x6406d86f30a92 0x1ccc08386f709f2 0x50c09584ab00c2) (w 0x90a00cc0fb000a 0x1d2c00c83170742 0x4ac255871b05f6 0x660a1800503d6)) (q (w 0x16cc5d7857f14d9 0x1417d85730b56 0x41c2a7854914c6 0x640a180fb00c2) (w 0x149425a852280bb 0x8a40bd882f10fe 0xa42086c2130e66 0x90a0bdc0db00c6)))) (q (q (q (w 0x5ec08683a30376 0x29a4083801900ba 0x18743a5806114c6 0x153c07d814305f6) (w 0x4ac255871b0a92 0x1e741214019800a 0x17c53189b302ee 0x15242a7874b0032)) (q (w 0x5da00cc12b0956 0x153c53189b30f36 0x298409584ab0a92 0x25d202ec53d0a92) (w 0x6ac58480b3098a 0x4cc51b890d033e 0xcec42087ef0156 0x1ee41ed820f009a))) (q (q (w 0x115c228845b181a 0xbec19687370e96 0x17411d8659000a 0x3ec02f81070e66) (w 0x254c2a78a630286 0x642a48a650bf2 0x1fbc2f58132821b 0xc6c4178835085a)) (q (w 0x1cdc08682e703c6 0x12ac38d865905f6 0x17c08380050256 0x153c531814301f6) (w 0x642a48a650bf2 0x6f435f8bbc821b 0xcdc4ba85ab175e 0x17c0838ad70a42))))) (q (q (q (q (w 0x21e44a9814301f6 0x1524532854f14c6 0x8bc19d417b8032 0x1c6c17d88430f8e) (w 0x35a45d3820a837b 0x16ac5d78ae30d7e 0x148419b817b12ea 0x4a43dc842f15ae)) (q (w 0x1cdc1048009000e 0x1964188812d065a 0x298c43c823b0a7a 0x6453285f90a9e) (w 0x36c0f181bd110e 0x1524534810d01a6 0x17402f8733020e 0x1407d812b0956))) (q (q (w 0x70c0bf41298286 0x1d8c00680c9061e 0x106c22885670f72 0xa8c5d788670fea) (w 0xac094879b0506 0x1964188832d0e6e 0x8ec09584ab0a7a 0x17e44a9814300ba)) (q (w 0x1524532854f14c6 0x1408680cf0032 0x8b412c80ae8057 0x24345d7827102fa) (w 0x21043f780ab0f36 0x1ee4107804d0676 0x115c228845b181a 0xac17382610c2a)))) (q (q (q (w 0x41c5318a650bf2 0x17411d805f0e66 0xbec188832d0e6e 0x196407d8143000a) (w 0x4ac25585490a9e 0xcc53140198032 0x1fbc06c85490a9e 0xbec00c819b106a)) (q (w 0x50c002812b0956 0x152429e8a6101f6 0xae0438a068033 0xce07b80191495) (w 0x13609988311941 0x17606c8ddf0335 0x17e06c83a90131 0x25d41d481a10099))) (q (q (w 0x266188823312a6 0x2b43ce80190055 0x5dc73340ad975e 0x21c52c842906f2) (w 0x6401980ad0efe 0x3ec09680050622 0xd8a002c143065a 0xdac1b1401986de)) (q (w 0x2b601d89c08067 0x270c4da87a50909 0x14c44d840c9815a 0xd8a064c9b30192) (w 0x182467740f78f76 0x4a63938250821b 0x1b7a0a1c5431365 0x311c1b141778d2a)))))) (q (q (q (q (q (w 0x50e0a189b082f7 0x5a2064c0c9136e 0xd8a0becc73164a 0x3244d640ed81da) (w 0x3260a189b70f56 0x3244e1800119d5 0x5fc3d489c482ff 0x3244e180ad135a)) (q (w 0xd8a056c143136e 0xf8427a40c98612 0x5fe1b483628287 0xd8a0dec1f706c5) (w 0xc941b141c38646 0x39e073836283ef 0xd8a105c32906c5 0xc4407842138656))) (q (q (w 0x3be077836281e3 0xd8a114c32106c5 0x7f41b1422d86ce 0x8be1ab836283fb) (w 0xd8a119c30506c5 0x7fc1b14243860e 0x80e101836283ff 0xdf2103c20706c5)) (q (w 0xc441bd42518622 0x826188820884b3 0xd8a130cb6f06c5 0xc44205417182e2) (w 0xa464b3836284e3 0xd8a14fc35906c5 0x29141b140b18162 0xaa66878362854f)))) (q (q (q (w 0xd8a15ccd7506c5 0x355c1b142c1948e 0xb2e59983628593 0xd8a169c42306c5) (w 0xc4404b41a5834a 0xb5e6748362812f 0xd8a16cc39d06c5 0x2d0c1b142db8722)) (q (w 0xb861cc836285bb 0x772066c0cd06c5 0xc4421941dd8622 0xc6018836285cb) (w 0x1152173c35b06c5 0x31c1b142eb8622 0x1060208362818f 0xd8a072c0e506c5))) (q (q (w 0x4541b1407380e6 0x8e0118362822b 0x29fa0c8c19106c5 0x1e9c50442f1848a) (w 0x7a606d81e88607 0x1cc410a85870525 0x1d941218710860b 0x9d639f8274860f)) (q (w 0xc262b5849b1321 0x4186c7a91589 0xc460008ac4861f 0xc5e4ff87991401) (w 0x143a147c295051d 0x17443c641cf839e 0x60214ac73f0ec6 0x184a0b0c28302c2))))) (q (q (q (q (w 0xa0e20d86930cc2 0xad218fc2e307f1 0xace39382b3056e 0x72e1af8e6f0395) (w 0x180c59d81191ad5 0x4662fb86430e2a 0x282c122803b14fd 0x21c17842b794fa)) (q (w 0x1864152803485e3 0x1e945464035840a 0xc8e3cd8ac68643 0xf92192c7a71419) (w 0x25c1a643278f3e 0x152c1ae882d0706 0xbcc20f8d5d0cc2 0xcae3cc8a928653))) (q (q (w 0xcbe23a8405089d 0x9c420884df01c1 0x198420f850102de 0xcc63d289fe81c3) (w 0x2a42199c7a5127d 0x1e7c1ef43378656 0x9fc4f74337866e 0x2b3c3c9427f867a)) (q (w 0xaf43d483e51432 0x2b145478a7f0687 0x392438982628693 0x2a444ab8911136e) (w 0x1e94011847084c7 0x27fc3a084f48047 0x5e41c78985195e 0x245c0ec8aab00ca)))) (q (q (q (w 0x11c4011893f1186 0x2b419b879f0f4a 0x245a0bcc237048a 0x5e419981b90f4a) (w 0x137c2a185310a96 0x9120bcc4ef09ca 0x14c40bc81d98002 0xd36634832682f3)) (q (w 0xd320bcc45302f2 0x1b2c6a4434d88a6 0x2d121a8c79305a2 0x140c49f4355959e) (w 0x24bc0dc890e86af 0x1fa21acc3570002 0x4a444c835b8212 0x41c0748985019e))) (q (q (w 0x27fc2d5856b0ba6 0x2b3c1ae871706a2 0x24fc4618aab0572 0x1eac0008ac91436) (w 0x139433082450f3e 0x5e46ae845d09be 0x1e941ac834d083e 0xd362a5853109de)) (q (w 0x150c19b835508e1 0xd3420f81791aba 0x5ba0bcc53103b2 0x255a1a6c50109fe) (w 0x33c06c80e90b22 0x27c21aac54b1262 0x339c3f480d50212 0x25e40d381010266))))))) (q (q (q (q (q (q (w 0xd541a885ab068a 0x283454382b9159e 0x357419b87a718d2 0x11742298661083e) (w 0x244467d854b1262 0x1c4c53a872509de 0x5e429881111522 0x150c27284df069a)) (q (w 0x52c0d3897881ab 0x2a4438982630352 0x392448889b700ca 0x255c08382aa8353) (w 0x3a4046859113e2 0x1fc40d480cf06aa 0x2834543836511ce 0x114c19b87a718d2))) (q (q (w 0x1c4c53a872519f6 0x19429881111522 0x24c42778911136e 0x139426f834d02f2) (w 0x35606a854b0a86 0x24a0bcc1070099 0x316423785ab1656 0xd1c0bc89f106ba)) (q (w 0x25e2049ca0d0516 0x6b40d089111b82 0x24c41d48093033e 0x12a42988a750a96) (w 0x1b7435c828b068e 0x107c6ae866105e6 0x4a2049c543141a 0x67c44c85ab06b6)))) (q (q (q (w 0x9fc1fe89f10af6 0x52c0c5815912f2 0xd5404989570b22 0x2a1c35c828b068e) (w 0xbcc56784a90dba 0xcdc3d38763141a 0x152c49880d50cc2 0x444548871314ea)) (q (w 0x107c6ae85430a62 0xbcc0a283368127 0x2a4433087a7141a 0x52e2a185310222) (w 0x1e9c0a282d51419 0x44454886610d6e 0xd3a0acc5430a62 0x32ec506418b85e6))) (q (q (w 0x52c67d86930f4e 0x2a4406a86610126 0x24e2a185310222 0xa0c23d80e103fd) (w 0x24c38684ff1702 0x2e4c19540938cc2 0x1324543838f13e2 0xd42308b29098e)) (q (w 0x9c4175828302de 0x1c3428084ff0a1a 0x198420f87030e12 0x4445488a7501aa) (w 0x24c404989b70a62 0x27c201ac54b0a86 0x2a1c549838f1abe 0x1184263843b0f32))))) (q (q (q (q (w 0x107c34a8209004e 0x24c4db80d50cc2 0x444548854b1262 0x52e2a1853114ea) (w 0x107c0138d4108c1 0xbb436f416f8cc2 0x19840a5816f0412 0x24c3d38a0d01aa)) (q (w 0x150c29881111522 0x255c0ef88e68297 0x77454385a106ca 0x1c4c06a841f080a) (w 0x26dc29881111522 0x152c2a189310126 0x824176817682df 0x255c2c880e901d6))) (q (q (w 0xd9447387c707ce 0x1c4c06a8661150e 0x24c3d38a0d136e 0x2a4401a854b1262) (w 0x5bc67d85310222 0x5de0a5854303c6 0x15bc3cc8bcf1525 0x82401780e90ad6)) (q (w 0x5bc67d8177050e 0x44454881e30296 0xd42a180930a62 0x5be2d582d08297) (w 0x2cc230804f1af9 0x28340cf805905ee 0x4044df8ce7026a 0x2a443898a750e4a)))) (q (q (q (w 0x13d44bc41778222 0x1c940d483d902ee 0x239c3f88e4914ea 0x1c4c4db8a8706ca) (w 0xd5419b81111522 0x1c1c2d3803501aa 0x107c30d86951702 0x29d41c789f10cc2)) (q (w 0x26dc0a58599150e 0x4442a589310126 0xd4a01ac5430a62 0x5de2308047008a) (w 0x150c29881110189 0x1adc1ec878e818b 0xd467d80c51526 0x1c1c34a838f13e2))) (q (q (w 0x346c5c0861b150e 0x107c0a585a70b32 0x26dc2988a750cc2 0x152c2a189310126) (w 0x1d8c1418cfa806b 0x14c13c40c58e0e 0x2a44046832480a7 0xd42a185310222)) (q (w 0x16ac5c283348297 0x5ac14488430d4e 0xd9410a88e711b6 0x41c4db8a871c92) (w 0x103c06487108343 0x15463482d3069a 0x3140d085f9080a 0x19840a589f102b2)))))) (q (q (q (q (q (w 0x1c4c53a854b1262 0x150c29881111522 0x186a01ac0350126 0x4ea062c6950406) (w 0x41c10a84bf1b6e 0x78c4f88a871c92 0xd42d387410e7a 0x2a443898a7501aa)) (q (w 0x24c4db85310222 0x19842a585431262 0x444548832b083e 0x330a01ac5430a62) (w 0x1e7c01a409381da 0x24fc1c78aaa8193 0x2b43d28023029e 0xd4330854b0002))) (q (q (w 0x5b2011c531048a 0x14c4122413b8e02 0x1c1c380878e8297 0x2b3c238414f8d6e) (w 0x107c0118d5d02b3 0x53c0a58001006a 0x5660008158829f 0x1e4435c85770261)) (q (w 0x1c3c00084710f1e 0xd40118d5d02b2 0x397420f87010e0e 0x53e0a58d1b029e) (w 0x53c3058cbb08e1 0x8c01a80d50cc2 0x150c19b814b0002 0x3820a7c14b0002)))) (q (q (q (w 0x1c1409840e189fe 0x2b3c2b5857118fa 0x1d342f581088263 0x2d543f788dd0266) (w 0x33c59d882f106a 0x230c35c813101d2 0x12a40a286dd1556 0x41c3d2847105e6)) (q (w 0x3574393803501aa 0x78c0a58001083e 0x38438b80c907ca 0x11ec3308b8103fe) (w 0xccc0a782830046 0xd42a5814b0002 0x15c45f284b88047 0x3261ec87630ad6))) (q (q (w 0x230a098c543066d 0x5143d289ff0192 0xd433081310316 0xbcc20f8d5d0046) (w 0x52c3488cba8297 0x7620a5c0d50cc2 0x52c0a7c4710a62 0x1adc72e414b806a)) (q (w 0xcdc1ec80c90f1e 0x186c34a83310e0e 0x169c68d8cb51702 0xd42a18661083e) (w 0x131c6af41598046 0xcbc09880c90016 0x824003802708c2 0x3542988661083e))))) (q (q (q (q (w 0x389a098c14b02b2 0x35433081310d2a 0x191c0f0413182b2 0x29e414c8955099a) (w 0x21412a8d4b136a 0x1a440008c030b46 0x14c42a5841f0262 0x2160ac81e30296)) (q (w 0x4c64f780010661 0x8c01a8531010a 0xd43cf8a00810b 0x234156414b8046) (w 0x21401a85490296 0xd404684708297 0x2160a58c03010a 0xa0c1ca815b0b51))) (q (q (w 0x1bfc380828b0582 0x150c16882a915fa 0x56620f8661018a 0x8c0428c030661) (w 0xfe2042c14b006a 0x4c20a5c2290d9a 0x8e01180350a62 0x230a098c7a50069)) (q (w 0x300c0988c3b09ea 0x4c601183e10e82 0x174c2bd815b0971 0x2fc0a0415b8ec6) (w 0xa0c68d81dd025e 0x21406a841f0262 0x4ea097c02307c2 0x2c098c0890d6e)))) (q (q (q (w 0x166468d8b8108c2 0x4bc003802f004a 0x14c4330841f02b6 0xf84286808501aa) (w 0x389c30d412f8046 0x354330841f0d2a 0x5da097c12f0277 0x13c230405380a6)) (q (w 0xb7c110806d059a 0x2e0414582090d72 0x107c029870f0616 0xf643a080d50cc2) (w 0xd4a0a0c0230276 0x97412984610182 0x198420f820908fe 0x4ec1ec874101aa))) (q (q (w 0x4bc0a082f50046 0x113a060c54b0a62 0x1f4411a41318262 0xd4c098846104ae) (w 0x2e04383870f1caa 0x107c0a082f50182 0x35429886610a96 0x4ec1ec812f0e82)) (q (w 0x4c423040c18046 0x1c01780251702 0x14c4330841f0182 0x8c09d83d901aa) (w 0x3042fc80ca8183 0x143401186610276 0xcda060c035064e 0x118404484c91726)))))))) (q (q (q (q (q (q (q (w 0x1a545948007004e 0x1c241a680e10d22 0x2e0430982830e06 0x107c0608cc301d2) (w 0x3542a185310cc2 0x53a042c023010a 0xd40118085011a 0xf6441682ac8047)) (q (w 0x3142a18a8f00a6 0x1524011841f0b4e 0xd63308b810e1e 0x2b3c042c2bd158d) (w 0x150c54787a91432 0x29fc20f8661018a 0x30601185310a92 0xa22065c06d0571))) (q (q (w 0x96c3f48ac702de 0x72424340d58156 0x118402780af0166 0x35448a82f700d6) (w 0x2c4406589c3042a 0x14c453f8543151e 0x107c30d85a7018a 0x1c2cc8aa90cc2)) (q (w 0x6bc011854913fa 0x8c2a18a8f006a 0x6bc54740358a92 0x1ae2a185490046) (w 0x39452080ef0415 0x1c3c2a48023006a 0x21201ac6611702 0x29fc2d380c10f1e)))) (q (q (q (w 0x186c36587070a62 0x150c2a48023151e 0x107c3308b81006a 0x14c415e8a7e806b) (w 0x8c2a48543151e 0x24e2c880928167 0x75450c82291055 0xc246cd830f1986)) (q (w 0x2cc56380931abe 0x3142a18a8f0a96 0x29fc01a841f0cc2 0x137c27284ef0a62) (w 0x24e2a48023091a 0x1fc40b881b71611 0x17b416d88a90bba 0x16141a485ab0aea))) (q (q (w 0x1dac06780ed12c2 0x2c4448a81b91386 0xc241a140b3951e 0x1b5436580b301d2) (w 0x12341a680930c26 0x135427784e509be 0x8c53f8543151e 0x198406285310a92)) (q (w 0x24e01a81ff083e 0x150c2a480230461 0x109416a86dc8167 0x66415e8ac70e82) (w 0x19840598a19019a 0xd40ff8543151e 0x8c53f80310466 0xc604985490a62))))) (q (q (q (q (w 0x1e6c5638acf035d 0x184c0a580e88127 0xb4438087030f26 0x16cc4c18ac702b2) (w 0x24c3b585ab0b6a 0x107c33080c5006a 0x150c547853114fe 0x2ba060c5490046)) (q (w 0x514227804f090e 0xbdc23087e30dbe 0x2ac09b891500b2 0x2aa2065ca7f020e) (w 0xa2410782151a66 0xaf456380cb0fd2 0x29fc33081630362 0xa246348c548197))) (q (q (w 0x2efc56887e9085e 0x2b1c48a81b900ca 0x33608382bd094e 0x286406080cb12c2) (w 0x24c58882070166 0x27f401a81ff1386 0x107c33080c50062 0x150c547853114fe)) (q (w 0x6ba049c5490046 0x6e426a85ed0182 0x24545df87f11152 0x7fc4e1809309de) (w 0xc44fe8107006a 0x1524547853114fe 0xc60118b110a86 0x161407480ed12c1)))) (q (q (q (w 0x137c1a680310afa 0x8c547809309ca 0x29fc18885430a92 0xc629885490046) (w 0x8c01ac00114fd 0x368a049c5310a92 0x2b3c168878f0ad6 0x1a543d48a19010a)) (q (w 0x346c5c0861b0e0e 0x2a3c330841f0b4e 0x2b142988a7f0a86 0x2ce2a480230126) (w 0x25841d7805f13f9 0xc242c887911a6a 0x5143808707091a 0x1a5414e86130dbe))) (q (q (w 0x2cc042871b083e 0x29fc0188093158a 0x2c442a18a8f0a62 0x17e33085490046) (w 0x6c41d480d902f1 0x3244b089fd0183 0x26a062cac50b22 0xd3c4e182f71cc6)) (q (w 0x6c41d480d90316 0x2b1454789610b52 0x270c06689fc8193 0x1e4c17987410b56) (w 0x264435b814505aa 0x2b3c06280c90b42 0x2c44330808500be 0x14c453f8543151e)))))) (q (q (q (q (q (w 0x152401180930062 0x2b140d780b303c6 0x8c2a18a8f0126 0xa0c1a6405f8a92) (w 0x17c20f80e91986 0x29fc03583108127 0x1ae29885490046 0x4ca059c82d1c15)) (q (w 0x2b6c3f78d1d19be 0xbec18d882f106a 0x1c6c05989fd020e 0xd3c07080e9019e) (w 0x78c2988a7f1622 0x8c02f8b3d158a 0x107c6ae80310a92 0x2ce03582f30402))) (q (q (w 0x260c2da810115d9 0x21fc18d83fd037e 0x37443f587e916aa 0x31602984ef122a) (w 0x94406283cf0449 0xf3c04240c59386 0xbec69e8d3e8193 0x1c6c1d780c913fa)) (q (w 0x290406283f88193 0x1c0414e871b087a 0x32434a86130e1e 0x33c10482871552) (w 0x2cc4e1827101d2 0x17c59e8ac50a96 0x78c035841f0cc2 0x2a3c2988a7f0062)))) (q (q (q (w 0x15240118b110a86 0x5e41a989fc818b 0x25c0d883a9046a 0x324062896105ca) (w 0x2aa430987010e1e 0xa041438695019e 0x2c44138820901d2 0x14c453f8543151e)) (q (w 0x1ac59e8ac503c6 0x152c20f866100be 0x152405989c30062 0xb4404240978046) (w 0x137c59484610112 0x3a466180930e06 0x1c0178205004e 0x198420f806b012e))) (q (q (w 0x8c53f8543151e 0x9e02f85310a92 0x1b34029825107f1 0x1fa017c78f0d96) (w 0x258427782f7087a 0x6ac0d889151306 0x8c5478b110372 0x14e02f85430a92)) (q (w 0x1e3c64e86b909ed 0x5e456389fd159e 0x2fc4b083a90f36 0x2b1a03fc0cf01c6) (w 0x943cd84611afa 0xba012c2e501e2 0x3ac5208085159e 0x9653f807f004a))))) (q (q (q (q (w 0xaf45638acf0f1d 0x2c4402980250d96 0x14c453f8543151e 0x32d456285990b4e) (w 0x186c34a870f0e0e 0x19840138b811986 0xc42a5805f083e 0x2a3c0d780230a92)) (q (w 0x8c65a8ac50a86 0x9620f80270a92 0xd2c1c1843d1b4d 0x1524416835d0652) (w 0x1c3c2d380310046 0x1a5402f8b811986 0x198420f80270c36 0x1f22017c02505e6))) (q (q (w 0x24241348133041e 0xea44b0843d01d6 0x27f408382fb02f2 0x2c4403582f3005e) (w 0x29fc2cc898f0062 0x8c65a8ac50a62 0x2e0466180cf0a92 0x17c20f8661004e)) (q (w 0x2862012c0250476 0x2a3c01281bb00a6 0x15242a180231622 0x101a013cabf004b) (w 0xfc577402f8b7a 0x1f3c03e4031971a 0x14e2a18a6e807f 0x17e29b8021010e)))) (q (q (q (w 0x2b2035c52f01f2 0x17c525407d86e6 0x1f04236405f80d6 0x1fe1db8af080d7) (w 0x187472b80231255 0xdcc5b14023925a 0x24e1818a708113 0x18e06d80630135)) (q (w 0x64204bc53505e1 0x9bc05640b390de 0x14ec04b8a62817f 0x3163d2809785e2) (w 0x25c17885350759 0x2cc09f80288193 0x1ef40e38daf0946 0x1cfc4378b150eba))) (q (q (w 0x3141a085350192 0x25c2f282f102fe 0x175c2e8815c8053 0xbc429a8a6e812f) (w 0x9c53740298052 0x160c19f40c594b6 0xbc42a080288193 0x2a3c56382bd0053)) (q (w 0xa400083410496 0x7042878abe8197 0x1c2c0fb40cb8196 0x35608b8a62819b) (w 0xfe2070c17f03ed 0x38e567828b057e 0x38c10181bd0ce5 0x5fc002829f0aaa))))))) (q (q (q (q (q (q (w 0xb6453740e98486 0xa4a075c17f04ca 0x1ac455482150192 0x152c27940c98d4e) (w 0x1e3436d87550982 0x2b453780c901e3 0xa8c0de83af153a 0x42c07183f90406)) (q (w 0x327c4fe81cf0c12 0x14640658983157e 0x5fc06682cb0052 0x90c17c82d70162) (w 0x3a2064c0eb0466 0xb2c07580c90076 0x32616b817f019a 0x32e4f88305150d))) (q (q (w 0x45a074c7a51509 0x3240bf82cb10de 0xbe435386b10196 0x3a430483f9075e) (w 0x38c10181bd015a 0x21bc1a080cd0486 0x384119817f0596 0x3c416b80b10192)) (q (w 0x70407182a301aa 0x21bc28781cf0c12 0x33416580290a32 0x90c16b80b102fe) (w 0xd02065c0c901c2 0xb2c07140d58642 0x384121817f019a 0x80c05980d4819b)))) (q (q (q (w 0x2c40bf82cb019a 0x2c606580c905ae 0x2a3a059cb2101b9 0x2c41f2879b0f32) (w 0x2c400083408163 0xee059803b0052 0x7441bf824303ed 0xee0bf82d70076)) (q (w 0x2c2c18e844914c5 0x2c8401d80e70052 0xee34a86da8053 0x2b2058cc2714b9) (w 0x163c00740b384d6 0x126c36d40c98b3e 0xb0c3838bce8197 0x195c24e8cfb0baa))) (q (q (w 0xa544048a3d0952 0x154c31f40cd8d62 0xf4c1e787070a5a 0x11140818bcf15d2) (w 0x35639e86b10baa 0x35467d8463149d 0x33635880cd052a 0x24c402c819f031d)) (q (w 0xebc01482610592 0x3561e789f1159e 0x69c1508bb312ad 0x2a4453a872502fa) (w 0x1d404440dd8222 0x2ec410780dd1262 0x21044428521085e 0x60c05680d515de))))) (q (q (q (q (w 0x25e408583af0e4a 0x4e41e789f114ea 0x1b6415185fd0222 0x145478acf0d62) (w 0x19543f184ef1222 0x3341ea87f30b56 0x33ec3b18bcf0aee 0x293c2318809005a)) (q (w 0x2a141d8821080eb 0x1d61e983cf00ea 0x30043f184c319f5 0x1d43c787631012) (w 0x20da03ac6b10e7a 0x195452740898216 0x3cc088407580ea 0x35656783fc819b))) (q (q (w 0x17ec1a680490515 0x12663386970d72 0x1cc464f800514f1 0xdb44674005865a) (w 0x71465840dd8002 0x234c06c812881c3 0x12418387150c86 0x300c58e828b111e)) (q (w 0x1cfc4b887d117d2 0x290400088cf1972 0x4c56781b1010e 0x1d745ac88d50ac2) (w 0x11f420884131bc6 0x22f402f88d9119a 0x17c3cf88d88027 0x4e00988c7117a)))) (q (q (q (w 0x11f400980871321 0x22f2009c4770906 0x11f400988d701ba 0x2902009c4770906) (w 0x445e40498f56 0x2364299804880bf 0x233c00988a70a5e 0x11dc2418a3b00be)) (q (w 0x19b4056401388fa 0x1639980048093 0xaf202fc0291561 0x1d040a140dd8f3e) (w 0x39e3938aee81c7 0xc7a074c7271745 0x1c9c01840eb87a6 0x3c639382b48063))) (q (q (w 0x2692050c3d70141 0x1cbc01740f98e4e 0x42e33580ac805f 0x2b208bc2e90159) (w 0x6f4056412f83f2 0x4e617980ac8263 0x2b209dc6630159 0xd74056413f8cae)) (q (w 0x50e11680ac8283 0x2b2034c0690159 0x7f4056406d80da 0x53e11780ac8297) (w 0x2b20acc2230159 0x7ec056415b8456 0x1c603880ac82bb 0x2b20b1c25d0159)))))) (q (q (q (q (q (w 0x64056416d844e 0x5be13380ac8033 0x2b20b8c26d0159 0x8ec11a40ad84d2) (w 0x5f611d825082ef 0x4a0bfc13902e1 0xf3c0e5418b8f4a 0x68603e8b7a8323)) (q (w 0x224a0c5c18b11b1 0x62e0c581a98a86 0x229c0c580871481 0x6a446c80130f52) (w 0x40c1bb40139136 0x6c19a418b87aa 0x8541498a390037 0x8459841a9820e))) (q (q (w 0x50c02040218e9a 0x1d34037827c835f 0x6de3918b31153e 0x7ac09c8049017d) (w 0x29c40128a9f0082 0x83c044404183c6 0x1240a080ad13fe 0x6644ff41bb8272)) (q (w 0x1040dd81a903d6 0x218c238809f03c6 0x5408281670f82 0x16d40c38ce700b2) (w 0x2a7c0808a430356 0x237445688e71086 0x1d3446d8b6710fe 0x94598861d077a)))) (q (q (q (w 0x1cbc28c8a7114ba 0x4d400b831a802b 0x574056401781b6 0x5040bf4041822e) (w 0x4d61518a34813f 0x1b7a0bfc14307f1 0x139c34981390276 0x192413d806a8377)) (q (w 0x34c17f831a80d7 0x2a3403a8a0c837b 0x318413e41c18f4e 0x220455a820f0e16) (w 0x17820e3c3cf0e82 0x1b6a0adc44302b6 0x454841cb8d36 0x2fc50180b2839f))) (q (q (w 0x76608b80be8167 0x9ca0eec81914ad 0x42c5af41df8e82 0x1a340f786028217) (w 0xc4c3b841e18e36 0x1b9445688ef0c06 0x293a0fbc6f70de6 0x1f5c54681f9804a)) (q (w 0x2a4419b81c114c6 0x3cc12241c18002 0x293a079ca4f0382 0x14c452740cd819a) (w 0x7e454241c194c6 0xbe45a4814103d6 0x7e61e78319062a 0x1241d382770159))))) (q (q (q (q (w 0x293c06980590006 0x2a2c0948187076e 0x83c15883fd033e 0x3a400b83af0272) (w 0x2a245158aef0482 0x1fc442187230e26 0x239c3e3819b12ae 0x119a00bc2fb1982)) (q (w 0x5ec094419b8e7e 0x2b3c0cf89790262 0x50c0bf882b07aa 0x4a601489310272) (w 0x8cc17081150695 0x5da08ac3cf0332 0xbb40ef83d100a2 0xfe407581390c12))) (q (q (w 0x129c4884051879e 0x3640fc8a6281d7 0x239c3e387130752 0x1d4543872319a6) (w 0x524050810c82f7 0x61c08089791ab2 0x255c253891100ca 0x2a1c391871302f6)) (q (w 0x2c7c4988115079e 0x1d43a080510282 0x25e461a895682f7 0x2e9c18581a7035a) (w 0xb8c30482ed1222 0xf3c0cf83fd05ee 0x255c03280ea83bf 0x5ec07a8157030e)))) (q (q (q (w 0x454028814103be 0x1c8c38983cf0e82 0x2c7c4988075150e 0x210c00d883681d7) (w 0x239c46d8215021e 0x41c00b874d0252 0x1c8c38980eb13e2 0x2c7c4988075150e)) (q (w 0x2a3454881c114ea 0x5e066833701e6 0x298c15d80911629 0x1e845498a910222) (w 0x2a3400b8a0d0f4e 0x6e2c78a08802f 0x61403ac7d31411 0x24658a82bb0036))) (q (q (w 0x14200dc01b1629 0x43c4f640cd8282 0x189c65440eb94ce 0x1ef400880f38ba2) (w 0x24615d80130122 0x4e403e812f017d 0x1c4093838b0962 0x236c66086410c7a)) (q (w 0x32a41d780e715b6 0x44629580f50012 0x6d41ca813d14d5 0x1d742d28b3f012e) (w 0x1f4c50486971952 0x329c2e881230016 0x210c19c83af1952 0x44472d874d11ce))))))))) (q (q (q (q (q (q (q (q (w 0x1c9c38b80090576 0x9143d580f505f6 0x1ef400540098002 0x44615d85d1012f) (w 0x12c408ac12f0159 0x396c093813900e2 0x452091c6410c7a 0x1c402484b10272)) (q (w 0x4640f180b2822b 0x283c508892704b2 0x1f1c4568031022a 0x1d3447388dd1086) (w 0x1c5c3a5804900e2 0x157a018c1230e4e 0x3c2038c44d04ea 0x1c429880310366))) (q (q (w 0x32a41d781e50246 0x300c15d874b0222 0x11342bc80968063 0x24018853f0576) (w 0x412280911806 0x27b2004c0170f56 0x163c4f640318fa6 0x2c2e884b1133e)) (q (w 0xaec00489e50062 0x1eac00082450122 0x34d400d4009802e 0x2404b875d0ba2) (w 0x412280910576 0xa9a004c0170f56 0x2c2e880c30962 0x2425d8ce50f7a)))) (q (q (q (w 0x300c15d873f0bf6 0x1eac00082450122 0x32c3be4009802e 0x2c34b80751012) (w 0x24400486b1052a 0x1eac00082450576 0x3cc0074009802e 0x91400482bb0f7a)) (q (w 0x32458a401b8002 0x2400d8a090576 0x5c3d58001048a 0x6e0988ace8013) (w 0x12c402286951bb5 0x110400785d10af2 0x1b2c364800d000e 0x118c14a800e8063))) (q (q (w 0x37dc36d40458d62 0x13940248aab153e 0x3c6008045069e 0x46449f4045852a) (w 0x2b40b881e300fa 0xadc06b88ca80e3 0xacc25b80450d5e 0x6dc07480a30d4e)) (q (w 0x2d9c7498071041e 0x236c42187c7115a 0xbec66088e711ba 0x51403680371486) (w 0x2a7c32181390092 0x1240b6809e808b 0x83c24a407580da 0x24fc6778071130a))))) (q (q (q (q (w 0x68442187c7115a 0x33044b188e711ba 0x4e401b8643008a 0x1c9c54f806d0092) (w 0x11603a89ff05f6 0x1c602486b102b5 0x2aac0228531035d 0x2fa022c02500e2)) (q (w 0x564023828b0262 0x1c62da8088808f 0x9d40af804f0339 0x66c27a811d0eca) (w 0x2614248856507aa 0x2972027c73f001a 0x1eac2388a71008a 0xada022c7a50f3e))) (q (q (w 0x261472e85d1029a 0xebc1ea85ab0982 0x1c1c4ff878f179e 0x1f8c69b81a31802) (w 0x2a7c404873d0d62 0x31fc0c1405580aa 0x1d61d783cf13fe 0x15602a865514b9)) (q (w 0x210c5b381a90129 0x1f631588e711b6 0x8f43d882fd03d1 0x1ac6828d391176) (w 0x71c49f8091837a 0x236c40b87c716ce 0xd94436848911ce 0x46c0f5851f001e)))) (q (q (q (w 0x1f44ff82e101c6 0x1c8c01b8a430e2a 0x9452e40978c8e 0x25c051ca9f013f) (w 0x26140278149056e 0x29c423887ab0f3e 0x29c2027c0450f4a 0x14d449f40978146)) (q (w 0x1ac4628d048167 0x124c05481bd0f82 0x21b43f888170f8e 0x147c1b281eb11ce) (w 0x146405981ed0356 0x17f453880371486 0x1bc01040378e2a 0x22c4ff8d3b038e))) (q (q (w 0xdc15b801500fa 0x191c02780970bfa 0x11402a8aab0e46 0x1e943d5800d000e) (w 0x3600b800908e2 0x1ab44ff87410321 0xd9446d861d0b6a 0x5dc44040378e2e)) (q (w 0x28a022c11300ae 0x261402289ff00fa 0x1d201bc61d006e 0x1e3c5e780390b56) (w 0x118c54f88c30ec6 0x1cf43588025005a 0xdc5558a5d1012 0xde538808b00be)))))) (q (q (q (q (q (w 0x147c244809110d9 0x38c04688c303d6 0x85c4c289ff0292 0x205c521801500fa) (w 0x236c5b388e70f8e 0x19243928b310e9a 0x29c452e8025153e 0x13bc1f589fe8073)) (q (w 0x118c32a8ba50346 0x1fc401c8aab0d62 0x2cc4324874d11ce 0xdc52e8025153e) (w 0x1eac3cf82b70e4a 0x24538800d08e2 0x62a01bc0170f4a 0xda01cc9850aca))) (q (q (w 0x5c00487a50dea 0x2b3c098816e806f 0x50c066817f0472 0x12402540458272) (w 0x15604f83bc809f 0x1d040a081a300a1 0x914298803880a3 0x1e7c07a810701fe)) (q (w 0x79201cc4710f4a 0x1640b880bf026a 0x21040d587ef026e 0x2b3c1ea8aef130a) (w 0x1c9c09c83f9075e 0x4202bc05113fe 0xef40b08591005a 0x1a541528d1914ba)))) (q (q (q (w 0xef2016c6d91802 0xb435882390082 0x1fbc4b1813700b2 0x210406780d901f2) (w 0xfcc5778adf130a 0xebc56783d507a6 0xbec39387170272 0x2a7a016c05113fe)) (q (w 0x78c52e80250232 0x86c3e388ad015a 0x5ac47388dd00b2 0x8e402a8cd3030e) (w 0x1a9c35c86b11556 0x27fc39387170272 0x54555404180a2 0x1d8c4c282b70492))) (q (q (w 0x130c46185d30ba2 0x10436e8c010f26 0x261200ac139005a 0x541ab81ab0a2a) (w 0x1444ff803900ae 0x29c409687ab009e 0x24238800d006e 0x84a00ac0170f4a)) (q (w 0x6e0a1817f0036 0x1e94538801500e6 0x11c401b8139001a 0x12a006c0170012) (w 0x24fc2a580170012 0x2400b87a5001a 0x5c3d2800914e2 0x49400b879f07ca))))) (q (q (q (q (w 0x97c004c0170f56 0x1a5408b86de801b 0x3404940158276 0x281c0068c7a802f) (w 0xde2a18008805b 0x4a00bc017005a 0x2e0058011001e 0x17245eb87910ec6)) (q (w 0x14bc004400f8e7e 0x20c4a840119496 0x344958a5d02d2 0x239c3e380170272) (w 0x1d344f5800901fa 0x151c38b8011046e 0x2c9a016c0091496 0x364026819f035a))) (q (q (w 0x294c1d48023020e 0x16242e2808312a2 0x396c4f581bb0016 0x4e45eb802d00aa) (w 0x292c2a38011048a 0x24006801701fa 0x343468e89ea805b 0x8dc3a688e71086)) (q (w 0xebc38b8011048a 0x23c4104039802e 0x12640c681890b7e 0xe6c3b6876f034e) (w 0x7452a89731216 0x29c38b80fd0046 0x69c09b818900b6 0x294c01189731216)))) (q (q (q (w 0x20042c48cc5028e 0xd3420a8b550fde 0x20ec42088430016 0x135427084f10c36) (w 0x57400a869501ce 0x396417d803d0376 0x19044f580551cb6 0x2b3c1ea828d0072)) (q (w 0x151c201802d075e 0x3400b80fd1496 0x5600882450012 0x5407e813902fd) (w 0x11c0b7401d802e 0xf4673892a8047 0x4c4f580230c82 0x3940cf80cf01de))) (q (q (w 0xf540988c810036 0x1c4c00e8acf0792 0x151c00a8143035e 0x5c00680090272) (w 0x8dc1228a4b01fa 0xe3c52940158022 0x27ac00485471256 0x5400882451496)) (q (w 0x38143538076803b 0x2407e8bd7021e 0x24ac61f8a53020e 0x1ea011c0170052) (w 0x1c4c3c9874d0b56 0x43c52e89730d4e 0x3845298107001a 0x24ac011859509ce))))))) (q (q (q (q (q (q (w 0x8dc52580fd13d6 0xa400a8c3f0012 0x441228017003a 0x2b6c3898b228047) (w 0x294c10a833514ba 0xebc1ea89eb007a 0x30fc00e80290046 0x441228237002a)) (q (w 0x2a008c017001a 0x4e43f18c0109c2 0x563588165027e 0xff200ec4e70395) (w 0x34ac3b286090bde 0xcf40c340238206 0x74c421898d1a1a 0x8420088e7033e))) (q (q (w 0x327c320854702fa 0x14bc3f1803b048a 0x1ac40b2800b09c2 0x2b3c17683d5002a) (w 0x240088a4b0046 0x1c5c07e80170e96 0xfcc28985168043 0xa8c38581c30416)) (q (w 0x13842e586db179e 0xbb400e800b0042 0x1ac45258023159e 0x5c004801102ca) (w 0x5c004801f01fa 0x76006820c8023 0x46008800d0161 0xc5a010c00d03ad)))) (q (q (q (w 0x83c0744023801a 0x20bc02c8adb015a 0xb617d816900ba 0xe600480bd0021) (w 0xde01c80370021 0x1e2c11f840d1475 0x51400b808301aa 0x2453684eb0dba)) (q (w 0x18444f340398022 0xa8c0d681f3121a 0x5e40708da102c6 0x345c04c83a9005a) (w 0x27b4083803912a6 0x12409c801f1146 0x29b453884eb02e6 0x91401b8017001a))) (q (q (w 0xb600880090a6e 0xe6533838f13d9 0x29b40168173003e 0x14dc12280370a86) (w 0xb600880170012 0x4400485430039 0xfcc0b7402d805a 0xa8c018800f0472)) (q (w 0x5cc2e484b1047e 0x1b7435c81451146 0x3e02484eb0272 0x29c4496827f0131) (w 0x3f400f89ed001e 0x7140e68011001a 0x2400b802d03a2 0x3e00880090a86))))) (q (q (q (q (w 0xc600485370021 0xc412280391259 0x4407e8173003e 0x2400b802d03a2) (w 0xa144a54037801e 0x24ca01cc92512da 0xee48d89350812 0xec1c7815712b5)) (q (w 0x7c31e8039007a 0x9140b980250e4a 0x3c01b853701fa 0x7140e6819f0022) (w 0x2400b802d03a2 0x26141238962801f 0x14dc122824b1592 0x84008801f0046))) (q (q (w 0xb40e681c503a2 0x3c00680170012 0x1e2463a8044801f 0x1ae460f817f0036) (w 0x12409c80150dba 0x240a180fd09d6 0x5c00780290022 0xa243418334802b)) (q (w 0x239c46d86a71086 0x854323836501d6 0x27b4083817314ce 0x7c0188245125a) (w 0x44004801501fa 0x310400b800f0052 0x442a1801d001a 0x48417340098012)))) (q (q (q (w 0x762006c14f02da 0xeec40e400f8262 0x772008c043076e 0x5619a833b0602) (w 0x296a00bc58f0015 0x9c52d401b8a62 0x2b143cd8a8e803b 0xe6c1dd87f6803f)) (q (w 0x11cc06f804d15be 0xe9c026402181fe 0x3fc239802101be 0x6e00d8a6e8043) (w 0x8e2d085910015 0x492013c2bb198d 0x2ed400d402d8f46 0xde3d48a708063))) (q (q (w 0x6e00d853d0061 0xc600d831114fd 0x18240aa81970141 0xe60df83cd05ee) (w 0x2b141fe83d50645 0x14c547403b837e 0x2afc09c803a807b 0x2b144fe80c112c2)) (q (w 0x6c53f893d0002 0xec0be84688077 0x24f44fe80c112c2 0x29fc0008ac5157e) (w 0x296c50c803d0036 0x50409c81528077 0x10601d8abf1432 0x359c04e803f16e9)))))) (q (q (q (q (q (w 0x22bc3f787c500ca 0x20cc41a809b00c6 0xe4c06c83e70752 0xc438e81eb0362) (w 0x24f400d8a7f147e 0x93a01fc0411552 0x6e4032803901ea 0xbdc3048915043e)) (q (w 0xf341fe83cd059e 0x2a740f58645127a 0x258455f81bf004a 0x2afc0128a9d007e) (w 0x2aa401d8a5b1432 0x21201cca6f0082 0x29fc05d803f8346 0x286401d80390036))) (q (q (w 0xe652d803d157e 0xc34580db03e1 0x8640f084310042 0x2b5c40585bd02ce) (w 0x2d9c044810900fe 0x1fa44568adb10fe 0x16d40d581010fd6 0x19f2010c5f705f6)) (q (w 0x1a2c03381f709b2 0xbc40585230b02 0x16d443f8b670212 0x4cc06982c5026e) (w 0xee0d581010042 0x4142c0819300cd 0xb1409b85b5005e 0x2e1a017c1ab0202)))) (q (q (q (w 0xeec00183a703de 0x221c421807f1a3a 0xec417889f005e 0x8409982c501a6) (w 0x9454e871d0062 0x2acc51f82fb14de 0x24f40d58101157e 0x2aa452d80391306)) (q (w 0xe00d8a7f131e 0x3741fc83cf158d 0x28640a08a7f0272 0x6c55f800313fa) (w 0x15dc5d98ade8007 0x1d8c6958bcf075e 0x264436c8023054a 0x118c35881450872))) (q (q (w 0x29bc5638961004a 0x27f464f879b0182 0x260c49e81ab0202 0x4e452d80490072) (w 0x45628abf1432 0x8600d8a7f0006 0x2b1401081a30645 0x2afc02480030002)) (q (w 0x296c00d8a7f1432 0x47c0fa8d728007 0x2452010c5b50202 0x359c25388b3087e) (w 0x1df44cf8689105a 0x1a2c05b402f8b46 0x24a46b3810515da 0x1fa45aa88ad10fe))))) (q (q (q (q (w 0xc60f5871d0fd6 0x2d4040882d094d 0x245427782f70392 0xc409b82af00b2) (w 0x844b0802f158a 0x2940f589fd0726 0x29bc0128a9d0e3a 0x40450c8abf1552)) (q (w 0x260c2da893d0356 0x296c00d8a7f0072 0x1940c740218006 0x10dc1fc8915075e) (w 0x2b1c4b088090d62 0x27f40be879b0182 0x260c49e81ab1432 0x2afc05d80030072))) (q (q (w 0x29fc0108001158a 0x8405d803f0036 0x6c53f8a19157e 0xd2001ca5b007a) (w 0x39e4001830d0036 0xe52d8a6f0a96 0xf542318d9b0205 0x43410f81508043)) (q (w 0x16ac2da898307aa 0x52401180b8805f 0x6c53e403198be 0x1ea4092401b89a6) (w 0x142c497401b8036 0xc0438b06806b 0xee0ed80028073 0xc01d812b14e1)))) (q (q (q (w 0x15243d48a4e8077 0x298a01ec0390006 0xec3b5803d006e 0x151400140398072) (w 0x292c2a780028077 0x2a001c0390076 0x94732400b89d2 0xe00480028073)) (q (w 0x8a00bc59f002d 0x20417781810766 0x29740128ac08047 0x76004801c8077) (w 0xcc58387a3149d 0x1514012865f049a 0xb454640338006 0xec00e80330a8a))) (q (q (w 0x946018a5e805b 0x7401d802d16fa 0xb43d48038805b 0x2df400e402d803a) (w 0xaa016c02d0067 0xcc016801d004a 0x29ba012ca4b003b 0xce00e802d8012)) (q (w 0x245401cc5151305 0x2f1a01dc1b90356 0x745048a711806 0x2dfa01ec033010e) (w 0xf40198087003a 0x70a019c01d14da 0xc0cc403d8006 0x1060018212807f)))))))) (q (q (q (q (q (w 0x3ba021c00301d9 0xc11940458006 0x12e00181ec808f 0xa42026c00301ed) (w 0xc0d2404f8006 0x14e00182dc80a3 0x31a02ac00305c1 0xc00c40578006)) (q (w 0xa600180288033 0x52a02dc0030285 0xc098405d8006 0x18e001817e80bf) (w 0x32007c003001d 0x7453140038006 0x153c062400d8066 0x360068009004a))) (q (q (w 0x286200ec009151d 0x138c00540258012 0x1dfc156400b815e 0x1340094033803a) (w 0x4e4031404d80a6 0x10602e804080cb 0x16c02380030099 0x4c02280408007)) (q (w 0x2cfc01e401380a6 0x194580805f0d32 0x2400f403d80b6 0x240278a6e803f) (w 0x138c4784041803e 0x5e00b859f0b1e 0xb1c3af84870015 0x5c70d87790efa)))) (q (q (q (w 0x4c10e800700d2 0x19409c805b0006 0x15c0ea8a6f007a 0x16c014877f007a) (w 0xcc00f8a7f157e 0x24f402580090082 0xcc0148009151e 0x374001c061001a)) (q (w 0x1a005c297000f 0xa003c00b010e 0xe14d8007039e 0xc04380070039) (w 0x6540048d950007 0xa449e40038006 0x9c56340079432 0x240018035157e))) (q (q (w 0x2afa005c0950002 0x2b1c53f8ac5004e 0x5e01680030012 0x5e00b80090621) (w 0x5a00fc5430039 0x296c016801f0f52 0x10bc5d840178012 0x9e00183a4803f)) (q (w 0x642a4810b14b1 0x42c5368017004e 0x5e00b8019004e 0x2b3a013c00307c9) (w 0x4c031806d001e 0x296c02d81390092 0x5c09280091432 0x285a007c02d004e))))) (q (q (q (q (w 0x3c00c8a1d0216 0x3a009c003002e 0x2a007c013010e 0x5d4016400b81f6) (w 0xcd431280148027 0x560078003042a 0x2c01287a90039 0x6fc018400b8026)) (q (w 0x2400340178086 0x1e07d800b07d2 0x1a005c00307c5 0x12a003c01300f2) (w 0xc3a009c00f001a 0x6600380130a92 0x72417b802301a9 0x2ac09b891500b2))) (q (q (w 0x3c01d8043020e 0x83c00f8aa8803b 0xa24356849f003f 0x260c00e87e910fe) (w 0x3c2a48017005e 0xe00187ac802f 0x7600686550871 0x2aa46b386ad1155)) (q (w 0xa3434681e7003a 0x3c54e87190ed6 0x19143ed401d801a 0x13442d784af09b6) (w 0x127c29185ed0dee 0x21044568885114a 0x16d400e80111076 0x41c28c80051566)))) (q (q (w 0x21f448a82f7000e 0x340078a9d0e32 0x21ac00185850072 0x2743e088ff10c6) (w 0x4cc48a80d1128a 0x41c05584dd058a 0x286400b89610362 0x3c003800b0a92)) (w 0x7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2072663),(1,46527868440609745289868525307760738359),(2,14362271799),(3,24),(4,121),(5,2080981),(6,229),(7,40),(9,6510264345),(10,3992255360280226636797745984777637592937250838),(12,959377229602365505),(13,16107110497),(15,631424382328595980238033838119),(16,631424382328731132763183505528),(21,16711745600),(22,2031828),(27,138552692973633),(31,12953526455),(35,1499315),(37,1026874047126118425),(38,117110337847430),(40,140204713124023),(42,140200686051463),(56,15237447501880391680031),(67,2040001),(149,2072825),(327,107598678058756990325628973),(469,287234733911821991750637297705),(513,1491011),(755,138551887667265),(854,124825391327875843876003871),(1087,3383639),(1110,3416421),(1387,12618009843414641926169),(1389,3383607),(1459,3383655),(1780,9408979024653212639352)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2728368 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (w 0x1c4356801f15ad 0x46007887f0b6a 0x54147868d0755 0x8455486450bee) (w 0x2b1438c80111306 0x22b456d8b670002 0x286400187eb0fd2 0x100c00281070032)) (q (w 0x2acc00380130a32 0x3c0058549153a 0x6c2a489fd001a 0x152454740038012) (w 0xe0048003000b 0x462a48de91589 0x4455f80511581 0x2c00180090f52))) (q (q (w 0xfc02a804c8023 0x4e02385491432 0x2400980110009 0x12a001c00b0006) (w 0x179c006800f0002 0x296c52780070056 0x150c000c0030012 0x242a28a5a8007)) (q (w 0xda000c0030002 0x153c531802d0256 0xb452580871412 0x2) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h42 h56 h64 h81 h94 h108 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2728368 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3465,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z925,Z4064,Z925,Z925⟩,(R (R Z1658 u94 94) u128 128),Z2562⟩,⟨⟨Z287,Z3718,Z287,Z287⟩,⟨(R u85 Z1060 85),Z4131,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u101 Z1896 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z519,Z3892,Z519,Z519⟩,(R u57 Z1248 57),(R u121 Z2100 121),(R u121 Z2936 121)⟩,⟨⟨(R Z723 u94 94),(R Z3977 u56 56),(R Z723 u94 94),(R Z723 u94 94)⟩,Z1447,Z2343,(R u64 Z3219 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3524,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z967,(R Z4080 u36 36),Z967,Z967⟩,Z1753,Z2610⟩,⟨⟨(R Z349 u69 69),Z3759,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1108 85),Z4147,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u101 Z1937 101),Z2802⟩,⟨⟨Z558,Z3922,Z558,Z558⟩,Z1328,(R Z2192 u44 44),(R u57 Z3000 57)⟩,⟨⟨Z778,(R Z4009 u56 56),Z778,Z778⟩,Z1513,Z2373,(R u64 Z3271 64)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3578,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z995,Z4098,Z995,Z995⟩,Z1800,Z2647⟩,⟨⟨(R u65 Z440 65),Z3814,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u85 Z1166 85),(R Z4163 u56 56),(R u85 Z1166 85),(R u85 Z1166 85)⟩,(R u101 Z1986 101),Z2852⟩,⟨⟨(R u108 Z609 108),Z3939,(R u108 Z609 108),(R u108 Z609 108)⟩,Z1369,(R u108 Z2259 108),(R u121 Z3038 121)⟩,⟨⟨Z809,(R Z4030 u56 56),Z809,Z809⟩,Z1575,Z2401,Z3327⟩⟩,⟨⟨⟨Z153,Z3639,Z153,Z153⟩,⟨Z1031,(R Z4114 u42 42),Z1031,Z1031⟩,Z1867,Z2685⟩,⟨⟨Z491,Z3861,Z491,Z491⟩,Z1216,Z2045,(R u57 Z2914 57)⟩,⟨⟨(R Z670 u69 69),Z3958,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1427,(R u37 Z2284 37),(R u121 Z3138 121)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4048,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1598,Z2433,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z930 u81 81),(R Z4068 u42 42),(R Z930 u81 81),(R Z930 u81 81)⟩,(R u37 (R u1 Z1677 1) 37),Z2567⟩,⟨⟨(R Z298 u69 69),Z3733,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1068 85),Z4135,(R u85 Z1068 85),(R u85 Z1068 85)⟩,Z1905,Z2753⟩,⟨⟨Z528,Z3905,Z528,Z528⟩,(R u121 Z1271 121),Z2112,(R u121 Z2940 121)⟩,⟨⟨Z745,Z3981,Z745,Z745⟩,Z1470,Z2356,Z3255⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3547,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z971,Z4084,Z971,Z971⟩,Z1760,Z2618⟩,⟨⟨Z363,Z3764,Z363,Z363⟩,⟨(R u21 Z1130 21),Z4151,(R u21 Z1130 21),(R u21 Z1130 21)⟩,(R u101 Z1941 101),Z2823⟩,⟨⟨Z562,Z3927,Z562,Z562⟩,(R (R Z1339 u94 94) u122 122),(R u108 Z2201 108),(R u57 Z3010 57)⟩,⟨⟨Z783,Z4017,Z783,Z783⟩,Z1519,Z2379,(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3604,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1011 u28 28),Z4102,(R Z1011 u28 28),(R Z1011 u28 28)⟩,Z1811,Z2662⟩,⟨⟨(R u65 Z449 65),Z3820,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u85 Z1170 85),Z4167,(R u85 Z1170 85),(R u85 Z1170 85)⟩,(R u101 Z1996 101),Z2886⟩,⟨⟨Z619,Z3944,Z619,Z619⟩,Z1388,(R u108 Z2263 108),Z3050⟩,⟨⟨Z817,Z4034,Z817,Z817⟩,Z1583,Z2414,Z3341⟩⟩,⟨⟨⟨Z173,Z3647,Z173,Z173⟩,⟨Z1038,(R Z4118 u42 42),Z1038,Z1038⟩,(R u37 Z1878 37),Z2690⟩,⟨⟨Z502,Z3866,Z502,Z502⟩,Z1221,Z2053,(R u57 Z2919 57)⟩,⟨⟨Z683,Z3963,Z683,Z683⟩,Z1432,Z2299,Z3155⟩,⟨⟨Z897,Z4052,Z897,Z897⟩,Z1606,(R u64 Z2443 64),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3509,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z941,Z4072,Z941,Z941⟩,(R u101 (R u65 Z1703 65) 101),Z2586⟩,⟨⟨(R Z323 u5 5),Z3746,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u21 Z1078 21),Z4139,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R u37 Z1910 37),Z2790⟩,⟨⟨Z541,Z3909,Z541,Z541⟩,Z1288,(R u108 Z2154 108),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z749,Z3990,Z749,Z749⟩,(R u85 Z1490 85),Z2362,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3564,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z982,Z4088,Z982,Z982⟩,Z1782,Z2636⟩,⟨⟨Z403,Z3782,Z403,Z403⟩,⟨(R u21 Z1140 21),(R Z4155 u56 56),(R u21 Z1140 21),(R u21 Z1140 21)⟩,(R u37 Z1961 37),Z2837⟩,⟨⟨(R Z586 u28 28),Z3931,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1355,(R u108 Z2251 108),(R u57 Z3014 57)⟩,⟨⟨Z790,(R Z4022 u36 36),Z790,Z790⟩,Z1554,Z2387,Z3317⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3611,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1016,(R Z4106 u36 36),Z1016,Z1016⟩,(R u108 Z1846 108),Z2677⟩,⟨⟨Z460,Z3825,Z460,Z460⟩,Z1187,(R u101 Z2000 101),Z2897⟩,⟨⟨(R Z643 u5 5),(R Z3949 u36 36),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1392,(R u108 Z2267 108),(R (R Z3100 u122 122) u128 128)⟩,⟨⟨Z822,(R Z4039 u42 42),Z822,Z822⟩,Z1587,Z2420,Z3382⟩⟩,⟨⟨⟨Z183,Z3665,Z183,Z183⟩,⟨(R u21 Z1044 21),(R Z4122 u42 42),(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u37 Z1885 37),Z2694⟩,⟨⟨Z506,Z3875,Z506,Z506⟩,Z1225,Z2057,(R u57 Z2923 57)⟩,⟨⟨Z695,Z3968,Z695,Z695⟩,Z1436,(R u101 Z2311 101),Z3183⟩,⟨⟨Z903,Z4056,Z903,Z903⟩,Z1637,(R u108 Z2479 108),Z3439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3517,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z954,Z4076,Z954,Z954⟩,(R (R Z1734 u36 36) u42 42),(R Z2592 u122 122)⟩,⟨⟨Z333,Z3754,Z333,Z333⟩,⟨(R u21 Z1085 21),Z4143,(R u21 Z1085 21),(R u21 Z1085 21)⟩,Z1931,Z2794⟩,⟨⟨Z554,Z3917,Z554,Z554⟩,(R Z1311 u28 28),Z2170,(R u57 Z2951 57)⟩,⟨⟨Z773,Z3999,Z773,Z773⟩,Z1506,Z2369,(R u64 Z3265 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3572,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z988 u81 81),Z4092,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1796,Z2643⟩,⟨⟨(R u1 Z408 1),Z3792,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u21 Z1145 21),Z4159,(R u21 Z1145 21),(R u21 Z1145 21)⟩,(R u37 Z1971 37),Z2841⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z3935,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R Z1364 u28 28),(R u108 Z2255 108),(R u121 Z3028 121)⟩,⟨⟨Z795,Z4026,Z795,Z795⟩,Z1566,Z2392,Z3322⟩⟩,⟨⟨⟨Z141,Z3620,Z141,Z141⟩,⟨Z1026,(R (R Z4110 u36 36) u56 56),Z1026,Z1026⟩,(R u108 Z1858 108),Z2681⟩,⟨⟨Z471,Z3854,Z471,Z471⟩,Z1199,Z2026,(R Z2907 u128 128)⟩,⟨⟨Z654,Z3953,Z654,Z654⟩,Z1423,(R u108 Z2272 108),(R u57 Z3124 57)⟩,⟨⟨Z828,Z4043,Z828,Z828⟩,Z1592,Z2428,Z3388⟩⟩,⟨⟨⟨Z258,Z3689,Z258,Z258⟩,⟨(R u21 Z1049 21),Z4126,(R u21 Z1049 21),(R u21 Z1049 21)⟩,(R u101 Z1891 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z515,Z3886,Z515,Z515⟩,Z1235,(R u57 Z2080 57),(R u57 Z2927 57)⟩,⟨⟨Z719,Z3972,Z719,Z719⟩,Z1441,(R u101 Z2320 101),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨Z921,Z4060,Z921,Z921⟩,(R (R Z1654 u94 94) u128 128),(R u121 Z2516 121),Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3467,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z927,Z4065,Z927,Z927⟩,Z1659,Z2563⟩,⟨⟨Z288,Z3721,Z288,Z288⟩,⟨(R u85 Z1062 85),Z4132,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u101 Z1898 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z520,Z3897,Z520,Z520⟩,(R u57 Z1251 57),(R u121 Z2102 121),(R u121 Z2937 121)⟩,⟨⟨Z724,Z3978,Z724,Z724⟩,(R u21 Z1449 21),Z2344,Z3231⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3525,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z968,(R Z4081 u42 42),Z968,Z968⟩,Z1754,Z2615⟩,⟨⟨(R Z352 u69 69),Z3760,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1109 85),Z4148,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u101 Z1938 101),Z2803⟩,⟨⟨Z559,Z3923,Z559,Z559⟩,(R (R Z1336 u94 94) u122 122),(R Z2193 u44 44),(R u57 Z3001 57)⟩,⟨⟨Z780,Z4011,Z780,Z780⟩,Z1514,Z2374,(R u64 Z3274 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3579,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z999,Z4099,Z999,Z999⟩,Z1801,Z2649⟩,⟨⟨(R u65 Z441 65),Z3816,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u85 Z1167 85),(R Z4164 u56 56),(R u85 Z1167 85),(R u85 Z1167 85)⟩,(R u101 Z1987 101),Z2855⟩,⟨⟨(R u108 Z610 108),Z3940,(R u108 Z610 108),(R u108 Z610 108)⟩,Z1372,(R u108 Z2260 108),(R u121 Z3039 121)⟩,⟨⟨Z811,Z4031,Z811,Z811⟩,Z1577,Z2408,Z3328⟩⟩,⟨⟨⟨Z155,Z3641,Z155,Z155⟩,⟨Z1032,(R Z4115 u42 42),Z1032,Z1032⟩,(R u37 Z1873 37),Z2686⟩,⟨⟨Z492,Z3862,Z492,Z492⟩,Z1217,Z2047,(R u57 Z2916 57)⟩,⟨⟨Z671,Z3959,Z671,Z671⟩,Z1428,(R u37 Z2285 37),(R u121 Z3143 121)⟩,⟨⟨Z883,Z4049,Z883,Z883⟩,Z1599,Z2434,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z932 u81 81),Z4069,(R Z932 u81 81),(R Z932 u81 81)⟩,(R u37 (R u1 Z1678 1) 37),Z2574⟩,⟨⟨Z300,Z3735,Z300,Z300⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z4136,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,(R u37 Z1906 37),Z2770⟩,⟨⟨Z531,(R Z3906 u36 36),Z531,Z531⟩,(R u121 Z1274 121),(R u108 Z2144 108),(R u121 Z2941 121)⟩,⟨⟨Z746,Z3983,Z746,Z746⟩,(R u85 Z1484 85),Z2358,Z3257⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3548,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z972,Z4085,Z972,Z972⟩,Z1761,Z2619⟩,⟨⟨Z375,Z3775,Z375,Z375⟩,⟨(R u21 Z1131 21),Z4152,(R u21 Z1131 21),(R u21 Z1131 21)⟩,Z1957,Z2824⟩,⟨⟨Z563,(R Z3928 u36 36),Z563,Z563⟩,(R (R Z1340 u94 94) u122 122),(R u108 Z2203 108),(R u57 Z3011 57)⟩,⟨⟨Z784,Z4018,Z784,Z784⟩,Z1522,Z2382,(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3608,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1013 u28 28),(R (R Z4103 u36 36) u42 42),(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z1813,Z2674⟩,⟨⟨(R u65 Z450 65),Z3821,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1171 85),(R u101 Z1997 101),Z2888⟩,⟨⟨Z621,Z3945,Z621,Z621⟩,Z1389,(R u108 Z2264 108),Z3052⟩,⟨⟨Z818,Z4035,Z818,Z818⟩,Z1584,Z2416,Z3351⟩⟩,⟨⟨⟨Z174,Z3651,Z174,Z174⟩,⟨Z1039,(R Z4119 u42 42),Z1039,Z1039⟩,(R u37 Z1879 37),Z2691⟩,⟨⟨Z503,Z3867,Z503,Z503⟩,Z1222,Z2054,(R u57 Z2920 57)⟩,⟨⟨Z688,Z3964,Z688,Z688⟩,Z1433,(R u101 Z2304 101),Z3158⟩,⟨⟨Z898,(R Z4053 u36 36),Z898,Z898⟩,(R u64 Z1615 64),(R u64 Z2445 64),Z3433⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3512,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z944,Z4073,Z944,Z944⟩,(R u101 (R u65 Z1704 65) 101),(R Z2588 u122 122)⟩,⟨⟨(R Z326 u5 5),Z3750,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u21 Z1079 21),Z4140,(R u21 Z1079 21),(R u21 Z1079 21)⟩,(R u37 Z1911 37),Z2791⟩,⟨⟨Z544,Z3913,Z544,Z544⟩,Z1305,(R u108 Z2156 108),(R u57 Z2947 57)⟩,⟨⟨Z751,(R Z3993 u36 36),Z751,Z751⟩,(R u85 Z1493 85),Z2365,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3568,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z983 u81 81),Z4089,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1785,Z2639⟩,⟨⟨Z404,Z3783,Z404,Z404⟩,⟨(R u21 Z1142 21),Z4156,(R u21 Z1142 21),(R u21 Z1142 21)⟩,(R u37 Z1962 37),Z2838⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z3932,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1358,(R u108 Z2252 108),(R u57 Z3015 57)⟩,⟨⟨Z792,(R Z4023 u42 42),Z792,Z792⟩,Z1558,Z2388,Z3318⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1017,(R Z4107 u36 36),Z1017,Z1017⟩,(R u108 Z1849 108),Z2678⟩,⟨⟨Z462,Z3830,Z462,Z462⟩,Z1188,Z2009,Z2898⟩,⟨⟨(R Z644 u5 5),(R Z3950 u42 42),(R Z644 u5 5),(R Z644 u5 5)⟩,Z1393,(R u108 Z2268 108),Z3105⟩,⟨⟨Z823,Z4040,Z823,Z823⟩,Z1588,Z2424,Z3384⟩⟩,⟨⟨⟨Z186,Z3668,Z186,Z186⟩,⟨(R u21 Z1045 21),(R Z4123 u42 42),(R u21 Z1045 21),(R u21 Z1045 21)⟩,(R u37 (R Z1888 u5 5) 37),Z2696⟩,⟨⟨Z507,Z3879,Z507,Z507⟩,Z1226,Z2059,(R u57 Z2924 57)⟩,⟨⟨Z697,(R Z3969 u36 36),Z697,Z697⟩,Z1437,(R u101 Z2313 101),Z3192⟩,⟨⟨Z904,Z4057,Z904,Z904⟩,Z1638,(R Z2485 u128 128),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3519,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z956,Z4077,Z956,Z956⟩,Z1750,(R Z2593 u122 122)⟩,⟨⟨Z335,Z3756,Z335,Z335⟩,⟨(R u21 Z1086 21),(R Z4144 u56 56),(R u21 Z1086 21),(R u21 Z1086 21)⟩,(R u101 Z1933 101),Z2795⟩,⟨⟨Z555,Z3918,Z555,Z555⟩,(R Z1312 u28 28),Z2181,(R u57 Z2953 57)⟩,⟨⟨Z775,Z4001,Z775,Z775⟩,Z1507,Z2370,(R u64 Z3267 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3574,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z989,(R Z4095 u56 56),Z989,Z989⟩,Z1797,Z2644⟩,⟨⟨(R u1 Z411 1),Z3810,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u85 Z1156 85),Z4160,(R u85 Z1156 85),(R u85 Z1156 85)⟩,(R u37 Z1972 37),Z2842⟩,⟨⟨Z596,(R Z3936 u56 56),Z596,Z596⟩,(R Z1365 u28 28),(R u108 Z2256 108),(R u121 Z3029 121)⟩,⟨⟨Z796,Z4027,Z796,Z796⟩,Z1570,Z2394,Z3323⟩⟩,⟨⟨⟨Z146,Z3632,Z146,Z146⟩,⟨Z1028,(R Z4111 u36 36),Z1028,Z1028⟩,(R u108 Z1859 108),Z2682⟩,⟨⟨Z473,Z3858,Z473,Z473⟩,(R Z1206 u56 56),(R (R Z2034 u36 36) u56 56),(R Z2909 u128 128)⟩,⟨⟨Z660,Z3954,Z660,Z660⟩,Z1424,(R u108 Z2273 108),Z3129⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4045,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1595,Z2430,Z3390⟩⟩,⟨⟨⟨Z262,Z3690,Z262,Z262⟩,⟨(R u21 Z1050 21),Z4128,(R u21 Z1050 21),(R u21 Z1050 21)⟩,(R u101 Z1892 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z516,Z3887,Z516,Z516⟩,(R u57 Z1239 57),(R u57 Z2083 57),(R u57 Z2928 57)⟩,⟨⟨(R Z720 u94 94),Z3973,(R Z720 u94 94),(R Z720 u94 94)⟩,Z1443,Z2325,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z922,(R Z4061 u56 56),Z922,Z922⟩,(R (R Z1655 u94 94) u128 128),(R Z2537 u81 81),Z3460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3488,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z928,Z4066,Z928,Z928⟩,(R u37 (R u1 Z1666 1) 37),Z2565⟩,⟨⟨Z291,Z3722,Z291,Z291⟩,⟨(R u85 Z1064 85),Z4133,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u101 Z1901 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z521,Z3898,Z521,Z521⟩,(R u121 Z1265 121),(R u121 Z2106 121),(R u121 Z2938 121)⟩,⟨⟨Z736,Z3979,Z736,Z736⟩,(R u21 Z1452 21),Z2345,Z3237⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3545,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z969,(R Z4082 u42 42),Z969,Z969⟩,Z1755,Z2616⟩,⟨⟨Z353,Z3762,Z353,Z353⟩,⟨(R u85 Z1112 85),Z4149,(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u101 Z1939 101),Z2804⟩,⟨⟨Z560,Z3924,Z560,Z560⟩,(R (R Z1337 u94 94) u122 122),(R Z2194 u44 44),(R u57 Z3002 57)⟩,⟨⟨Z781,Z4013,Z781,Z781⟩,Z1517,Z2375,(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3593,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1001,Z4100,Z1001,Z1001⟩,Z1808,Z2651⟩,⟨⟨(R u65 Z443 65),Z3817,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1168 85),Z4165,(R u85 Z1168 85),(R u85 Z1168 85)⟩,(R u101 Z1988 101),Z2856⟩,⟨⟨Z612,Z3941,Z612,Z612⟩,Z1375,(R u108 Z2261 108),(R u121 Z3040 121)⟩,⟨⟨Z813,Z4032,Z813,Z813⟩,Z1580,Z2411,Z3337⟩⟩,⟨⟨⟨Z158,Z3642,Z158,Z158⟩,⟨Z1036,(R Z4116 u42 42),Z1036,Z1036⟩,(R u37 Z1874 37),Z2688⟩,⟨⟨Z495,Z3863,Z495,Z495⟩,Z1218,Z2049,(R u57 Z2917 57)⟩,⟨⟨Z674,Z3960,Z674,Z674⟩,Z1429,(R u37 Z2290 37),(R u121 Z3144 121)⟩,⟨⟨Z894,Z4050,Z894,Z894⟩,Z1600,Z2435,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z934 u81 81),Z4070,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u101 (R u65 Z1692 65) 101),Z2580⟩,⟨⟨Z305,Z3737,Z305,Z305⟩,⟨Z1076,(R Z4137 u56 56),Z1076,Z1076⟩,(R u37 Z1908 37),Z2771⟩,⟨⟨Z532,(R Z3907 u42 42),Z532,Z532⟩,(R u121 Z1277 121),(R u108 Z2147 108),(R u121 Z2942 121)⟩,⟨⟨Z747,Z3985,Z747,Z747⟩,(R u85 Z1487 85),Z2359,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3551,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z979,Z4086,Z979,Z979⟩,Z1763,Z2620⟩,⟨⟨Z400,Z3776,Z400,Z400⟩,⟨(R u21 Z1132 21),Z4153,(R u21 Z1132 21),(R u21 Z1132 21)⟩,Z1958,(R Z2829 u56 56)⟩,⟨⟨Z565,(R Z3929 u42 42),Z565,Z565⟩,Z1341,Z2222,(R u57 Z3012 57)⟩,⟨⟨Z788,Z4019,Z788,Z788⟩,Z1526,Z2383,(R u64 (R Z3286 u56 56) 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3609,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1014 u28 28),(R Z4104 u36 36),(R Z1014 u28 28),(R Z1014 u28 28)⟩,Z1814,Z2675⟩,⟨⟨Z455,Z3822,Z455,Z455⟩,Z1180,(R u101 Z1998 101),Z2889⟩,⟨⟨Z625,Z3946,Z625,Z625⟩,Z1390,(R u108 Z2265 108),(R (R Z3076 u28 28) u44 44)⟩,⟨⟨Z819,Z4037,Z819,Z819⟩,Z1585,Z2417,Z3372⟩⟩,⟨⟨⟨Z177,Z3661,Z177,Z177⟩,⟨Z1040,(R (R Z4120 u42 42) u56 56),Z1040,Z1040⟩,(R u37 Z1880 37),Z2692⟩,⟨⟨Z504,Z3868,Z504,Z504⟩,Z1223,Z2055,(R u57 Z2921 57)⟩,⟨⟨Z693,Z3965,Z693,Z693⟩,Z1434,(R u101 Z2307 101),(R u64 Z3173 64)⟩,⟨⟨Z899,(R Z4054 u42 42),Z899,Z899⟩,(R u64 Z1621 64),(R Z2457 u44 44),Z3436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3514,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z945,Z4074,Z945,Z945⟩,Z1712,(R Z2589 u122 122)⟩,⟨⟨Z331,Z3752,Z331,Z331⟩,⟨(R u21 Z1080 21),Z4141,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u37 Z1913 37),Z2792⟩,⟨⟨Z546,Z3915,Z546,Z546⟩,(R Z1309 u28 28),Z2161,(R u57 Z2948 57)⟩,⟨⟨Z757,(R Z3995 u42 42),Z757,Z757⟩,(R Z1496 u94 94),Z2366,(R Z3262 u128 128)⟩⟩,⟨⟨⟨Z87,Z3569,Z87,Z87⟩,⟨(R Z985 u81 81),Z4090,(R Z985 u81 81),(R Z985 u81 81)⟩,(R Z1787 u36 36),Z2641⟩,⟨⟨Z405,Z3784,Z405,Z405⟩,⟨(R u21 Z1143 21),Z4157,(R u21 Z1143 21),(R u21 Z1143 21)⟩,(R u37 Z1969 37),Z2839⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z3933,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R Z1362 u28 28),(R u108 Z2253 108),(R u121 Z3026 121)⟩,⟨⟨Z793,Z4024,Z793,Z793⟩,Z1559,Z2389,Z3319⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1020,(R Z4108 u36 36),Z1020,Z1020⟩,(R u108 Z1853 108),Z2679⟩,⟨⟨Z465,Z3835,Z465,Z465⟩,Z1193,Z2011,Z2901⟩,⟨⟨Z647,Z3951,Z647,Z647⟩,Z1421,(R u108 Z2269 108),(R u57 Z3117 57)⟩,⟨⟨Z825,Z4041,Z825,Z825⟩,Z1589,Z2425,Z3385⟩⟩,⟨⟨⟨Z187,Z3670,Z187,Z187⟩,⟨(R u21 Z1046 21),Z4124,(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R u101 Z1889 101),Z2697⟩,⟨⟨Z512,Z3880,Z512,Z512⟩,Z1227,Z2064,(R u57 Z2925 57)⟩,⟨⟨Z710,(R Z3970 u42 42),Z710,Z710⟩,Z1438,(R u101 Z2316 101),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z906,Z4058,Z906,Z906⟩,Z1649,Z2488,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3521,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z959,Z4078,Z959,Z959⟩,Z1751,Z2594⟩,⟨⟨Z344,Z3757,Z344,Z344⟩,⟨(R u85 Z1103 85),Z4145,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u101 Z1934 101),Z2796⟩,⟨⟨Z556,Z3919,Z556,Z556⟩,(R Z1314 u28 28),Z2188,(R u57 Z2955 57)⟩,⟨⟨Z776,Z4003,Z776,Z776⟩,Z1511,Z2371,(R u64 Z3268 64)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3575,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z990,(R Z4096 u56 56),Z990,Z990⟩,Z1798,Z2645⟩,⟨⟨(R u1 Z415 1),Z3811,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u85 Z1157 85),Z4161,(R u85 Z1157 85),(R u85 Z1157 85)⟩,(R u37 Z1973 37),Z2849⟩,⟨⟨Z597,Z3937,Z597,Z597⟩,(R Z1366 u28 28),(R u108 Z2257 108),(R u121 Z3036 121)⟩,⟨⟨Z805,Z4028,Z805,Z805⟩,Z1571,Z2395,Z3324⟩⟩,⟨⟨⟨Z149,Z3633,Z149,Z149⟩,⟨Z1029,(R Z4112 u36 36),Z1029,Z1029⟩,(R u108 Z1862 108),Z2683⟩,⟨⟨Z476,Z3859,Z476,Z476⟩,Z1213,Z2042,(R Z2910 u128 128)⟩,⟨⟨(R Z666 u69 69),Z3955,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1425,(R u108 Z2274 108),(R u121 Z3132 121)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4046 u56 56),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1596,Z2431,Z3395⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3691,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u21 Z1052 21),(R Z4129 u56 56),(R u21 Z1052 21),(R u21 Z1052 21)⟩,(R u101 Z1894 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z517,Z3888,Z517,Z517⟩,(R u57 Z1242 57),(R u121 Z2093 121),(R u57 Z2929 57)⟩,⟨⟨(R Z721 u94 94),Z3974,(R Z721 u94 94),(R Z721 u94 94)⟩,Z1444,Z2329,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨Z923,Z4062,Z923,Z923⟩,(R (R Z1656 u94 94) u128 128),Z2541,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3495,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z929,(R Z4067 u36 36),Z929,Z929⟩,(R u37 (R u1 Z1672 1) 37),Z2566⟩,⟨⟨(R Z296 u69 69),Z3724,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1066 85),Z4134,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z522,Z3903,Z522,Z522⟩,(R u121 Z1268 121),(R u121 Z2109 121),(R u121 Z2939 121)⟩,⟨⟨Z742,Z3980,Z742,Z742⟩,(R u21 Z1461 21),(R Z2354 u42 42),Z3252⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3546,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z970,Z4083,Z970,Z970⟩,Z1758,Z2617⟩,⟨⟨Z354,Z3763,Z354,Z354⟩,⟨Z1129,(R Z4150 u56 56),Z1129,Z1129⟩,(R u101 Z1940 101),Z2806⟩,⟨⟨Z561,Z3925,Z561,Z561⟩,(R Z1338 u122 122),(R Z2195 u44 44),(R u57 Z3003 57)⟩,⟨⟨Z782,Z4015,Z782,Z782⟩,Z1518,Z2377,(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3601,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1010 u28 28),Z4101,(R Z1010 u28 28),(R Z1010 u28 28)⟩,Z1810,Z2656⟩,⟨⟨(R u65 Z447 65),Z3818,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 Z1169 85),Z4166,(R u85 Z1169 85),(R u85 Z1169 85)⟩,(R u101 Z1995 101),Z2858⟩,⟨⟨Z618,Z3943,Z618,Z618⟩,Z1384,(R u108 Z2262 108),(R u121 Z3041 121)⟩,⟨⟨Z815,Z4033,Z815,Z815⟩,Z1582,Z2412,Z3339⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3644,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1037,(R Z4117 u42 42),Z1037,Z1037⟩,(R u37 Z1875 37),Z2689⟩,⟨⟨Z501,Z3864,Z501,Z501⟩,Z1219,Z2051,(R u57 Z2918 57)⟩,⟨⟨Z677,Z3961,Z677,Z677⟩,Z1431,(R u37 Z2291 37),(R u121 Z3150 121)⟩,⟨⟨Z896,Z4051,Z896,Z896⟩,Z1605,(R u64 Z2438 64),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3508,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z936,Z4071,Z936,Z936⟩,(R u101 (R u65 Z1698 65) 101),Z2583⟩,⟨⟨Z308,Z3741,Z308,Z308⟩,⟨(R u21 Z1077 21),Z4138,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u37 Z1909 37),(R Z2777 u56 56)⟩,⟨⟨Z538,Z3908,Z538,Z538⟩,(R Z1282 u81 81),Z2152,(R u121 Z2943 121)⟩,⟨⟨Z748,Z3987,Z748,Z748⟩,(R u85 Z1488 85),Z2361,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3563,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z980,Z4087,Z980,Z980⟩,Z1765,Z2630⟩,⟨⟨Z402,Z3780,Z402,Z402⟩,⟨(R u21 Z1133 21),(R Z4154 u56 56),(R u21 Z1133 21),(R u21 Z1133 21)⟩,(R u37 Z1959 37),(R Z2830 u56 56)⟩,⟨⟨Z567,Z3930,Z567,Z567⟩,Z1352,(R u108 Z2250 108),(R u57 Z3013 57)⟩,⟨⟨Z789,Z4021,Z789,Z789⟩,Z1553,Z2386,(R u64 (R Z3288 u56 56) 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3610,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1015 u28 28),(R Z4105 u36 36),(R Z1015 u28 28),(R Z1015 u28 28)⟩,Z1817,Z2676⟩,⟨⟨Z459,Z3823,Z459,Z459⟩,Z1182,(R u101 Z1999 101),Z2892⟩,⟨⟨Z634,Z3948,Z634,Z634⟩,Z1391,(R u108 Z2266 108),(R u108 Z3098 108)⟩,⟨⟨Z820,(R Z4038 u36 36),Z820,Z820⟩,Z1586,Z2418,Z3375⟩⟩,⟨⟨⟨Z180,Z3663,Z180,Z180⟩,⟨Z1041,(R Z4121 u42 42),Z1041,Z1041⟩,(R u37 Z1882 37),Z2693⟩,⟨⟨Z505,Z3874,Z505,Z505⟩,Z1224,Z2056,(R u57 Z2922 57)⟩,⟨⟨Z694,Z3966,Z694,Z694⟩,Z1435,(R u101 Z2310 101),(R u64 Z3174 64)⟩,⟨⟨Z901,Z4055,Z901,Z901⟩,(R Z1627 u28 28),(R u108 Z2468 108),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3515,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z946,(R Z4075 u56 56),Z946,Z946⟩,Z1731,(R Z2591 u122 122)⟩,⟨⟨Z332,Z3753,Z332,Z332⟩,⟨(R u21 Z1083 21),Z4142,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u37 Z1915 37),Z2793⟩,⟨⟨Z550,Z3916,Z550,Z550⟩,(R Z1310 u28 28),(R Z2168 u122 122),(R u57 Z2950 57)⟩,⟨⟨Z771,Z3997,Z771,Z771⟩,Z1503,Z2367,Z3263⟩⟩,⟨⟨⟨Z88,Z3570,Z88,Z88⟩,⟨(R Z986 u81 81),Z4091,(R Z986 u81 81),(R Z986 u81 81)⟩,(R Z1788 u36 36),Z2642⟩,⟨⟨Z406,Z3789,Z406,Z406⟩,⟨(R u21 Z1144 21),Z4158,(R u21 Z1144 21),(R u21 Z1144 21)⟩,(R u37 Z1970 37),Z2840⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z3934,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R Z1363 u28 28),(R u108 Z2254 108),(R u121 Z3027 121)⟩,⟨⟨Z794,Z4025,Z794,Z794⟩,Z1565,Z2391,Z3321⟩⟩,⟨⟨⟨Z139,Z3619,Z139,Z139⟩,⟨Z1023,(R Z4109 u36 36),Z1023,Z1023⟩,(R u108 Z1855 108),Z2680⟩,⟨⟨Z470,Z3841,Z470,Z470⟩,Z1194,Z2020,(R Z2906 u128 128)⟩,⟨⟨Z648,Z3952,Z648,Z648⟩,Z1422,(R u108 Z2271 108),(R u57 Z3118 57)⟩,⟨⟨Z826,Z4042,Z826,Z826⟩,Z1591,Z2427,Z3386⟩⟩,⟨⟨⟨Z189,Z3679,Z189,Z189⟩,⟨(R u21 Z1048 21),Z4125,(R u21 Z1048 21),(R u21 Z1048 21)⟩,(R u101 Z1890 101),Z2700⟩,⟨⟨Z513,Z3881,Z513,Z513⟩,Z1228,(R u57 Z2076 57),(R u57 Z2926 57)⟩,⟨⟨(R Z718 u94 94),Z3971,(R Z718 u94 94),(R Z718 u94 94)⟩,Z1440,(R u101 Z2317 101),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨Z920,Z4059,Z920,Z920⟩,(R Z1653 u94 94),(R u57 Z2490 57),Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3522,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z962,(R Z4079 u36 36),Z962,Z962⟩,Z1752,Z2604⟩,⟨⟨Z346,Z3758,Z346,Z346⟩,⟨(R u85 Z1106 85),Z4146,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u101 Z1936 101),Z2797⟩,⟨⟨Z557,Z3920,Z557,Z557⟩,Z1317,(R Z2191 u44 44),Z2999⟩,⟨⟨Z777,Z4006,Z777,Z777⟩,Z1512,Z2372,(R u64 Z3270 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3577,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z992,Z4097,Z992,Z992⟩,Z1799,Z2646⟩,⟨⟨(R u65 Z434 65),Z3813,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 Z1159 85),(R Z4162 u56 56),(R u85 Z1159 85),(R u85 Z1159 85)⟩,(R u101 Z1985 101),Z2850⟩,⟨⟨(R u108 Z604 108),Z3938,(R u108 Z604 108),(R u108 Z604 108)⟩,Z1367,(R u108 Z2258 108),(R u121 Z3037 121)⟩,⟨⟨Z806,Z4029,Z806,Z806⟩,Z1572,Z2400,Z3325⟩⟩,⟨⟨⟨Z152,Z3635,Z152,Z152⟩,⟨Z1030,(R Z4113 u36 36),Z1030,Z1030⟩,(R u108 Z1864 108),Z2684⟩,⟨⟨(R Z484 u42 42),Z3860,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1215,Z2043,(R Z2911 u128 128)⟩,⟨⟨(R Z669 u69 69),(R Z3957 u56 56),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1426,(R u108 Z2275 108),(R u121 Z3137 121)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4047,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1597,Z2432,Z3399⟩⟩,⟨⟨⟨Z284,Z3716,Z284,Z284⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4130,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u101 Z1895 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z518,Z3891,Z518,Z518⟩,(R u57 Z1245 57),(R u121 Z2096 121),(R u121 Z2935 121)⟩,⟨⟨(R Z722 u94 94),Z3976,(R Z722 u94 94),(R Z722 u94 94)⟩,Z1445,Z2333,Z3211⟩,⟨⟨Z924,Z4063,Z924,Z924⟩,(R Z1657 u128 128),Z2560,Z3463⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
