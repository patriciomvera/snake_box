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
private def s2728368 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 14228373534) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 101716168319113) (lf 1679437) (lf 958515)) (node (node (lf 9961593105863934074886) (lf 15772074038) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3691421747) (lf 14967038151) (lf 139105000063196)) (node (node (lf 7896026205551489900678) (lf 15772336214) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1532083) (lf 123710025097375) (lf 3424565)) (node (lf 106113677893777) (lf 106115288670369) (lf 136904835915945) (lf 3219847))) (node (node (node (lf 10000343173) (lf 14362001443) (lf 10000343173) (lf 10000343173)) (lf 7315267629) (lf 5436465223) (lf 1859763)) (node (node (lf 1204243) (lf 138551351017536) (lf 1204243) (lf 1204243)) (lf 101716973740181) (lf 16711852233) (lf 8389599329)) (node (node (lf 87421711769747) (lf 16107995236) (lf 87421711769747) (lf 87421711769747)) (lf 16980123805) (lf 15101206689) (lf 3178821)) (node (lf 29139809902597) (lf 125908377215173) (lf 1007723) (lf 15771762704))) (node (node (node (lf 10134560903) (lf 123156577386536) (lf 10134560903) (lf 10134560903)) (lf 7449600047) (lf 1513254010252525584) (lf 8523800631)) (node (node (lf 29139004465157) (lf 1966275) (lf 29139004465157) (lf 29139004465157)) (lf 101717107859607) (lf 9224371956933029675162) (lf 3383707)) (node (node (lf 1302559) (lf 16644964472) (lf 1302559) (lf 1302559)) (lf 69823216705591) (lf 1062977070778040484) (lf 3539287)) (node (lf 1026919682631049348) (lf 127008023060679) (lf 139104127590573) (lf 125354526933016))) (node (node (node (lf 92919001325703) (lf 125356405981236) (lf 92919001325703) (lf 92919001325703)) (lf 35737416572945) (lf 14698586323) (lf 16712016057)) (node (node (lf 47830433718279) (lf 16913072252) (lf 47830433718279) (lf 47830433718279)) (lf 106115288703145) (lf 139103053717661) (lf 3178789)) (node (lf 53328528793625) (lf 140200551866527) (lf 9076843046387410583718) (lf 3342701)) (node (lf 127005875364007) (lf 14027399305) (lf 9372026984762365821102) (lf 117658213859356)))) (node (node (node (node (lf 1204359) (lf 126454441230366) (lf 1204359) (lf 1204359)) (lf 8560118005452542083208) (lf 7315628109) (lf 811091)) (node (node (lf 113810124972175) (lf 139650191573046) (lf 113810124972175) (lf 113810124972175)) (lf 3691405331) (lf 14430150857) (lf 1148555360443678942)) (node (node (lf 1261025489527685140) (lf 139652339056726) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 16845889723) (lf 140202699579599) (lf 3359031)) (node (lf 123705863905425) (lf 581699) (lf 132506789388457) (lf 3383707))) (node (node (node (lf 13221601413) (lf 1925155) (lf 13221601413) (lf 13221601413)) (lf 1450157) (lf 14027448519) (lf 8121131109)) (node (node (lf 12013707411) (lf 1736771) (lf 12013707411) (lf 12013707411)) (lf 101716973625493) (lf 15101141145) (lf 1729451534465302592)) (node (node (lf 837756402579759250) (lf 15772467302) (lf 837756402579759250) (lf 837756402579759250)) (lf 864793395117523100) (lf 15504023779) (lf 3227975)) (node (lf 55528894275589) (lf 117111747289221) (lf 2056427) (lf 86871619387416))) (node (node (node (lf 11208351879) (lf 16107503656) (lf 11208351879) (lf 11208351879)) (lf 16040468655) (lf 132505178595473) (lf 17114800375)) (node (node (lf 117110136283283) (lf 16913031292) (lf 117110136283283) (lf 117110136283283)) (lf 9076626847213796245654) (lf 123709890978005) (lf 3178773)) (node (node (lf 122606352326807) (lf 139654620758136) (lf 122606352326807) (lf 122606352326807)) (lf 96114251527134608856825886) (lf 1892455) (lf 3490145)) (node (lf 56628540153895) (lf 127008023044231) (lf 13503516619794991923246) (lf 136349643374616))) (node (node (node (lf 110512261111941) (lf 136351522422836) (lf 110512261111941) (lf 110512261111941)) (lf 132503030849705) (lf 8043744303020015894674) (lf 114248139091603012690067514)) (node (node (lf 47832447049751) (lf 15302557796) (lf 47832447049751) (lf 47832447049751)) (lf 136901614280873) (lf 1826911) (lf 3408169)) (node (lf 35736342732825) (lf 140200551768223) (lf 66527500755045) (lf 3391859)) (node (lf 1035927981531652230) (lf 745551) (lf 132507192107185) (lf 10469859356)))) (node (node (node (node (lf 1089541) (lf 138549069316126) (lf 1089541) (lf 1089541)) (lf 1433773) (lf 14027432077) (lf 2056439)) (node (node (lf 927837191354310790) (lf 14228652096) (lf 927837191354310790) (lf 927837191354310790)) (lf 12282388627) (lf 16711950551) (lf 1148553160883421374)) (node (node (lf 10805780631) (lf 15772418144) (lf 10805780631) (lf 10805780631)) (lf 16980123835) (lf 8265145767599913156766) (lf 3522871)) (node (lf 8264866511433774596240) (lf 1630403) (lf 136905372803273) (lf 3342721))) (node (node (node (lf 7231862348606289805445) (lf 17046683683) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906218149) (lf 16040714439) (lf 7852564533)) (node (node (lf 14161240211) (lf 15033172035) (lf 14161240211) (lf 14161240211)) (lf 34638307680295) (lf 1117010369560772760) (lf 3195139)) (node (node (lf 51129237069845) (lf 139653412798566) (lf 51129237069845) (lf 51129237069845)) (lf 1135009372759752860) (lf 107598678076773038304280612) (lf 3293515)) (node (lf 99517145063557) (lf 8412634141899923931268) (lf 13429788191944845393964) (lf 100065759117336))) (node (node (node (lf 13356032135) (lf 100067638165556) (lf 13356032135) (lf 13356032135)) (lf 12819226767) (lf 132505178546321) (lf 17114783975)) (node (node (lf 117110136283269) (lf 14362935382) (lf 117110136283269) (lf 117110136283269)) (lf 101717107974313) (lf 139103053766813) (lf 3490073)) (node (lf 8191210140627843072142) (lf 106115691372719) (lf 108203214782563847118798886) (lf 3391845)) (node (lf 88859811084653856798556166) (lf 8486466157489704943750) (lf 132507192058031) (lf 92369446043676))) (node (node (node (lf 9887797121270329483268) (lf 12214362166) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 106114751766697) (lf 990909030104334484) (lf 17114816731)) (node (node (lf 100615582834823) (lf 1966292) (lf 100615582834823) (lf 100615582834823)) (lf 136901614182553) (lf 53332690001951) (lf 3162411)) (node (lf 53330676293661) (lf 1441187619047604256) (lf 132506789404901) (lf 3408249)) (node (lf 57727112241161) (lf 1794253) (lf 1085498367919587504) (lf 139648446742556)))) (node (node (node (node (lf 2483200005) (lf 12885426211) (lf 2483200005) (lf 2483200005)) (lf 1925295) (lf 15906611405) (lf 2056419)) (node (node (lf 7674638247921714299016) (lf 126456722931776) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1387172460461703204) (lf 16711868569) (lf 8523849793)) (node (node (lf 1269787) (lf 139653010145376) (lf 1269787) (lf 1269787)) (lf 12953493661) (lf 12986944728738600452128) (lf 3408193)) (node (lf 417827) (lf 1459208065340948484) (lf 9150634525732254580904) (lf 13422952464))) (node (node (node (lf 4764852231) (lf 13087604776) (lf 4764852231) (lf 4764852231)) (lf 3288719399) (lf 16040714383) (lf 8121147479)) (node (node (lf 29138736029715) (lf 15435874371) (lf 29138736029715) (lf 29138736029715)) (lf 11437512780695877238806) (lf 16846135515) (lf 3326211)) (node (node (lf 10805813403) (lf 16912449643) (lf 10805813403) (lf 10805813403)) (lf 35738356211759) (lf 130307497681061) (lf 3359063)) (node (lf 125905692565637) (lf 56630687883271) (lf 139104396091597) (lf 13423018008))) (node (node (node (lf 22541666164741) (lf 13423247412) (lf 22541666164741) (lf 22541666164741)) (lf 1450033) (lf 6107619411) (lf 16577781943)) (node (node (lf 47830433718291) (lf 1638507) (lf 47830433718291) (lf 47830433718291)) (lf 106115288719513) (lf 123709890863261) (lf 3522845)) (node (lf 35736342749213) (lf 140200686117039) (lf 131407143297191) (lf 3457383)) (node (lf 100616656707719) (lf 14027399365) (lf 140203773452495) (lf 10469531676))) (node (node (node (lf 112710479126669) (lf 117659958689846) (lf 112710479126669) (lf 112710479126669)) (lf 132504104607913) (lf 12617996332616565440534) (lf 2072701)) (node (node (lf 118208171532423) (lf 123159664394326) (lf 118208171532423) (lf 118208171532423)) (lf 9150449853405433495704) (lf 140202833862875) (lf 3326251)) (node (lf 106113677910173) (lf 106115691389089) (lf 136905372803303) (lf 3506553)) (node (lf 10920940892388331913224) (lf 1925327) (lf 1085497268139327664) (lf 105563719991326))))) (node (node (node (node (node (lf 1106053) (lf 117658348077086) (lf 1106053) (lf 1106053)) (lf 6789194545579406164104) (lf 5436448837) (lf 974931)) (node (node (lf 87420906365063) (lf 16107618358) (lf 87420906365063) (lf 87420906365063)) (lf 3959857203) (lf 14967038103) (lf 2089087)) (node (node (lf 1253401) (lf 16107880534) (lf 1253401) (lf 1253401)) (lf 1532059) (lf 140202833862815) (lf 3473717)) (node (lf 123705863938193) (lf 869299194036617376) (lf 128108608430249) (lf 3391869))) (node (node (node (lf 11074084997) (lf 15033172003) (lf 11074084997) (lf 11074084997)) (lf 7315234853) (lf 6375989319) (lf 1728691)) (node (node (lf 1543675923) (lf 139650862661696) (lf 1543675923) (lf 1543675923)) (lf 12148170917) (lf 14295834777) (lf 8389599297)) (node (node (lf 102815008792731) (lf 136354743648356) (lf 102815008792731) (lf 102815008792731)) (lf 16980025517) (lf 1013431976714698912) (lf 3227973)) (node (lf 55528894308389) (lf 117111478853765) (lf 1941739) (lf 136349106503696))) (node (node (node (lf 11208302727) (lf 125355600674856) (lf 11208302727) (lf 11208302727)) (lf 7449468943) (lf 123709085573321) (lf 7986798679)) (node (node (lf 10182728842672787832836) (lf 16643981379) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 7010591510958326464662) (lf 1810525) (lf 3178761)) (node (node (lf 86441664234464075638292494) (lf 16913399932) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 34638307647519) (lf 1044961022799544484) (lf 3318163)) (node (lf 1368103) (lf 118210990497927) (lf 9298240007368015970476) (lf 126454038577176))) (node (node (node (lf 110512261111943) (lf 126455917625396) (lf 110512261111943) (lf 110512261111943)) (lf 11215841098488869093392) (lf 14295916691) (lf 136905708339384)) (node (node (lf 47832447000599) (lf 17047289982) (lf 47832447000599) (lf 47832447000599)) (lf 106115288703129) (lf 139103053652125) (lf 3309861)) (node (lf 53328528793617) (lf 105015642808479) (lf 9076870068535266164902) (lf 3211631)) (node (lf 127005875298439) (lf 8560226109437932765320) (lf 9372022478413690945710) (lf 123155772080156)))) (node (node (node (node (lf 1597575) (lf 15771877406) (lf 1597575) (lf 1597575)) (lf 8560118009301034123400) (lf 7315496973) (lf 811059)) (node (node (lf 113811198828687) (lf 12885450816) (lf 113811198828687) (lf 113811198828687)) (lf 12282405043) (lf 16711868629) (lf 1148555360443678910)) (node (node (lf 1261021641035644936) (lf 125359358771296) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12550824091) (lf 140202699579551) (lf 3408183)) (node (lf 123708011454617) (lf 680003) (lf 136904835899593) (lf 3539327))) (node (node (node (lf 11074183301) (lf 1966115) (lf 11074183301) (lf 11074183301)) (lf 15906250925) (lf 14966989007) (lf 8121131061)) (node (node (lf 10403111059) (lf 1736899) (lf 10403111059) (lf 10403111059)) (lf 12148056213) (lf 16711753881) (lf 1729451534465105984)) (node (node (lf 981886983952629915) (lf 16108011622) (lf 981886983952629915) (lf 981886983952629915)) (lf 1135012671697354924) (lf 1053968771944571074) (lf 3342663)) (node (lf 88253503491431971867082756) (lf 125907840311429) (lf 1941613) (lf 10200834072))) (node (node (node (lf 13355835527) (lf 136350717116456) (lf 13355835527) (lf 13355835527)) (lf 12819226791) (lf 132505178579145) (lf 16712130791)) (node (node (lf 117110136316053) (lf 17046683715) (lf 117110136316053) (lf 117110136316053)) (lf 9076653869361651826838) (lf 139103322218715) (lf 3375385)) (node (node (lf 122606352326799) (lf 139654889193596) (lf 122606352326799) (lf 122606352326799)) (lf 106115691405495) (lf 57731273252903) (lf 3514795)) (node (lf 56627600613383) (lf 7896134315035445444742) (lf 13503584176538449985582) (lf 138548666662936))) (node (node (node (lf 110512261177481) (lf 138550545711156) (lf 110512261177481) (lf 110512261177481)) (lf 106114751783057) (lf 14832804051) (lf 17114833147)) (node (node (lf 47832446984199) (lf 15436775526) (lf 47832446984199) (lf 47832446984199)) (lf 136901614280857) (lf 53332690034775) (lf 3457321)) (node (lf 53328528777241) (lf 7084410014100092207262) (lf 57731273498665) (lf 3539315)) (node (lf 1384489) (lf 12175328519692063703106) (lf 132507192074417) (lf 16107405340)))) (node (node (node (node (lf 1409359877) (lf 139648580960286) (lf 1409359877) (lf 1409359877)) (lf 1532077) (lf 14832738501) (lf 2023651)) (node (node (lf 1187857) (lf 117660629778496) (lf 1187857) (lf 1187857)) (lf 837769598330101906) (lf 15101255833) (lf 9408965512754617893054)) (node (node (lf 12416393365) (lf 16107962464) (lf 12416393365) (lf 12416393365)) (lf 16980074677) (lf 9371950412022486253726) (lf 3211583)) (node (lf 8265006124671624773784) (lf 1728707) (lf 136905372803241) (lf 85771570872336))) (node (node (node (lf 1105927) (lf 98967321215016) (lf 1105927) (lf 1105927)) (lf 1941677) (lf 13893165199) (lf 2023543)) (node (node (lf 7748434236364146507923) (lf 15033983072) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11437260579116744491030) (lf 1117015867253129368) (lf 3227907)) (node (node (lf 10478164982626875818004) (lf 1966315) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1135012671294636188) (lf 107598678058756990325784612) (lf 3342667)) (node (lf 125906229469349) (lf 8412670172895966150788) (lf 139104396091621) (lf 105563317338136))) (node (node (node (lf 1122313) (lf 105565196386356) (lf 1122313) (lf 1122313)) (lf 16040583343) (lf 132506252353681) (lf 17114783959)) (node (node (lf 6641530511650192507012) (lf 15034024032) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 101717107974297) (lf 123709890928845) (lf 3522841)) (node (lf 8191210140077751713934) (lf 106115691372703) (lf 108203214755541699262988326) (lf 3457381)) (node (lf 100617059377319) (lf 13490512069) (lf 140203907735759) (lf 98966515908636))) (node (node (node (lf 86321394720901) (lf 13087719478) (lf 86321394720901) (lf 86321394720901)) (lf 132503030833321) (lf 1761367) (lf 17114816699)) (node (node (lf 100615985488019) (lf 16644735096) (lf 100615985488019) (lf 100615985488019)) (lf 7084382990303170461848) (lf 69825498701855) (lf 3195179)) (node (lf 53328528744465) (lf 12953575609) (lf 136904835916005) (lf 3424633)) (node (lf 10920940892388331929636) (lf 1925325) (lf 8892402629997261095088) (lf 92369580261406)))) (node (node (node (node (lf 4630683653) (lf 1597475) (lf 4630683653) (lf 4630683653)) (lf 128655344124076) (lf 15906480269) (lf 2056403)) (node (node (lf 7674638256168252850316) (lf 15772155968) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1387172460461703188) (lf 15101239497) (lf 8523817057)) (node (node (lf 17044376608787) (lf 126459138850916) (lf 17044376608787) (lf 17044376608787)) (lf 16980123829) (lf 15101321377) (lf 3440961)) (node (lf 1351717) (lf 117111747322053) (lf 893035) (lf 14228258832))) (node (node (node (lf 2617434119) (lf 13423149096) (lf 2617434119) (lf 2617434119)) (lf 7449485359) (lf 8781650092566125265038) (lf 8121147447)) (node (node (lf 15944596496389) (lf 15436636262) (lf 15944596496389) (lf 15944596496389)) (lf 11437512784544503480342) (lf 14967070931) (lf 3350935)) (node (node (lf 10805813397) (lf 16913358972) (lf 10805813397) (lf 10805813397)) (lf 35738356211743) (lf 130307766132901) (lf 3408215)) (node (lf 125906229436549) (lf 12027736546106338197510) (lf 139104396091565) (lf 14228324376))) (node (node (node (lf 22541666230281) (lf 14228553780) (lf 22541666230281) (lf 22541666230281)) (lf 35737416622121) (lf 5839151123) (lf 9372063017957162926262)) (node (node (lf 30238650343447) (lf 1925320) (lf 30238650343447) (lf 30238650343447)) (lf 136902151184567) (lf 139103322218653) (lf 3408159)) (node (lf 53328528793629) (lf 140200686117023) (lf 9076870068535266394310) (lf 3539303)) (node (lf 127005875314855) (lf 15638012101) (lf 140203773452463) (lf 13087506460))) (node (node (node (lf 112710479093893) (lf 123157516910646) (lf 112710479093893) (lf 112710479093893)) (lf 132503030800529) (lf 12618104422856248672278) (lf 14020088513050675347548)) (node (node (lf 7895918115861830975622) (lf 125358687682646) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1531963) (lf 123710025195679) (lf 3211569)) (node (lf 106113677910169) (lf 12953526449) (lf 132506789404873) (lf 3539321)) (node (lf 101716168335525) (lf 1794243) (lf 974965) (lf 10603749406))))) (node (node (node (node (node (lf 1204357) (lf 123155906297886) (lf 1204357) (lf 1204357)) (lf 8560118009301034123428) (lf 6241755205) (lf 974899)) (node (node (lf 113809185431687) (lf 136351656640566) (lf 113809185431687) (lf 113809185431687)) (lf 3557187603) (lf 9076798001593970114710) (lf 69826438225983)) (node (node (lf 10330320810210796666888) (lf 136353804124246) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 2056379) (lf 140202699612375) (lf 3506485)) (node (lf 123708011454621) (lf 1597507) (lf 136905372803301) (lf 3416479))) (node (node (node (lf 13221568645) (lf 15301640227) (lf 13221568645) (lf 13221568645)) (lf 7315234829) (lf 7449731143) (lf 1126035161941164210)) (node (node (lf 5570207763) (lf 1638467) (lf 5570207763) (lf 5570207763)) (lf 12416622757) (lf 16711852185) (lf 8389402689)) (node (node (lf 120407194837147) (lf 138553766936676) (lf 120407194837147) (lf 120407194837147)) (lf 16980025501) (lf 1859683) (lf 3293509)) (node (lf 55528088969221) (lf 125907571875973) (lf 1958123) (lf 138548129792016))) (node (node (node (lf 13355786375) (lf 126455112319016) (lf 13355786375) (lf 13355786375)) (lf 11879702695) (lf 132505178595529) (lf 7986798647)) (node (node (lf 99516071190675) (lf 16644595832) (lf 99516071190675) (lf 99516071190675)) (lf 9076653869361651925158) (lf 68725987057741) (lf 3244301)) (node (node (lf 86441664369572614550798358) (lf 17047617662) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 69823216672815) (lf 1062975421309026468) (lf 3375457)) (node (lf 30239724216359) (lf 127007083520135) (lf 9298226494919463764140) (lf 15771828248))) (node (node (node (lf 110510650499205) (lf 15772057652) (lf 110510650499205) (lf 110510650499205)) (lf 106114751783081) (lf 14698602707) (lf 8523833403)) (node (node (lf 30238650327059) (lf 14363033686) (lf 30238650327059) (lf 30238650327059)) (lf 136902151184565) (lf 8265136760400524181660) (lf 3309863)) (node (lf 53330676293663) (lf 140200551833775) (lf 9076870067985174806694) (lf 3244399)) (node (lf 819750800968704134) (lf 647245) (lf 132507192107241) (lf 125354795368476)))) (node (node (node (node (lf 1597587) (lf 16107421726) (lf 1597587) (lf 1597587)) (lf 8560118009301034107016) (lf 14832771277) (lf 679987)) (node (node (lf 927828394321764486) (lf 13087801408) (lf 927828394321764486) (lf 927828394321764486)) (lf 12148170899) (lf 14430150809) (lf 1148555360443547838)) (node (node (lf 1261025489527685128) (lf 126458870415456) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12953542837) (lf 140202699514015) (lf 3473719)) (node (lf 123708011454609) (lf 811075) (lf 136904835899561) (lf 3211649))) (node (node (node (lf 13221666949) (lf 16643981347) (lf 13221666949) (lf 13221666949)) (lf 1417381) (lf 16040730831) (lf 8389566565)) (node (node (lf 14161207443) (lf 14362001475) (lf 14161207443) (lf 14161207443)) (lf 828761849185206420) (lf 1008923978503880856) (lf 3162371)) (node (node (lf 981886983818403986) (lf 136354877866086) (lf 981886983818403986) (lf 981886983818403986)) (lf 1135012671697354908) (lf 1876069) (lf 3162443)) (node (lf 88255274378863047984037892) (lf 125908377182341) (lf 68726792429645) (lf 92369177608216))) (node (node (node (lf 11208417415) (lf 138549740404776) (lf 11208417415) (lf 11208417415)) (lf 11745419407) (lf 132506252353741) (lf 16712130775)) (node (node (lf 117108525670533) (lf 17047249022) (lf 117108525670533) (lf 117108525670533)) (lf 9076653868811560468630) (lf 139103053766869) (lf 3408153)) (node (lf 7010483411371519295630) (lf 106115691405471) (lf 56631493189671) (lf 3539297)) (node (lf 56628540203047) (lf 8486430125394151096454) (lf 140203907735783) (lf 139648178307096))) (node (node (node (lf 7379382255801213173892) (lf 139650057355316) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 132504104607919) (lf 14295916693) (lf 16980599003)) (node (node (lf 100615582834835) (lf 1736811) (lf 100615582834835) (lf 100615582834835)) (lf 106115288604825) (lf 53332690001999) (lf 3506473)) (node (lf 35736342732817) (lf 1581121) (lf 66527500754985) (lf 3252619)) (node (lf 22542605918217) (lf 1695949) (lf 132507057856721) (lf 136349911810076)))) (node (node (node (node (lf 2483101701) (lf 12080021539) (lf 2483101701) (lf 2483101701)) (lf 1925293) (lf 15906480325) (lf 2023635)) (node (node (lf 26939175854089) (lf 123158187999296) (lf 26939175854089) (lf 26939175854089)) (lf 1482805) (lf 16711868617) (lf 8523849849)) (node (node (lf 12416458905) (lf 136354475212896) (lf 12416458905) (lf 12416458905)) (lf 16980074653) (lf 1843297) (lf 3309887)) (node (lf 303139) (lf 1859779) (lf 132506789159081) (lf 86871082516496))) (node (node (node (lf 2617319431) (lf 100066832859176) (lf 2617319431) (lf 2617319431)) (lf 15906218125) (lf 16040845519) (lf 8523817079)) (node (node (lf 1220629) (lf 15301640259) (lf 1220629) (lf 1220629)) (lf 11437512784544503578662) (lf 1794139) (lf 3252619)) (node (node (lf 10478164982626875817996) (lf 16643981419) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 1564735) (lf 107598678076771388835266596) (lf 3178833)) (node (lf 125905424130181) (lf 1630279) (lf 132507057823949) (lf 10201096216))) (node (node (node (lf 13745036271623) (lf 12080144436) (lf 13745036271623) (lf 13745036271623)) (lf 16040452239) (lf 8265082710607389065360) (lf 17114783927)) (node (node (lf 1237015) (lf 15302459492) (lf 1237015) (lf 1237015)) (lf 136901614297269) (lf 139103322218709) (lf 3244315)) (node (lf 1318945) (lf 140200686117047) (lf 128108608413863) (lf 3539301)) (node (lf 96218610196615) (lf 14027399367) (lf 140203907735727) (lf 100066027552796))) (node (node (node (lf 112709673787525) (lf 13423263798) (lf 112709673787525) (lf 112709673787525)) (lf 106114751766673) (lf 52232641470535) (lf 16846119099)) (node (node (lf 118209782145171) (lf 16913170556) (lf 118209782145171) (lf 118209782145171)) (lf 9150449853405433594008) (lf 52232909938719) (lf 3244331)) (node (lf 53330676293657) (lf 12953575601) (lf 128108608659657) (lf 3449251)) (node (lf 10920940888539839889416) (lf 1695939) (lf 1085498367919390896) (lf 98966650126366)))) (node (node (node (node (lf 4630814725) (lf 1638435) (lf 4630814725) (lf 4630814725)) (lf 1417261) (lf 8707854109071898083468) (lf 2056371)) (node (node (lf 7674638256168252850312) (lf 16107700288) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11363716796102272647188) (lf 16711950549) (lf 8523817025)) (node (node (lf 32437673631771) (lf 15301697636) (lf 32437673631771) (lf 32437673631771)) (lf 12953428125) (lf 123710025113761) (lf 3522881)) (node (lf 29140078370853) (lf 125907840344261) (lf 909419) (lf 117657408552976))) (node (node (node (lf 4764917767) (lf 14228455464) (lf 4764917767) (lf 4764917767)) (lf 4228243495) (lf 1712209) (lf 8523800679)) (node (node (lf 29139004497941) (lf 1925187) (lf 29139004497941) (lf 29139004497941)) (lf 101717107957927) (lf 14967070875) (lf 3514795)) (node (node (lf 10537312397) (lf 17046683755) (lf 10537312397) (lf 10537312397)) (lf 69823350956063) (lf 130307497435301) (lf 3473751)) (node (lf 810742502202318980) (lf 127007486189767) (lf 132507057627309) (lf 117657945423896))) (node (node (node (lf 9740061023700435124228) (lf 117659824472116) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 26941189333009) (lf 6107586579) (lf 2039929)) (node (node (lf 47830836387863) (lf 1966280) (lf 47830836387863) (lf 47830836387863)) (lf 101717107875993) (lf 139103053717709) (lf 3490079)) (node (lf 18144022437905) (lf 105015911309471) (lf 9076870068535266394278) (lf 3178861)) (node (lf 127004935774343) (lf 13490495625) (lf 131407143362735) (lf 13423050780))) (node (node (node (lf 918828892453707908) (lf 125356540198966) (lf 918828892453707908) (lf 918828892453707908)) (lf 132504104607889) (lf 12618104419007622332438) (lf 16980599021)) (node (node (lf 7896026205551489900690) (lf 126458199326806) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 4228341787) (lf 140202833862871) (lf 3375413)) (node (lf 106113677910161) (lf 12953526433) (lf 132506789404841) (lf 3187075)) (node (lf 101716705222823) (lf 1925339) (lf 958563) (lf 13087522846))))) (node (node (node (node (node (lf 1597573) (lf 125354929586206) (lf 1597573) (lf 1597573)) (lf 8560081976655523119240) (lf 7315497029) (lf 1007699)) (node (node (lf 96217938927759) (lf 138550679928886) (lf 96217938927759) (lf 96217938927759)) (lf 3959873587) (lf 15101255893) (lf 115457101795695841518534718)) (node (node (lf 10330320810210796666888) (lf 138552827412566) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12819325107) (lf 140202699612319) (lf 3522869)) (node (lf 106113677861009) (lf 565315) (lf 132506789388489) (lf 3539325))) (node (node (node (lf 11074117765) (lf 15435874339) (lf 11074117765) (lf 11074117765)) (lf 11879686309) (lf 5302181903) (lf 8389599349)) (node (node (lf 10134659219) (lf 1638595) (lf 10134659219) (lf 10134659219)) (lf 12416622741) (lf 16711950537) (lf 8120967233)) (node (node (lf 120409073901723) (lf 139653278580836) (lf 120409073901723) (lf 120409073901723)) (lf 16979959965) (lf 6913040483) (lf 3342661)) (node (lf 55528894341157) (lf 125908377247941) (lf 1925347) (lf 85772107743256))) (node (node (node (lf 10134610055) (lf 15771959336) (lf 10134610055) (lf 10134610055)) (lf 12819243183) (lf 132506252353743) (lf 7986667575)) (node (node (lf 117108525670547) (lf 16912449603) (lf 117108525670547) (lf 117108525670547)) (lf 9076653869361651925142) (lf 68725987057693) (lf 3293455)) (node (node (lf 86441664369572614550765582) (lf 138555109113976) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 69823216672799) (lf 1062977070777794724) (lf 3408225)) (node (lf 30239321546759) (lf 127008023109831) (lf 1957999) (lf 16107372568))) (node (node (node (lf 92919001325701) (lf 16107601972) (lf 92919001325701) (lf 92919001325701)) (lf 97318524493969) (lf 14698569875) (lf 8255135803)) (node (node (lf 47832446984211) (lf 15034122336) (lf 47832446984211) (lf 47832446984211)) (lf 101716973658265) (lf 9298167940976811278492) (lf 3375401)) (node (lf 18143888220177) (lf 140200551833759) (lf 1908841) (lf 3482023)) (node (lf 1035923583082487942) (lf 745549) (lf 132507192107217) (lf 126454307012636)))) (node (node (node (node (lf 106662426886276) (lf 136350046027806) (lf 106662426886276) (lf 106662426886276)) (lf 10994736881380318609442) (lf 15906513101) (lf 111830139851395718072385586)) (node (node (lf 927837190414786694) (lf 13423345728) (lf 927837190414786694) (lf 927837190414786694)) (lf 12550856883) (lf 15101255881) (lf 1148555359906676926)) (node (node (lf 1261025489527668744) (lf 15033262176) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12953542813) (lf 9371954918371161194702) (lf 3506487)) (node (lf 7084274890716363292816) (lf 1614019) (lf 128108474212521) (lf 3309953))) (node (node (node (lf 13221798021) (lf 16912449571) (lf 13221798021) (lf 13221798021)) (lf 11611185293) (lf 14966972615) (lf 8389566517)) (node (node (lf 12013756563) (lf 14362894422) (lf 12013756563) (lf 12013756563)) (lf 1499191) (lf 1117015867253227672) (lf 3187075)) (node (node (lf 1286173) (lf 138553901154406) (lf 1286173) (lf 1286173)) (lf 1135012671697289372) (lf 107598678076773038304280644) (lf 3244363)) (node (lf 125905692598437) (lf 7822338331541218279556) (lf 68726792429613) (lf 98966247473176))) (node (node (node (lf 13355901063) (lf 139649252048936) (lf 13355901063) (lf 13355901063)) (lf 16040452263) (lf 132506252353737) (lf 16712130743)) (node (node (lf 117110136348821) (lf 1736904) (lf 117110136348821) (lf 117110136348821)) (lf 106115288719541) (lf 121510733455517) (lf 3473689)) (node (lf 8191210140627843104918) (lf 140200686117051) (lf 108203214782563847118798918) (lf 3375461)) (node (lf 56628540137479) (lf 8486466154191170060422) (lf 132507192058063) (lf 86871887822876))) (node (node (node (lf 1155085) (lf 105565330604086) (lf 1155085) (lf 1155085)) (lf 132503030849681) (lf 14832804037) (lf 16980598971)) (node (node (lf 100615985504407) (lf 1925332) (lf 100615985504407) (lf 100615985504407)) (lf 136902151184553) (lf 69825498701911) (lf 3522857)) (node (lf 53328528777233) (lf 4362592305) (lf 66527500738601) (lf 3375481)) (node (lf 26940786663433) (lf 1679555) (lf 1085498367919587536) (lf 138548935098396)))) (node (node (node (node (lf 4630585349) (lf 12214255651) (lf 4630585349) (lf 4630585349)) (lf 1532079) (lf 13758931085) (lf 2023603)) (node (node (lf 6493974569610265067656) (lf 125357211287616) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1387137825643986964) (lf 14430052505) (lf 8523849825)) (node (node (lf 12416393353) (lf 138553498501216) (lf 12416393353) (lf 12416393353)) (lf 12953493677) (lf 6510338081) (lf 3375425)) (node (lf 319523) (lf 1613893) (lf 136904835670185) (lf 13087408144))) (node (node (node (lf 4764803079) (lf 105564391079976) (lf 4764803079) (lf 4764803079)) (lf 1433647) (lf 14966972559) (lf 8121147495)) (node (node (lf 15944596496403) (lf 15302418532) (lf 15944596496403) (lf 15944596496403)) (lf 11437512784544503578646) (lf 14967087323) (lf 3293443)) (node (node (lf 10478164982626875768844) (lf 16644923512) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 35738356244535) (lf 107598678076773038304034852) (lf 3244369)) (node (lf 125906229502117) (lf 56630687948871) (lf 132507057823917) (lf 13087473688))) (node (node (node (lf 22541666164743) (lf 13087703092) (lf 22541666164743) (lf 22541666164743)) (lf 8781505959783715618958) (lf 1728595) (lf 16577781975)) (node (node (lf 30238247673875) (lf 15436677222) (lf 30238247673875) (lf 30238247673875)) (lf 106115288719529) (lf 139103322218701) (lf 3490077)) (node (lf 18144022470681) (lf 106115691307167) (lf 127008828350631) (lf 3359079)) (node (lf 127005338443943) (lf 13490512009) (lf 132507191861423) (lf 105563585773596))) (node (node (node (lf 95118293082253) (lf 14228570166) (lf 95118293082253) (lf 95118293082253)) (lf 132504104607917) (lf 12618104422856248672326) (lf 9372081034554964132026)) (node (node (lf 100615985488007) (lf 17047388286) (lf 100615985488007) (lf 100615985488007)) (lf 9150418326558640242840) (lf 69825364418591) (lf 3309867)) (node (lf 88521357631633) (lf 12953575585) (lf 128108608659625) (lf 3473785)) (node (lf 10920940892388331929608) (lf 1794255) (lf 1085498367650955440) (lf 100066161770526)))) (node (node (node (node (lf 9463472261) (lf 1736739) (lf 9463472261) (lf 9463472261)) (lf 3288703013) (lf 1695823) (lf 1859795)) (node (node (lf 7674638256168252833928) (lf 136352327729216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1387172460461588500) (lf 15101239449) (lf 8523620417)) (node (node (lf 10404369013426501148690) (lf 15772450916) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 16980123821) (lf 15101304993) (lf 3547567)) (node (lf 55528357437477) (lf 112713432342661) (lf 876643) (lf 123154966773776))) (node (node (node (lf 4765048839) (lf 117659019165736) (lf 4765048839) (lf 4765048839)) (lf 7449468967) (lf 53331750395921) (lf 8523800663)) (node (node (lf 29138736029701) (lf 1966147) (lf 29138736029701) (lf 29138736029701)) (lf 105015777091751) (lf 14698569883) (lf 3547567)) (node (node (lf 8117288054694580748428) (lf 17047576702) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 34638576148511) (lf 1062977070778040516) (lf 3490135)) (node (lf 1026915284316102788) (lf 113812943986823) (lf 139104127590605) (lf 123155503644696))) (node (node (node (lf 110510650499207) (lf 123157382692916) (lf 110510650499207) (lf 110510650499207)) (lf 35737416605737) (lf 14430150867) (lf 1693419988264583272)) (node (node (lf 30238247673863) (lf 16644636792) (lf 30238247673863) (lf 30238247673863)) (lf 136901614297257) (lf 121510330736797) (lf 3522847)) (node (lf 35736342749209) (lf 140200551866551) (lf 8781695141208057757862) (lf 3195245)) (node (lf 100617059360903) (lf 15638077641) (lf 8855513644349823500462) (lf 14228357148))) (node (node (node (lf 1171471) (lf 126456051843126) (lf 1171471) (lf 1171471)) (lf 1466419) (lf 12618104422856248573974) (lf 16980484317)) (node (node (lf 7896026202252887867526) (lf 14362173526) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1564859) (lf 140202833862863) (lf 3391797)) (node (lf 123708011454623) (lf 12953460897) (lf 136904835915977) (lf 3195259)) (node (lf 101716168335497) (lf 1053962173398220994) (lf 958547) (lf 13423067166))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb2a2d0c5a10cd1 0xb1a161c2c30c2e 0xd6410d42cb8516 0x1e143a84669869e) (w 0x11fc30184788ea3 0x1b2c360873908f3 0x180e278810d08ff 0x1ce24a6c4f108f1)) (q (w 0x182c15c47398f12 0x1e24384494f8aa6 0x1e0a4a9c6cb12a3 0x71415a47838f0a) (w 0x1bd40d6820f068a 0x1acc35786b50dc2 0x255632080010d5a 0x1572047c255011d))) (q (q (w 0x2624abc6170c42 0x2161ff807d010a 0x256630a861b0d11 0x11ec4adc7390d95) (w 0x1814306847a92bb 0x258614082b692bf 0x19ac340496381d2 0x259e05e829a92cb)) (q (w 0x25324b4c60d0bfe 0x16cc474494d81ba 0x1a024b5c8f111ea 0xd5c10d496d8c22) (w 0x149c2a7496f869a 0x2164250885a92e3 0x1284448497390d2 0x25de44f8975911e)))) (q (q (q (w 0x25e625284ab119d 0x25e446f84a311e5 0x1ee425087ba92f7 0x25fe4bd87c912fb) (w 0x260642c84a310b5 0x259238cc7850e31 0x227444b89838b66 0x21344c18842930b)) (q (w 0x20124c3c849109e 0x212a4c4c18b02f6 0x239a175c2e705d6 0x233a4c5c8d30946) (w 0x262c4c6c4a9093e 0x1c063ba87009317 0x1cf24c7c35b0d19 0x1bf24c8c7590ece))) (q (q (w 0xd9c163499392a2 0x128c44849958caa 0xb744374997911e 0xbb441a42dd906e) (w 0x1d2216ec2dd05b2 0x1c6437f47498e96 0x21ba38cc29706e2 0x21a24cac8a3132a)) (q (w 0xbae175883305e2 0xbc643a84a310ed 0x1c5a4ccc5691215 0x1c0414f499b92a2) (w 0x1c641b886010e36 0x9c6138821a8e03 0x1c66477866911ed 0xa724cec7090569))))) (q (q (q (q (w 0x180414b499f8502 0x32c4794297853e 0x1af436b429f90d2 0x1bdc3a187308d7b) (w 0x86a36bc20f07d6 0x26862d287318baa 0x17c44d1c311063e 0xf0e1e1800e934b)) (q (w 0xe0a4d3c5d50be1 0x1be24d4c17b06b6 0x1dc237cc20f0d76 0xb1a4d5c6ff0f0a) (w 0x76416149ad8caa 0x182c29949af86a6 0x26ce31f89489363 0x3a4dac7850dfd))) (q (q (w 0x1d2c38248c5918a 0x26e6148800e936f 0x86a4ddc1d30585 0x1924331435f86be) (w 0x26fe1748662937b 0x8321e1c3910785 0x1dd43b949c184f2 0x1dd63c487568ee7)) (q (w 0x83a4e1c5b30be1 0x26e416446f78dee 0x26e60ed8659078a 0x3a4e2c2790705) (w 0x131c09b47fd8ffa 0x165413c820a938f 0xf1c1de88d09393 0x273635288909397)))) (q (q (q (w 0x150a25ec4bd0a1d 0x19d4312450f8742 0x27463358688939f 0x1aca4e9c0e90f51) (w 0x275600086f50eda 0x14fc2a182310b85 0xc4c191821a93af 0x276e140829893b3)) (q (w 0x1ee24eec28b0559 0x16fc29f49df8942 0x278e14082b493c3 0x279618a83270435) (w 0x2ca35cc6bb0d71 0xa3c31246bb851a 0x1cfe3a5873e93cf 0x68c0f949e98e1e))) (q (q (w 0x27b6147821a93d7 0x17c421485bd07fd 0x17ba4f7c3910bee 0xdaa4f8c5f70456) (w 0x120434849f385de 0x27de4f4847893eb 0x18924b1c64712c5 0xbbc1b58307860e)) (q (w 0x27c42e249f98496 0x27e433149fb8bde 0x1a2421785110976 0x12ee028824b03ca) (w 0x12ec33989f30cc5 0x12ee028824b03ca 0x7f44f786a51139 0x16a4338821b0cc6)))))) (q (q (q (q (q (w 0x23c24f9c05103ca 0x27e625083d50bee 0x198a4fec9ef0435 0x10bc1e589f903fa) (w 0xd6c1b089f30d12 0xe4412581e50976 0x12ee23980510a2a 0x27ce12281fd03c9)) (q (w 0x10bc1e5866313f2 0x1441c884bb0d22 0x17bc47844bb88e6 0x27e411584a107aa) (w 0x16a433983cb0436 0xe44348868b085e 0x27fc15f866293ff 0x192c23984bb03c2))) (q (q (w 0x155c2ac855500a2 0x19cc0fe89fc8977 0x23c434481e50ce2 0x120412582bf11de) (w 0x120602889f50916 0x9144fec6730435 0x10bc2fb89f10d12 0x240c25083cb0852)) (q (w 0x198c24088e51202 0x14432583910976 0xae2240c5590aaa 0xa0423c84bb93d2) (w 0x18fc27789e981c6 0x180e06e860293ff 0x23dc500c4a111c5 0x1b4a502c6971407)))) (q (q (q (w 0x122c46746d38d7e 0x2812504c3c1140f 0xc744b744818902 0x2502c1790706) (w 0x2672359c6b50d66 0x103c2e246b58d82 0x53a4cec5f10bee 0x16c08641238246)) (q (w 0x273e23289ce9417 0x28360f089ed058d 0x1c42377c6bf0ddd 0x75c10d47118d7e) (w 0x1afe35f8706941f 0x83a383c9d5041d 0xcd434946f58dea 0x1cbe39783ea93ab))) (q (q (w 0x279a508c30d0435 0x7f410d81e50cde 0x284e2fb89f1048a 0x141c092c1250981) (w 0x1e143664a158ce2 0xbbc33146ff8dfe 0x2be0578292942f 0x150250cc2d50595)) (q (w 0x5ac3eb45c18b82 0x254c0864a1b82ea 0x1abc356800092a7 0x1abe3b386ea8d5b) (w 0x12ec23e46eb8d9e 0x287e1aa868a943b 0x180a4fec5a913f9 0xcec15d460382c2))))) (q (q (q (q (w 0x19ac3454a218c8e 0xaec30282b29447 0xaee06e87f68567 0xf2c21485f71139) (w 0xe44448848b0942 0x12841e54a2580a2 0x28241c888e5144f 0x25124e5c0511396)) (q (w 0xf2c21485f70d3e 0x28944e5847313f2 0xe4412582451446 0x1554325855900a2) (w 0xc0c11983289397 0x1894235868113ca 0x10a42fb88dc9413 0x11cc1c889f90796))) (q (q (w 0x28962ac855500a2 0xcf40d180bd0e01 0x238c3ff88d50fba 0x28240a989e512e6) (w 0x17bc50985b30c36 0x288c15e82c111ba 0x5d412c81e5057e 0xb0434f884e8583)) (q (w 0xfe42198429085e 0x14541c884ad0796 0x79415f8a2308e6 0x1a7c47b42c180a2) (w 0x197416084a1067b 0x288c16a897d0aae 0x1444e581e5057e 0x192c2ac85550cc6)))) (q (q (q (w 0xb0632e8977144a 0x17dc4fc84290795 0x13bc4a245578722 0x191c21789e913a2) (w 0x27e444188670796 0x11cc2ab83b50722 0x76c17481fd0e03 0x156402881c30582)) (q (w 0x1554325866312fa 0xb0625088e483fb 0x155c48149cb8782 0x27a624588d08aaf) (w 0x7f44e589f9919e 0x155e380855683fb 0x155a380c2810571 0x272c46745578916))) (q (q (w 0x21dc42d88f713fe 0x7941258a230aae 0x285c17282db13e6 0x192c1da866303fa) (w 0x15642aa80510386 0x128446e41fd92fa 0x272e1d685428aaf 0x1a4a4ffc48111e9)) (q (w 0x2fc0874a0986ce 0x27fe0fe89fe9427 0x1b0636087090571 0x1c2636889b70535) (w 0x9fc16349b78bf6 0x289605a8470942f 0x28a641f84ef109d 0x28ae23182910c49))))))) (q (q (q (q (q (q (w 0x2ce06381210165 0x2382090c3610d25 0x7f60fe83bd0902 0x12061c8848b144d) (w 0x7f602889ff03fa 0x28723c4c7890dcd 0x19cc09049ff8c8e 0x284618b8a108243)) (q (w 0xcb619682130665 0x239a0fec97903f9 0x12041e58333894e 0x92c4fa8691085e) (w 0x2876028839103ca 0x27bc489849d11e1 0x289e2d4867113fa 0xf2a516c9930535))) (q (q (w 0x289c344842f094e 0x7f44f98a1d03ae 0xe442ac864b0aaa 0x10bc24088e700a2) (w 0x1444f98a270d12 0x15640fe8a1d03ae 0x239a513c64b0aaa 0x12444894a2f89fa)) (q (w 0x16a433889fd13de 0x289c2458a2f0d12 0x192c4f98a1d03ae 0x7f42ac855500a2) (w 0x129c4f889128923 0x27f421783cb07aa 0xafc4fa868b0d22 0xe44325849103c2)))) (q (q (q (w 0x7f42ac855500a2 0x12462aa864b0cc6 0x238c1de848111ed 0x1502248c49100a2) (w 0x1bbc0f94555882a 0x27d6305853093e7 0x103c2f84a1d853a 0x9340484a278bee)) (q (w 0xf1c1de84ac945f 0x11f4304854e9463 0xe0c1358a108a9f 0x28d6043809c9467) (w 0x192c2b985290ac1 0x1400180fa946f 0x28ee24d88de9473 0x233a51ec05b0f31))) (q (q (w 0x24ec5084a3f893a 0x3744004a418636 0xc3c18e821a9487 0x3744ca87f8861f) (w 0x144164499581aa 0x10c42f04a45809e 0x29263048552948f 0xe0a525c5290ab9)) (q (w 0xd441874a4d84da 0x9b41874a4f8706 0x16444994a51949e 0x1d9c3ac4a5391b6) (w 0x1d5e3c487568eb3 0x1e26467859111e1 0x241c4a584f71021 0x1d4e3b3875294ab))))) (q (q (q (q (w 0x25bc3b3c2450705 0x95a52bc3171422 0x295c4b7826b010e 0xb1252bc3171422) (w 0x292423e4a5983c2 0x19541aa82c49493 0x29762b688d694b7 0x23d252fc62711e9)) (q (w 0x18643454a618d2a 0x299631082ac94c7 0x299e2c3844f0bed 0x2534c41b00f9) (w 0x94c2fa46b98d72 0x2842535c26d0706 0xd445084a6d84da 0x32c4774a6f8706))) (q (q (w 0x29ce041809c94e3 0xab21afc36506bd 0x171c3454a758376 0x29e612782c494ef) (w 0x195433583650d16 0x29f6293855094f7 0xb2a52cc65914b1 0x8b41564a7f8cb2)) (q (w 0x2a0e18286249503 0xb0a38ec71f0e39 0x149c2a94a85848a 0xd5432a82ca950f) (w 0xa2c53d89d88597 0x2a2e4fe868a9513 0x3f6080800901f9 0x4060bf896f0705)))) (q (q (q (w 0x86a546c04d0589 0xcc2547c31f0622 0x1a2a548c211042e 0x2a141c14a938c3a) (w 0x1c7c36f4a8586a2 0x26ce31c89b28dbf 0x27f254ac6a311c1 0x2a5e348868d0baa)) (q (w 0x1a32536ca6d14dd 0x29be4fe821b06c2 0x1a3e34786110d21 0x28ba047c439011d) (w 0x16a433b44398092 0x178e2d285e28cef 0x177a1e8c39107a1 0xe441e645df8b4a))) (q (q (w 0x14ae1ca852a879b 0x11a21e5c3910795 0xe3c1d944698726 0xebe1c783ae8767) (w 0xf3a1d8c38f0761 0x16942f043cf8722 0x170e2d185c28bc3 0x28622e2c5a30b89)) (q (w 0xc2c05746918c9e 0xb2e16782ca815f 0x16c2185c5a5148d 0x65c0e845b18b36) (w 0xeee1c483ba83a3 0x172a0d5c1950355 0xe1c1cc45cb8b3a 0x17262ce85c88733)))))) (q (q (q (q (q (w 0x267a0d6c1950359 0x3dc4d7499f8c56 0x28660748a20935f 0x27ba506c6591419) (w 0x38c4ca4215842a 0x26e61c889b8932b 0x2124f7c17d14ad 0x6544aa40858016)) (q (w 0x1ade35b800092ab 0x83a000c6b10001 0x1bcc10746b18de2 0x1bc639683ea841f) (w 0x183a1f5c73307d5 0x1dac30746f38ed2 0x16863bf85a08c1f 0x1b42379c7850de5))) (q (q (w 0x1d2c36e46d18e96 0x1b6638f86d88dbb 0x1bc2358c77d0d61 0x1e043af46f18efa) (w 0x63c080008e3f 0x1682107c781041d 0x1db439145a18f02 0x1ca63b687288e47)) (q (w 0x1c92363c7430d8d 0x1d0c35b47258e86 0xfd61fa800e8d6f 0x3a1c9c393001d) (w 0x206c007438f871e 0xe161c2800e8e5b 0x3a1c8c391001d 0xfbc0074395872a)))) (q (q (q (w 0xfee1fd800e87df 0x3a399c839001d 0x229c0074743916e 0x1d7e455800e8e97) (w 0x3a3b4c88d001d 0x2334007476b9192 0x1df6460800e8edb 0x3a3bfc8af001d)) (q (w 0x22ec007478190e6 0x1ede3db800e8f0b 0x3a40dc8b3001d 0x1e5c007483990ae) (w 0x3e3ed800e8f2f 0xffa006c00d07fd 0x2c1ff4007800e 0xffe16b89ae8017))) (q (q (w 0x2123edca0d0585 0x68c50e40858006 0x21ce4cd837090af 0xa62446c33b12c6) (w 0x2352453c1a31362 0xa0c38348ab8ade 0xa5c14d81a1050a 0x2a0401181be8e0f)) (q (w 0x1d4445348af855a 0x2312453c631136a 0x24dc003800b001a 0xcec07482b69167) (w 0x22ee32c8560916f 0x13fc00548c183b6 0xd1c4b148c989f2 0x266e4d5829a919b))))) (q (q (q (q (w 0x26ae0d9828d0559 0x23a24d7c35f1359 0x101c36b49b18c52 0x14c4299859b0442) (w 0x15f42e685f08daf 0x1a34129836a941b 0xab250ec66b13a2 0x1a744a54a218362)) (q (w 0x18a44924a2f8d46 0x18ac4304a478c4e 0x75c4fe4a578c52 0x2834345855d0b6e) (w 0x162429486510b9a 0x2a6e1a883829533 0x11c254eca8f04d6 0x94404b4a9f872e))) (q (q (w 0x19ac3464aa1848e 0x9d4135821a9547 0x35e06b86b284eb 0x29f2552c0bb021d) (w 0xd6c3fb4aa78392 0xd544094aa99112 0x22ca554caa906a6 0x183415b4aab8a0a)) (q (w 0x105e20b807c955b 0xec2557c0db0219 0x1ada558c415005e 0x343b44ab3816e) (w 0xae255ac0070016 0x19404f4ab7838e 0x17c539407380e6 0x2ae616782c694e7)))) (q (q (q (w 0x238a06bc0df01ad 0x36c15b40df8912 0x2af6244888e9577 0x1ce0398a731189) (w 0x29ce47984891209 0x1bc622086f10e69 0x1c9a39ac2210b61 0x6c55fc3990d72)) (q (w 0xd9c5514ac1870e 0x2b1624488e09587 0x2b1e1aa8317152d 0x29f201ec03d0aa5) (w 0x1dda11cc23b0472 0x149c32f85310ea6 0x206211dc6290c6e 0x1c9c1cc4ac98636))) (q (q (w 0xc6c18c87ee9597 0x37e06f88f6959b 0x231a01dc03b0079 0x1b4c3bd403d8636) (w 0x2b4632f810d159f 0xe62569c50b1021 0x2b1447a4ad58806 0x2b4e569894a95af)) (q (w 0x14ba56cc5cd0bed 0xf9c2204adb8a4e 0x102429b43e787d2 0x1be43b043e9880a) (w 0x2242202c59b0e6a 0x17343474409957a 0x2b5c18d84088a6f 0x1be622883e28813)))))))) (q (q (q (q (q (q (q (w 0x1022543c637150d 0xa2c55c44098d4e 0x2af6017838e9573 0x7d2204c6a10811) (w 0x2c3a14add8032 0x1a4a3a1c007001a 0x1640fc4adf8b9a 0x18dc53e41a5834a)) (q (w 0x2b8e068876a95c3 0x7da572c69b1145 0x226c55a4ae78d5e 0x1a9c35088a0956b) (w 0x2044569898e95d3 0x167c297498f9296 0x36c15c459b8b36 0x2bae2e989d08b3f))) (q (q (w 0x1bda576c7590eed 0x157212dc25b04be 0x224a12fc5d103c2 0x2b1a577c4090d4e) (w 0x2c3bf4ac78caa 0x2bc6480800d000e 0x2bbc350831b120d 0x5dc03944098812)) (q (w 0x2bbe2bd88de80e7 0x1a4a579c45111bd 0x117c2424af58c32 0x2bde20488de88bf) (w 0x2a5a57cc645154d 0x19a45454afb8cd2 0x1a3a545c27704da 0x254c1594afd86b6)))) (q (q (q (w 0x2bdc2048a7292a7 0x2a9c21285528813 0x72432285270ad6 0x15ec2e68a2694e7) (w 0x22ca553c5cd1516 0x251a57bc4450896 0x281c2044aff8d2e 0x2c0e2e885629603)) (q (w 0x1572582c0070761 0x15e42e686890c32 0x1a2430c855a960f 0x15e458385cd03fa) (w 0x1d6e388875a960f 0x1b9a584c369152d 0x142c3ff46b58d6a 0x1a944704b0b91c6))) (q (q (w 0x232c28587fa961b 0x2c3e35781f48ff7 0x1c3c082c6d10209 0x1bae375810c9623) (w 0x27bc51982531421 0x9b410d49ef82fa 0xc8c3344a3384ee 0x2c5630e82ac9627)) (q (w 0x1e623a3c7470a31 0x27be46d87ff13de 0x24cc006800b0ef9 0x2c660648390962f) (w 0x15842ad824f03c9 0x14ae2d3852a9637 0x2c0258ec4b90ced 0x1a2a580c409092a))))) (q (q (q (q (w 0x13744b24b1f8baa 0xda43454b218b72 0x2c044684b238baa 0x2c9e16a8a88964b) (w 0x2c9458082c10811 0x2c0606d88028813 0xada592c5ad0a5d 0xec2594c0db0676)) (q (w 0xcec0a34b2b882a 0x73c15c4b2d81b6 0x1bd435b80d7165f 0x7c04d40d78dee) (w 0x74c1624b31813a 0x88e11181aa9667 0x2cd606d833b0565 0x157206bc64501ad))) (q (q (w 0x1a0c2ad84918922 0x7c03e4b378c92 0x24200fc09b013a 0xf42048c437008e) (w 0x1954511409b885e 0x2cee2d986809673 0xc445478a331535 0x19442e68a8a967b)) (q (w 0x2d062d6867a967f 0x2a3a5a1c5b50bf1 0x2d1e5118b458baa 0x144127855903cd) (w 0x2d2e53285429693 0xab45a6ca81037d 0x2d462308470969f 0x2d4e2db81b70a81)))) (q (q (q (w 0x198a5aac64b0cc5 0x2d663258b578af2 0x7f62ad81fd0ab9 0x198a5adc73908f5) (w 0x14a429f4b5d8b0a 0x94c53c4b5f8ae6 0x193c546869094f3 0x10404c46918516)) (q (w 0x120c0c8809101f6 0x2640c840918292 0x2c4e5898b46951b 0x79a5b0c43d0be9) (w 0x14a40fe4b63809a 0x2d725b2c64b0ae6 0x154a5b3c5b312da 0x192455149919322))) (q (q (w 0x1a3453c89fc96d3 0x25a5b5c35f0d1e 0x1dd42a74b6d804e 0x113c2fc454f8e72) (w 0x2a760c68a9c96df 0xad60cb81990569 0x1dba5b8c0e308f9 0x14a43124b7392a2)) (q (w 0x2dde05e810896eb 0x1a3a5bcc1750211 0x22fc1ac8b7b8baa 0x5425bec69b1196) (w 0x22a25bfc68f04aa 0x1dbc32f4b81893e 0x2e1622985229707 0x156a56fc65115bd)))))) (q (q (q (q (q (w 0x19442ec8b87877a 0x19442e686889713 0x2e3627f868e9717 0x1c1c24b8f8ba6) (w 0x1a844634385801a 0x8c40de4b919162 0xf6350803c9727 0x2e562e9850d0d1d)) (q (w 0x2c8a5cbc9f30ea9 0x1afc3aa4b238cd6 0x2dc44ad81089733 0x2e6e1408aba92b7) (w 0x256a5cec71112c5 0x191c1c5838902d6 0xd1c5cd495b81c6 0x2e7e36e870e9737))) (q (q (w 0x14fa5d0c4a11151 0x18bc14d4ba38742 0x2e7c15b4ba58502 0xa0414d4b9f828a) (w 0x229424d88a8974f 0x2eae28185229753 0x197a5d6c2790bf1 0x18ec32f4baf8ade)) (q (w 0xe1600583849763 0xe125d7c63b175d 0x8d42e14385917a 0x13e433884c09767) (w 0x10ac216868e976b 0x2ee62308bb4976f 0x198a5ddc2330b85 0x2e844524bbd85ca)))) (q (q (q (w 0x2efe22285f69743 0x36c34d87fb16f9 0x1c1445686d10212 0x2f40b5829b12b6) (w 0x21543ec82810c56 0x231c18d8a8f0642 0x2ea44588871117a 0x1a844458ba11186)) (q (w 0x2e844618ba91162 0x230c5d488b10d4e 0x175c2f847d99742 0x256e5db85f48ff7) (w 0x19fc547826d06b2 0x13741c285d3117a 0x22fc46588c7099a 0x1a9c34d86a11116))) (q (q (w 0x2e844618ba91162 0x2ea45c843859152 0x14ba5c8cba11186 0xe1e1c683870ad2) (w 0x1d441c385b31169 0x259439d88b90b56 0x13a434584770ca2 0x2a3c5be83590baa)) (q (w 0xf433588550c56 0x1a6c44588bf1196 0xe2c45e83890d4e 0x230c31d8ba91162) (w 0x2e441c288711742 0x1ed424b88a4807b 0xf601e88ad0fb2 0x187c2a18b930a7d))))) (q (q (q (q (w 0xe1e3b8865e870b 0xe2e1aa8655168d 0x1a6c463888b1196 0xf445e86a10d4e) (w 0x1294454438d917e 0xb0a1c6c38d1186 0x13544b2447786aa 0xe345c088b0892f)) (q (w 0xb260ed82c8871b 0xab239dc0cb0559 0xe1a062c1b3018a 0x13fc57547d98ea2) (w 0x8be11781bc90ab 0x2772438c6551411 0x2a3a445c2d10366 0x22d62d985f104da))) (q (q (w 0x1d7a45cc95f0571 0x23bc0058007001a 0x136403c813e917b 0x4fe132827080f3) (w 0x27942e882690be1 0x75c134820a84e3 0x282632c82c4917f 0xf2a575c6510ab5)) (q (w 0x195e2ae855f0cae 0x158a5bec65913cd 0x6f25c0c5cd0ca2 0x14fc1168b91805e) (w 0x1a0430c8b938a82 0x17ec15b4ba18b66 0x343db45fb8c02 0x1ede3e280070016)))) (q (q (q (w 0x1aee23180c90d75 0x197a59cc35f1671 0x257c15b4ba98c56 0x254407186471783) (w 0xbfc10d4bc38e72 0x2c5a5e2c6810466 0xa4a58bc933000e 0x2dda150c0a90542)) (q (w 0x10841dd4bc782ae 0x2f2e250881e9793 0x2f360848acf0cbd 0x2cca5e5cbcb1039) (w 0x3445104b3386a2 0x126c35088229443 0x207440f8bcb105a 0x2f3c18d882e979f))) (q (q (w 0x2f4e34d882297a3 0x20ba567cacf021d 0x13a423d4bd58d46 0x292e0f08a4a97af) (w 0x1cb25ecc05b021d 0x1cb6464800d000e 0x2f6e38687590aa1 0xae25eec4d50d01)) (q (w 0x126c40f4bdf96e6 0x38c15c4be1903a 0x20b45f08bd297c7 0x1a9c5644bd39796) (w 0x2f2c4168be11046 0x2f863288a229593 0x122440e4be58b9a 0xc1d84be7903e))))))) (q (q (q (q (q (q (w 0x2fae274868e97d3 0x164c3314bed8b8e 0x2fc620a83ae97df 0x65e0cc819717c5) (w 0x2f2c4168ac917a9 0x2c0e0eb8b029593 0x195e2af84290cad 0x43a5eac5cd1339)) (q (w 0x25445c14be382ce 0x28443348a4c97e7 0x2f4440c4a4d862e 0xd544e24ac99592) (w 0x2f461d08470938b 0x208a5dfc5d3177d 0x173459b4bf5893e 0x2fe62378b5e97ef))) (q (q (w 0xe1a5fdc61b08e1 0x6641c3c299136a 0x2f2c416862b032a 0x2fd25fecac9102a) (w 0x2f2c416881f0d4e 0x20ac5a288b497ff 0x22d6414869b1062 0x127c4118bfd0ace)) (q (w 0x20bc40f8bff1032 0x2d165e5882d179e 0x6645fec6bf0531 0x2ffe5648815032a) (w 0x20ac4138be51061 0x1dec32f85690d36 0x208c5a2882517fe 0x207c5e7882f093e)))) (q (q (q (w 0x20545e5882d0c56 0xad615a83351592 0x1eaa133c2671469 0x26d414c42b5856a) (w 0x6540cc82b50e16 0x20545e5882d0c56 0xe2c41542b59592 0x1a9c40c869b1062)) (q (w 0x205c5e7882f1052 0xad65e5882d056a 0xe2e27c88290e59 0x10d41c585b91055) (w 0x8cc1af8b391546 0x1354414865512ca 0x207c15a8bf48717 0x196452542b58f56))) (q (q (w 0x65c1c588168e5b 0x66414c86fd12a2 0x2f3c417881f032a 0x20545e5882d0c56) (w 0x2f4c41882b51592 0x20942b488268717 0x288c41588b50b9a 0x20642b3865506aa)) (q (w 0x65c353865f102e 0x1bf44da89510ee2 0x20543158bcf105e 0x2f2c41682b51592) (w 0xe2c4118bd31062 0x18ac0ca81990532 0x2b2440a8bcb105a 0x18cc5ab882a832b))))) (q (q (q (q (w 0x18e44168643104e 0xf5440e4197832a 0xafc1af8b8113e2 0x173459b86190d16) (w 0x18cc414882b0af2 0x18fc4188643104e 0x205c31c882d032e 0x2fda0cac1950c8e)) (q (w 0xbc1d741978af2 0x16e422685f88333 0x6545f38820856b 0xe2e1c687b4832b) (w 0x1a421c6c41b1765 0x19245de469185aa 0x1ed63288b568f57 0x2b8240ac569150d))) (q (q (w 0x194458348178ad2 0x7f632581fc9033 0x22fa40ec629175d 0x60c03c481f8afa) (w 0x31617380c480f3 0x22da0c1c57d1605 0x56444648218c8e 0x8ee2b4823a9047)) (q (w 0x2dc2412c15f1659 0xb3c53648278c8e 0x20ae3288aa69053 0x215a2a7c6430a9d) (w 0x19545b5482d8c62 0x20c632388b8905f 0x242138c57d04e1 0x184c2b140918a36)))) (q (q (q (w 0x19245ae455f8abe 0x31614680c48ac7 0x20aa42bc56b15f1 0x16145d0482b87e6) (w 0x2460888090911b 0x22d62b6856f1235 0x149c0d186310a65 0x65405d8ab2916f)) (q (w 0x22fe52e883a9173 0x22da525ca3d0f71 0x29b631b85690fb2 0x266e315899b1751) (w 0x7ca543c28117f9 0x15ac11c82410d6a 0x1ad642b81c90c8a 0x6c01d80a30d6d))) (q (q (w 0x254414e85330572 0x1ba437389b50ea2 0xabc01e82810c62 0x15ac0d186450a4e) (w 0xe6200dc1950392 0x2ace00b8aa7880e 0x2a1c3aa85330a62 0x1bdc392801b03ea)) (q (w 0x149c0e4856b0c62 0x16740d182810d6a 0x183a00dc19510ae 0xe6222ec66708ba) (w 0x183e203872f0e46 0x6c307845d157d 0x14cc29884070442 0xf43188a870eaa)))))) (q (q (q (q (q (w 0x215c2ce8a73055e 0x154c0fa803703e6 0x149c32281c90ad6 0x6a414e401b832a) (w 0x193c16f866288bb 0x254439c883085bf 0x150420981988b3b 0x16cc5b3853f0333)) (q (w 0x183e2c982de8827 0x18c414e8b990a65 0x148c22784b08ccf 0x1ad632a8ac28963) (w 0x1c8e31c86431259 0x1c964a186951289 0x18923a1c91f0e85 0x2b02418c66b0caa))) (q (q (w 0x654087810d0146 0x29ce06c847a8147 0xada55fc56f109d 0x2b0e06d865f16e6) (w 0x11c2564c0d11631 0x1212570cac907a6 0xae257cc65308ca 0x1dba581c0e70512)) (q (w 0x2c1e071881d0b3a 0x2c660658b4d0e75 0x238a596c4a311a5 0x9e44994b378d2e) (w 0xe0c09fc13f168b 0x14342838b16969b 0x2d5e1d88470962f 0x13ce27984f11211)))) (q (q (q (w 0x13cc40184ef1025 0x2dae34a88e289e7 0x21e25b8c69b1295 0x24125ccc6390c76) (w 0x2e665cc88850c8e 0x1f3a5d0c6a11285 0x1e4a3cac79502de 0x58e3ca815b02c6)) (q (w 0x2c003800d0f2d 0x136429147938f42 0xb5c1614795889a 0x13fc291479786a6) (w 0x1d4441644438886 0xd1c07482b2975f 0x37427a847a9767 0x2f2e39583ba89eb))) (q (q (w 0x4325e7c61f08e1 0x1c1a5e9c0dd02be 0x65436b4707832a 0x1ab60ca86ac8daf) (w 0x1ae2000c1950001 0x65435946b9832a 0x1ade0ca86b68d67 0x1bd237bc1950ded)) (q (w 0x65435846f5832a 0x83e0ca820e8d63 0x2b0212dc19504b5 0x6542024ac1832a) (w 0x35e0ca80d6880b 0x17e20cac4b70a21 0x122c41e4be7887a 0x165446f4bf5907e))))) (q (q (q (q (w 0x1adc37281d097ef 0x17435686c283a3 0x6b435b86e280bb 0x1b0e32489d0835b) (w 0x1b96324864b1261 0x34003800b1035 0x112c2f74bfd9222 0x1ae41f54bff8b72)) (q (w 0xae430585509803 0x1dec3b787110eea 0x1ec44b187a89807 0x301619a835506b6) (w 0x812603c1a30539 0x24c2604c20b0046 0x302e4cd86350c6e 0x157a606c0bd0fbd))) (q (q (w 0x640d64c0f941e 0xca200cc2990536 0x27b20d6c211042e 0x27b616189af03a6) (w 0xb22349c35f0d25 0xb4451042c98cb2 0x304e06884709823 0xa0432380e3056d)) (q (w 0x23bc25088da982b 0x169422785ee982f 0x9f44994c198b46 0x1141e54c1b8f42) (w 0x307e2bd8932983b 0x156a610c5710ab9 0xeea611c55d00a2 0x1dea394c72f0e52)))) (q (q (q (w 0x23ba397c81d13e6 0x7244f149f3894a 0x309e5298936984b 0x30a60e480db0565) (w 0x2e8a60dc05b1835 0x24ca5d1c5a70b46 0x244446d8c199832 0x30b660b89369857)) (q (w 0x2e8e46d8ba311dd 0x18ac49d831b10c9 0x5740864c2f8c4e 0x2e8c2c388da9863) (w 0x1a2a5d1c91f1266 0x29c41564c338c92 0x66c0d1886505c6 0x2c1c3e282590e5e))) (q (q (w 0x13a448088810392 0x1a3c30b86530caa 0x24dc423856b0d16 0x16a42d283751866) (w 0x724583472f9746 0x29c60f382c49203 0x24fa583c0b91581 0x211a61ac72f0d36)) (q (w 0x2f744774c1b9836 0x30d448886951276 0x1cbc49f85a30b52 0x30d634d8bfc97bb) (w 0x68c37489b513b5 0x30de24588ee8dd3 0x30e61628b63058d 0xfe41fe8c3715e1))))))))) (q (q (q (q (q (q (q (q (w 0x2f765ee893707e6 0x29c25cbcb970a61 0x1a4632786910516 0x1674159868514f9) (w 0x7dc37389510eea 0x18f42b580e300b6 0x27cc3e24a718392 0x24cc13e879314e2)) (q (w 0x86412c86911102 0xdd41fe83f907e6 0x24fc5d188470a92 0xb1210ccbdd0e5e) (w 0x1a461458ab916c6 0x24fc34a831b1275 0x86610c89370e5e 0x2b02342c6850565))) (q (q (w 0x257c23d829d08b6 0x1f14077880b09ee 0x72c16180d51836 0x1ce40f981f90386) (w 0x1dec3b786ef0d7e 0x29b432f823b080e 0x18f42b5837504b2 0x18c45ee872f127e)) (q (w 0x21944238ba30346 0x1b445e3463d8432 0x18f631e8c2c8e5f 0x22040e486e903e5) (w 0x219431881a30c7a 0x2e8c2b582590432 0x7ce5a2837b108e 0x15fc0fe84a71221)))) (q (q (q (w 0x24a42d385a511b6 0x1944345421983e6 0x24dc60c8c348b4f 0xfcc1fc83fd0432) (w 0x7cc49485a7127e 0x8662d485a506ea 0x11e21bac0e30b39 0x86446d43f381c6)) (q (w 0xfe620488648433 0x236a1fec6b91795 0x8640f98929183e 0xae4306882683e7) (w 0x18f62bd88da8433 0x1ba62a08b910a7d 0x7923c9c0e708f5 0x1a9c488480b809a))) (q (q (w 0x27ce353893690cb 0x38c538caad104d 0x1dbc39c877b0e22 0x2d1634e8936955b) (w 0x30aa5b1c0d51799 0x30b40f9889b0d4e 0xee40758a489747 0x226c52989f29493)) (q (w 0x24ea4f9cba303e6 0x226c2d184970d46 0x27cc48888ef03e6 0x2e8a4f9cba3184e) (w 0x7cc44d8b4514a6 0x236a0f9c9f3127e 0x66c14c49f38b2a 0x27ac3ab8a7c94a7))))) (q (q (q (q (w 0x68c31882988eaf 0x169431e85f093d7 0x287a31ec1f30b46 0x16a62d285a90caa) (w 0x168c2d289f30be1 0x38c1fc49f383e6 0x5cc0fa810d0346 0x114448f87a100b6)) (q (w 0x1bbc46d85670b0e 0x17d432f877b0da6 0x7cc2f88567185e 0x24dc31b85a30b4a) (w 0x27cc42381c9182e 0x18f449485a91102 0x16a622788da87f3 0x16942fa83f91222))) (q (q (w 0x30521fcc1f30b46 0x1a6c488463d866a 0x305c49b83f9127e 0x6f21fcc9331136) (w 0x16a41fc47a18056 0x7cc2d185a50bea 0xfca0f9c7c51266 0x88c29743f389de)) (q (w 0xa0c14c42238a66 0xa4407980b287f3 0xee440a40b388c6 0x1a8c49b41cb8396) (w 0x2d12148c1f3182e 0x125c47745a5982e 0xa4449d85a5127e 0x7cc43285a303e6)))) (q (q (q (w 0x1aca0f9cc17126e 0x1ae2148c6f5038e 0xe0a2d1c0d901c2 0xd410c45a585ae) (w 0x169201ac0e3006e 0x257c410421986a6 0x2faa2d2c4f101d2 0x3ac35945a9866a)) (q (w 0x211e0e78a488f8b 0x8f611e82410aa1 0x2a1a432c0670405 0x70410348818346) (w 0x7cc25188ee9137 0x38408541f391b6 0xfc0fb48db80ae 0x1ad20fbc3bb006e))) (q (q (w 0x3745e643bb8a06 0xf42477c63902be 0xf8c04e84330106 0xf8c22784ae8867) (w 0x247e38983489223 0x17e2494c31d152d 0x11da499c5b30b0e 0xc6c3e5447785b2)) (q (w 0xd5416349378f5e 0xb2c443493b85b2 0x78c2b0493f9296 0x287e0098adc93e7) (w 0xa5a524c57b1701 0x6744aa4a7d8346 0x22824aac1a30502 0x2baa56ec69d0d2a)))))) (q (q (q (q (q (w 0x2d162b885cd0a52 0xb3249dc6551275 0xc844374b818caa 0x7cc59c4ba38faa) (w 0xd7e0f9835e9673 0x161c2a34bcb9702 0x19fc2a24bdd8b66 0x26164c288a097d7)) (q (w 0x2184435898310cd 0xbfc3984c1790da 0x8b43098a9713a2 0x16cc2c38bdd0a7e) (w 0x13c4408473183e6 0x8be013822e9833 0x306e32a83551545 0x307e43786b50ff1))) (q (q (w 0x169a0cec19d052d 0x17346104c278b9a 0x1a32610c6510a52 0x1daa615c65506aa) (w 0x10c42f74c2d81e2 0x30d630c853e985f 0x14fa61bc6130a7d 0x5c0fa4c3b8ae2)) (q (w 0x30f658186b9003a 0x19a261dc5291875 0x7cc10d466983e6 0x2160f980848437) (w 0x1f6a4b7c1f312dd 0x7cc50247db83e6 0x26760f9899c940b 0x275a4f2c1f313c9)))) (q (q (q (w 0x7cc50849d783e6 0xc3e0f9830e9423 0x293a4fdc1f313f5 0x7cc4144a4f83e6) (w 0x4060f981009053 0x2762547c1f3151d 0x7cc53749d983e6 0x2a260f98a8894df)) (q (w 0x1a4d7c1f3135d 0x7cc13a400783e6 0x2e0f9800a84eb 0x2322006c1f30019) (w 0x7cc54548c983e6 0x2bee0f98afa9517 0x2c4a582c1f31609 0x7cc5a34b1383e6))) (q (q (w 0x28ce0f98a32968f 0x2932593c1f3164d 0x7cc59f4a4d83e6 0x2cf60f98b3c967f) (w 0x20ba528c1f314a1 0x7cc54e482f83e6 0x2f160f98bc4953b 0x2f52138c1f304e1)) (q (w 0x7cc3494bd583e6 0x303e0f98c0e8d27 0x27b2507c1f3141d 0x5fc3d441f383e6) (w 0x20e24c4c9890f7e 0xce437b4839800e 0x1c006878093db 0x30fe006876a8f03))))) (q (q (q (q (w 0x1c006800b0f09 0x310e2ea8a109883 0x311613c83170201 0x20e6006800b1071) (w 0x16240d785b70a81 0x6bc2db8546988f 0x2e743bd4c498b12 0x19541af8a96973b)) (q (w 0x3136188813e9897 0x1cce003800d0e65 0xc7c18886691699 0x2a3c09f8a9a989f) (w 0xda45bd4a9b8622 0x14c2629c9d918a3 0xda410d4c558a4e 0x19541af868c98af))) (q (q (w 0x2d2e2c78b4a98b3 0x30fe003800b187d 0x151a62dc5d513b1 0x14ca62ec5890b66) (w 0xda45514c5f8a4e 0x2dfe1b48b7e98c3 0x82a631c5c70d1d 0x1e6213dc27b0b2a)) (q (w 0x21c04b4b85970a 0x9a4139821a98cb 0x31a62ca820718cf 0x313a635c0dd178d) (w 0x55c5e64c6d85da 0x86a637c63901ba 0x8621aec36306ba 0x24dc3d94219989a)))) (q (q (q (w 0x313649f886a86c7 0xf4421784310d11 0x288c21a851098e3 0xd7c0f94c739546) (w 0x31d62ea85f683e7 0x2ffc2fc824913b1 0x2ad2124c5b90896 0x3a63bc5070a1a)) (q (w 0x3e003800d0016 0x2ff25a5c1b31695 0x17da63cc5070a1a 0x221a63dc44f0b2a) (w 0x69c14c4c2d985a 0x265455489ac98fb 0x27924cac0dd01aa 0x1fcc3e8850316fe))) (q (q (w 0x2c3994b7f909a 0x1e0600587808e67 0x230263fc34b0435 0x160c460c2c90c42) (w 0x320e2d585309903 0x862642c1db1411 0x4fc106421982fe 0x321e0d9830d0b1e)) (q (w 0x80a63fc35118fd 0x702644c1d500c2 0x322e101820b0b12 0x2302646c4470a45) (w 0x16cc61a48c18afa 0x81261acb3b0b12 0x3202647cc090382 0x11142f149b99372))))))) (q (q (q (q (q (q (w 0x293c132830e9903 0x3dc07988c4949f 0xa2c5998a109923 0x324e60e820a9667) (w 0xf8a2c0c58116a9 0x6bc2e04b5587a2 0x9ee035827a8b83 0x209a64ac5d10ab9)) (q (w 0x75410549919322 0x38c0844c9784d2 0x310e621868e9933 0x17d2280c5011919) (w 0x19fc1348c9b8bae 0x141c4594c9d93b2 0x16cc2c48540993f 0x83412289d89943))) (q (q (w 0x185c63042098412 0xc6c50e82ad13b2 0x318615686170626 0x2fc2104c1b30411) (w 0xb62a18541005a 0x28d24dfc649137d 0x26ac1c74bf188a2 0x8b40804b4b9696)) (q (w 0x32964a885fa9947 0x293a584cb0914dd 0x7644624a4f830a 0x19c0308394994f) (w 0x3142c482091942 0x19444e840678366 0xe742a340c58bb2 0x143464f42098b6a)))) (q (q (q (w 0x32861b08c66993f 0x2fba654c5970959 0xc6c4ba4cab8c92 0x32be2ea899c995b) (w 0x14fa658c30f063a 0x324a659c5f907b2 0xa3c4ab843118ce 0xb260ed82c91182)) (q (w 0x422460c6130a85 0x29141c849578dfe 0x3cc07b876a9927 0x48e1b08122996b) (w 0x293a65bc44b0bf1 0x57c0844a4f85ae 0x14c1da83e29973 0x32f62c682de9977))) (q (q (w 0x32fe321864710fd 0x2f9a2c6c58d0cc5 0xedc6004be78b56 0xcdc4f64c018772) (w 0x176c1b48a2293db 0x25bc5a64cc18ca2 0x2d360bd831f0622 0xc544f28c670ff5)) (q (w 0x86a661c5890b66 0xb34310828f192a 0x10ca662c65906ba 0x60c4f24cc780d6) (w 0x332e36581089993 0x1e0265cc0dd1971 0xb7a666c5070a1a 0x1dd400d4ca99952))))) (q (q (q (q (w 0x25560d08954999f 0x246a25dc4bb08f5 0x333a48dc5790b0a 0x14c43aa874f0dde) (w 0x333e14085270346 0x2a2a668c31f0cd1 0x10d455145eb8bd6 0x282a669c66b0d16)) (q (w 0x26d453e4a0b82e6 0x2f660b98bd894fb 0x5f41c1831104e9 0x674383427586a6) (w 0x335635f82968e0f 0xf8a66bc5cf0abd 0x255414e4cd98766 0x336e2dd866892ab))) (q (q (w 0x42a133c06b04cd 0xc7c0e04cdd8dfe 0xc7c18d8b9099bf 0x32ca5c8c53f0a82) (w 0x6f2659c5b304f2 0x173c2fb4ce1845a 0x2f9466d85f099c7 0x150a66dcb3f0b9a)) (q (w 0x242a1d2c3a50376 0x2822672c8410ade 0x4fc1054ce7851e 0x2afe55f892699d3) (w 0x15bc2f885b3124d 0x336c547884f0ba2 0x33ae18885671466 0x15725f0c5db17c1)))) (q (q (q (w 0x28cc4d34ced8bb6 0x24ac2d98311151e 0x20ca4d3c567116a 0x2a12677c8610ade) (w 0x336a0bdc17b01de 0x19a45f04a858af6 0xae25f0ca8f063e 0x2f6e30085fd17b6)) (q (w 0x19541aa8a7b0d21 0x24ca348c2cf0516 0x1040364933889e 0x1d2a53dcc0900db) (w 0x336e00680070016 0x1dea678c5d118f5 0x74c6474cf399aa 0x33d643e8c8f85ae))) (q (q (w 0x2a3a67bc6ff052d 0x14a45c94cf98ba2 0x227444c8cfb8b66 0x7ac2b7856d112e) (w 0xef466b4cfd8ace 0x86c5078cec99af 0xe744f04ced8ca2 0x338e2228ce293c3)) (q (w 0x17da577c57915dd 0xf545244cff84de 0x17c215fc9f1057e 0x28d24f8c5bb0452) (w 0x173c5c34a3584de 0x340612285f0970f 0x279419385d51671 0x31562b58c549a07)))))) (q (q (q (q (q (w 0x1ad2680c24f1a01 0x89c2fc4d05993e 0x1ba42a083d91a0f 0x16142948b5f1a13) (w 0x16142948b5f0332 0x16cc3098b928333 0x342429f4b5f8b0a 0xc0de4b938b0a)) (q (w 0x1502684c22d03ce 0x315a113c6e9044e 0x177c5114c5786c2 0x2c5e58b86b48bbf) (w 0x2f62685cc790d69 0x138c3404d0d8d9a 0x143466d44e38b7e 0x18643744d0f8a0e))) (q (q (w 0x15c0864d118d02 0x177e66985de9a27 0x1cb268ac2ff0651 0x48c10d4d178bb6) (w 0x2c425f84688247 0xa601484168163 0x304220bc50515f1 0x161c10444bf8516)) (q (w 0x2be62bd8cd68413 0x2c0a45bc56b116d 0x18ac5d84b038c8e 0x30463158ba69763) (w 0x2e1a12fc65904bd 0x8842024b878af6 0x29b63148a6c880b 0x117227ac45909e9)))) (q (q (q (w 0x1954349445d8c62 0x30963228c248d27 0x31f21fec38907f9 0xb845994c7d8c62) (w 0x321e1708c869667 0x2d3266bc18514a1 0xb5c54d4b4d85da 0x19e17380669537)) (q (w 0x2ab2173c3bb1a15 0x191c4234aad8c8e 0x1ca61c48728908f 0x3002622c2e11889) (w 0x161420943898712 0x2f6e3228bda8827 0xd23abc56b0ead 0xd6c49440358c8e))) (q (q (w 0x300605e8c6e9253 0x333a4cac2af1329 0x191c25d4ccf8ad6 0xb262be82c88977) (w 0x6a67ac21119e9 0xb5c4e2401b8346 0x26563418994938b 0x33d2667c631199d)) (q (w 0xc846584cf584ca 0x342e2c886629963 0x104e5ae86130825 0x346622285d70bed) (w 0x346e3ba86af0035 0xb3268ec8731431 0x1a3a68fc6110c3a 0x32862e98bbf1942))))) (q (q (q (q (w 0x154a690cc091921 0x316c59c475b8eb6 0x314a691c32318b7 0x33044ec4d258a06) (w 0x349e0b481089983 0x17ea360c6c10d95 0x68414e4d29866a 0x338c12281e48343)) (q (w 0x2cf2695c57b15f2 0x34ac0034d2d85b2 0x10c1f14d2f8006 0x28c457c8d2b1a63) (w 0xece2228d2f0766 0x191c4c8860b13fd 0x2c8c4ec499181c6 0x3082518c6490ffe))) (q (q (w 0x1a3a57ccbe50496 0x17c42728247096e 0x2cec2d985870492 0x19ac4ec85d5064a) (w 0x2f1412385f689cb 0x34be17f836a9a57 0x99a439c15910e5 0x15a4422426788a2)) (q (w 0x2432421c8b51086 0x2122699c8410ada 0x15b44984d358ada 0x27c41af4d37909e) (w 0x17ba69ccbe50b9a 0x139422789d90baa 0x18841634d3b8b66 0x15b43994d3d8c26)))) (q (q (q (w 0x132c26b85d31882 0x34dc22789830bde 0x34fe2d98567117e 0x24c649385691261) (w 0x2186430856910c5 0x20124ccc9991219 0x15a43e14cc19982 0x15a446b4d418f82)) (q (w 0x303a6a2c8d51a87 0x85c2e8881f183a 0x3400383949a8f 0x3744ae4d498016) (w 0x12744694d4b9972 0x4226a7c8cf1a9b 0x255c14e495d92ba 0x42206cc28501b2))) (q (q (w 0x26d45d7447f88fe 0x354619988f2975f 0x354e29485b31725 0x16cc4468bf90959) (w 0x2fe424e819897f3 0x33ea0ccc5b3111a 0x13743994bf98ae2 0xd546694cfb899a)) (q (w 0x1e7c13a88049aab 0x24526abc16702ae 0x25926acc8f31476 0xc843ef4d5b8466) (w 0x219c41689209abb 0x248624d88e2905b 0x22f26afc42307f9 0x143a6b0c4cb09ae)))))))) (q (q (q (q (q (q (q (w 0x2726b1c5290aea 0x22604481510856 0xff26b2c49b1075 0x8c40e04037806e) (w 0x22ca1fec2051812 0x86a6b3c4cd09ba 0xbbc2c04d69848e 0x133426e800e8b03)) (q (w 0x135426d87de9ad7 0x22f427d84b089b7 0x13ee116821a8963 0x23ca603c631180d) (w 0x116c4aa4d6d9476 0x13bc1a0847b0bfe 0xae40e382af007a 0x21624aac2810c8e))) (q (q (w 0xfc23c4d6f8942 0x35c632380eb0572 0xe9c005800d071d 0xe4c23843a7875a) (w 0x2c0038b05001a 0x35ce24d8858960b 0x492689c0e11a25 0x496270866d08c2)) (q (w 0x357424d83210fb9 0x35de19087e29aeb 0x74401f83f31aea 0x1ce4157803d03d6) (w 0x38c31f82b90ede 0x1c4460a83450502 0x28cc080403f8ef6 0x12020e8c31f0622)))) (q (q (q (w 0x2f3c21483b10006 0x32542dc85b30bee 0x9c466481d704d2 0x174425085790c96) (w 0xda138c4e113ca 0xde23d847d09da 0x11c21a2c3a30965 0x38c15d44298736)) (q (w 0xc8413882f28577 0x1434361427196b2 0xfb41f885108903 0x134626888bc89db) (w 0xe2c35686c90185 0x11c42dd80288187 0x144c33684610d02 0x148c04f809d086e))) (q (q (w 0x292c229818d04fa 0x1e4a1c5c4d500a6 0x3ac55b46c988b6 0x212c4f5892281d7) (w 0x68c4fa89ea8f27 0x2cec340890b0b56 0x229c05a8a9e956f 0xa044f548a794fa)) (q (w 0x19541aa8b46953f 0xe0c1258a8e9993 0x35e668c8d669aeb 0x35e42d9831f1a21) (w 0x161c1888a33151e 0x19fc1bf8c9a9af3 0x30422e4d7b951e 0xa5c1428ac09afb))))) (q (q (q (q (w 0x8ec0e584070532 0x1dec35f8a6d0346 0x15b432f876f0eea 0x25126bfc62b0c72) (w 0x25024a2c9410d36 0x5244dd4d818d4e 0x2a6c60d82d70bbe 0x16722efc35b0caa)) (q (w 0x1b040844c1b8392 0x1b0607182810392 0x26d439c895f0535 0x13c463586cd0d96) (w 0x1f1c05e862b01ba 0x1b344da8c109b07 0x361e0718d858212 0x1d444164d89817a))) (q (q (w 0x1dc42d585bf0d7e 0x13745d489650ef6 0x177c58b88491a6a 0x360c4068d891106) (w 0x2f431c82951256 0x227419087eb02d6 0x30400d45bf8f8e 0x26d43578759180e)) (q (w 0x177e140870b0e1a 0x199c38186af1879 0x2c0c00080c108ba 0x15ac29385df01d6) (w 0x199e0e482810346 0x11ec3e3c5ff0535 0x1b3436589b50e72 0x2f41408c6b0fd7)))) (q (q (q (w 0x20b6278880d81ba 0x248c62e83a111bd 0xa6c14b86310336 0x1b04366884b136a) (w 0xa0407180bd1a4e 0x1b344da89689107 0x24ae05e8c6b1a96 0x174c4e8842b0be9)) (q (w 0x2f142dd82291ace 0xd9432a866b06be 0x36124b4c88506cb 0xaec58bc0bd02d6) (w 0x174c2f84c3d855e 0x260c2d985891ad6 0xcfc0d380d698bb 0x1dd45e18299047a))) (q (q (w 0x1dec3b787110d7e 0x1f942b485271752 0x361405f80b918ba 0x1fa43e784f102c2) (w 0xa043158639187a 0xabc15d8321007a 0x2f46c247e984f2 0xaec40487e702b6)) (q (w 0x1fa43e84c5d855e 0x1fa61908c5d187a 0x1f3c5d48b730b3d 0x18e461e856d0392) (w 0x30043f34c3d8502 0x1fa461e89a71012 0x2ec23f4c3210c56 0x16743b884790a96)))))) (q (q (q (q (q (w 0x269e37e89b50e72 0x2ea261ec0e3162d 0xa042b681c917be 0x10dc644808c97bf) (w 0x175412b819b0d1e 0x70c19a8a8f0532 0x1dbc388859d12c6 0x9e407482810ef6)) (q (w 0x2361768c4f030e 0x1ccc28389a30d1d 0x10de1ad8b951642 0x1f5262ec0b51b09) (w 0xa6c32a87b1017a 0x3743d84c89968e 0x17546448b3912be 0x1ce418f8a8f0cd2))) (q (q (w 0x197c3bd876f0d7e 0x33d2693c62b0c72 0x15a454785d51386 0xa5469382790ace) (w 0x257c15d87b09387 0x19a42ea8c891672 0x1dec35f831f151e 0x197c644c76f0e72)) (q (w 0x33d6190862b0c72 0x261c32a8d5519f5 0x33d42b68569106a 0x1a0c33c84f11386) (w 0x19545a349878642 0x1a0c4c38aa90fee 0x19fc5b08518930f 0x256c28849c38986)))) (q (q (q (w 0x256e34784cd0cfe 0x16ac5b0c1a30475 0x314432a8ccc99eb 0x33361ad8a8f168e) (w 0x5ac05e87eb0211 0x1f1a3f5c28101c6 0x26d439c847b12be 0x2f1c3e3c6cd0d96)) (q (w 0x237a67dc0dd017a 0x1f1c0844d27888a 0x1e8c0298bf08f8f 0x29f43668bd9021e) (w 0x212c14a8d791246 0x29f468687a297b3 0x35e45ec892302fa 0x1f2405e816b11be))) (q (q (w 0x28cc19087ed052a 0x2f664258a8f0622 0x410780c10339 0x1a1c12185c90ec6) (w 0x11ec21380390c0e 0x1cfc3c5814708f2 0x46c08e89b50dba 0x2e7c385870f0e22)) (q (w 0xa041a380e912c6 0x46e05e87c68183 0x2e745d8419d81ba 0x17260748c1a8487) (w 0xbb42f885b307f9 0x30223b1c57d141e 0x3cc5e6876d0ace 0xffc0e989bb01aa))))) (q (q (q (q (w 0x5ac6c4888905ae 0x2a3c3f8896f017a 0x1f343158321063e 0x1c1a1ffcb4d04f2) (w 0x2f45e680bd01c2 0x18ac32f877b0d7e 0x252434f889e941f 0x2e743538ae4973b)) (q (w 0x1fb4416897e95cb 0x22142398b990642 0x3144547482d9992 0x203a5cecb21193e) (w 0x1c3a416cb9d105a 0x1cbe0748c150e5e 0x1b02416c82d1281 0x269a360c0bd02d6))) (q (q (w 0x30443e187a901d2 0x261c43f47e98fd2 0xf6423880b50fd2 0x2ce42fb861509d2) (w 0x17545a3868f12b6 0x14542398a8f0cd2 0x56c0ce4987863e 0x9e42ca8986934f)) (q (w 0x145423985bf0966 0x2343ff4b9d86da 0x18ac5d8877b0d7e 0x13a44c18d4505e2) (w 0x11cc2ea868f12b6 0x19a454784a30a2a 0x4440f98311027e 0x237418f82ed189e)))) (q (q (q (w 0x1fa2178cb9d0946 0x197c2388c89016a 0x18542b383db09d2 0x2d1c4c3868f12b6) (w 0x2a3c3348a330baa 0x1454239831f0622 0x12cc31586390642 0xdb42df851508e6)) (q (w 0x146409881428fd3 0x1dec36f815b01d2 0x20220a1c7790e92 0x261e40387f314da) (w 0x1dec35f81431821 0xb74536887c8287 0x50c06142dd90fe 0xa046088d710d92))) (q (q (w 0x4403f898705ba 0xe5c0148b2b012e 0xe0c08b811308e2 0x10f45db8455030e) (w 0x13a44c185990bee 0x1a3c4ad89650c2a 0x19a451985d5168e 0x11cc18f8311151e)) (q (w 0x40c190836d0a2a 0x1ce43bd86bf0e22 0x128c45f865f0ede 0x3324590862b0c72) (w 0xbc43f484a311ba 0x343c62840c397c2 0x1eda089cb21151e 0x141c620800f0d82))))))) (q (q (q (q (q (q (w 0x2e545478ccd18a2 0x10dc08984a306b6 0x44e59086390642 0x141c0078c3d0f6d) (w 0x2e545478ccd18a2 0x2c841908b4d06b6 0x128c46e41138226 0x2f841b681130b7e)) (q (w 0x238a061c82d0186 0xc843f841138946 0xc840ce87f08287 0x204c08987cd02c2) (w 0xb764d9847309e6 0x283a178c0e317bd 0x2a3c3f8823702d6 0x10de465893d0642))) (q (q (w 0x213c69b81130f9a 0x25144d982dd07fe 0x44a16ec0c30d36 0x33ac21b41138d36) (w 0x44e08987cd109e 0x30c16e89451366 0x6743e644378d36 0x1fc42e8815b0ec6)) (q (w 0xc8418f8311151e 0x13cc409843704f2 0x25144d9829508e6 0x10de16e80c30d36) (w 0xb7421b83ff0225 0x30c4a289b30d36 0xc8408d87ec8227 0x203c3e4816101ba)))) (q (q (q (w 0x56c060411b92f6 0x26cc08d40c189de 0x54208dc94909de 0x21c044814d097a) (w 0xb5c6908796810f 0x22145ec81d30b2a 0x2a3c3f68a330fd6 0x12cc3e483210622)) (q (w 0x2524277811b12f6 0x30c4d989450226 0x225a044c51508e6 0x2d44f584e117a2) (w 0x4244af87d708ae 0x3740b0819d08f6 0x1ce44cb87b30966 0x1dec3b786d30d7e))) (q (q (w 0x11cc41b8cfd0cbe 0x18ac31c82950a2a 0x20c2061c7f909e2 0x356c29583290602) (w 0x44e26684611306 0x17dc55a83d916a1 0x279413485d51a32 0x1f1c3eb80b509c2)) (q (w 0x165406e8161033a 0x30c4cb888f0f66 0x13c444e8b210c72 0x265c3d940c38ff2) (w 0x31444f287d7187a 0x30c0a08c77183e 0x2b94353889d1642 0x27dc41040c38112))))) (q (q (q (q (w 0x1e4a08dc28101d2 0x1c2c57c8183136a 0x46c4b1836b076a 0x203c44f82af0502) (w 0x25a45f283350ca2 0x98a0a6cbe505fe 0x31f437d8825012a 0x436e837117a6)) (q (w 0x1c3c38b86cb0dfa 0x258c6678bc30772 0x16ac140833b0236 0x259444282371246) (w 0x138468189e51306 0x24ac05c80bf0fda 0x1c8c4bf80dd0f8e 0x227c461814d125a))) (q (q (w 0x203c2788165101e 0x220c4bf4095913e 0x341444284731732 0x31444f287ed02e2) (w 0x2c8464f8b8b125a 0x227c6c080950cd6 0x2260448ae50186 0x11c404ac3d90bed)) (q (w 0x2f3441980b50b2a 0x260442c87af1202 0x305c0748a5710c2 0x19544ad88511306) (w 0x56c5a385d50c2a 0x19a4519821b09e2 0xc443fa87d310c6 0x145433c831b063e)))) (q (q (q (w 0x11cc5f083210c72 0x46e2e4876e8187 0x2d45e6414d903a 0x60e18d886682cb) (w 0x30e34d80890186 0x30c0cec31b10d9 0x11c2061c69b0112 0x265c1ec87b302ca)) (q (w 0x223c2ca85f7111e 0x11cc511895b0c2a 0x18a42ea80e90c72 0x53441b82690ad2) (w 0x2f020a6c9d90ff2 0x1dec3b787110e72 0xcd40b2c6390cbe 0x14543148569029a))) (q (q (w 0xc943eb815b09e2 0x227442987f901d2 0x98e2c3888e829b 0x16cc2ea8bb70bde) (w 0xb7659084cd156a 0xb7412382630be1 0x53444b89850b66 0x214c4ec85d50cf2)) (q (w 0x15bc0b2414d913a 0x265c1b142638c52 0x51428c81310212 0x1ce436986df0e8a) (w 0xed421e84790e82 0x20dc2be8c0f0bee 0xcd4123889704c6 0x53444c8be515f2)))))) (q (q (q (q (q (w 0x19e418989d90baa 0x56c278889d0646 0x3a442983250fae 0x316c43741318ff2) (w 0x2b9444e83230262 0x1a9c04480c310a6 0x86c2838c508187 0xc6c18f83111072)) (q (w 0x4c6590835b172a 0x5365ed8c030cbd 0x282a098c1310305 0x4c40ce418381c6) (w 0x4c6061869b0112 0x22745908c7718a5 0x30c098885315ca 0x96a061c0890d4e))) (q (q (w 0x109c01c80810d8e 0x5140a38479023a 0xdc436e873f04c2 0x172450c87170e1e) (w 0xe619d80e90392 0x2064a887390b49 0x45408b80291541 0x7a08bc46108e2)) (q (w 0x22ca08ac42b022a 0x2c841928115022e 0x91c3358b8b0646 0x4560658be504a2) (w 0x26453285ed0cad 0x2cac0128003005e 0x32c23884a30052 0x9c2f68098804b)))) (q (q (q (w 0x2c6439d88af0aba 0x45401286230c3e 0x175419183250196 0x92c1238af90ca2) (w 0x964b28be504a2 0x940c98af3003d 0xdc44e182610f46 0x24b45f2824704a2)) (q (w 0x276411b85d50072 0x56c27889350a2a 0xc8c59083250fda 0x2043a287170676) (w 0x348c442889f1096 0x2caa00fc869101e 0x32c51084710946 0x252012c1eb05d6))) (q (q (w 0xa623884b30b2a 0x2f0c3658cb9016a 0x260c4b280250f92 0x288c4ad86150c2e) (w 0x2214407833b08e6 0x17541898c671a46 0x2caa017c86913b2 0x9425182a310ca)) (q (w 0x32c0f582eb08e2 0x1845fb8c96804b 0x188c2318a21118a 0x319c4ec8965004a) (w 0x19c0f582eb0626 0x349c64e402590d2 0x2fdc2fb40399ace 0x11844ac88b30856))))) (q (q (q (q (w 0x1b2c65c80b50052 0xe401287c91786 0x221419d8b2108e6 0x17541898c671a46) (w 0x227c00f802f0496 0x276428a880f09e2 0x224434831b10d2 0x7e06189410186)) (q (w 0x2b92012c0450109 0x21a400f802f8636 0x314a00fc0890186 0x21a44a08b21193e) (w 0xbc00f80890186 0x7e04480c310d2 0xbe18f8669168d 0x11600f80398c92))) (q (q (w 0x2c50e8393060d 0x19ac288800d000e 0x1bf44f5406198e6 0x216595847080cf) (w 0xa4c1948005018e 0x356c4b286250602 0x14ac03084cd08c2 0xbcc5ac8d0b0ac6)) (q (w 0x18659086490cd6 0x2265f2811318e5 0x37432184f10f8d 0x20643c287fd017a) (w 0x1c00587b702e2 0x35ac55a8511001a 0x6b40448bc5099a 0x145423980611a06)))) (q (q (q (w 0x19ac3248b21094a 0x226180862480c3 0x260c6ad852b0652 0x2f9463984cd08c2) (w 0x6b469780958cd6 0x11c40028b2a8187 0x25a089c2a10526 0x9c460e813d0276)) (q (w 0x44c312852b181e 0x1444128845508c2 0x9a450e8a230bee 0xc544c189650baa) (w 0x30c27089e5064e 0x164c3078cab0942 0x129428a847300c2 0x18633586491642))) (q (q (w 0x30e2dd82290be9 0x1c2c4da89eb11a9 0x456140883b184a 0x211448d808100cd) (w 0xa0408a88991012 0x21d42c885790b26 0xdac12385f70b22 0x13844c18d03066a)) (q (w 0x334c17f80c30652 0x174c361842b0c92 0x116022801f00c2 0x288c2ea89e50129) (w 0x25621580c280c3 0x7c32e804512e5 0x1f443f587ac808b 0x1f3c3f587a88187)))))))))) (q (q (q (q (q (w 0x1f9c3f587c2822b 0x1f743f587b8822f 0x1ec44d387d48263 0x4c665f81310fee) (w 0x56e07480e30f51 0x1140b8c557003d 0x42430289b6808b 0xe4c04441938f8e)) (q (w 0x34003800b0436 0x2f945ca85070a56 0x1924591866b16d2 0x19ac4c18d5b178a) (w 0x2263248b231642 0x1c00584a10e95 0x13345908b95001a 0x174c24042718112))) (q (q (w 0xd841b382928543 0x19241c9862504e2 0x19ac003800b072a 0x22426682a1001a) (w 0x116022801f1642 0x38c3f2859d00cd 0xa0406187eb0392 0x22632387ea80cf)) (q (w 0x9c633583691789 0x2eca022c04502e1 0x1f343d387c10bbe 0x30c08a80670392) (w 0x11cc2798321022e 0x45e1a3872e80cf 0x1bbc35f8a1f180d 0x68c6678c550eaa)))) (q (q (q (w 0x72414086310ad6 0x192c31980668543 0x2e8c05e819285bb 0x1fdc3d880dd02c2) (w 0x13cc1b6864f05ba 0x33e42af42dd88e6 0x167423c81c3076a 0x302175c0e90e72)) (q (w 0x27ac49387e5123a 0x15242bc82eb0dfa 0xc8403380c3022a 0xa04323847309e6) (w 0x301a033c2af007a 0x30605e8bc70dfe 0x20d416d8d0b1075 0xb6c68587b8822b))) (q (q (w 0x1ce44af42eb8f62 0x37436580c1060f 0xc1c36540c198d6 0x30425087dc860f) (w 0xb6c68587fe8183 0x11cc27980c10fee 0xb6c68588d48183 0x45417580c110fa)) (q (w 0x19e19082dd00ce 0x128416d81990261 0x22345af8b5d09c2 0x129423984f300ce) (w 0x11cc51480c280cf 0x19744bf40c18c8e 0x5ac4ab8c068187 0x12843ee8115817a))))) (q (q (q (w 0x1ce44aa8bc28263 0x1b3436589b512a2 0x13bc05e816b0212 0x4c4493891d0fca) (w 0xa0406080c301c6 0x128441d40c18642 0x66625088748263 0x9d43688a3d021d)) (q (w 0x66414b82db0e0a 0x68c0b580bd0942 0xb7635f89ea84eb 0x4c425082750fb9) (w 0x4c425088d48263 0x30619080c10186 0x17e42f8842d000d 0x151c18f837b037a))) (q (w 0x2d7426684dd08de 0x22342d9858516be 0x129406080668263 0x11400f8d6f0262) (w 0xcf 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,981897982155915292),(12,51177630844841241789245522049671249926),(13,7261835529744121302002566739337220),(15,1139547059461562455),(18,4422080338314966267830386014953607),(20,2765620476368585733339975628168716985769853076),(22,70126147164364328548991125),(23,1148557009711145153),(26,103374594950219900188172295),(27,56826890396707472139193784530286747652),(28,1148557009912471745),(29,108203214755541699262603271),(30,1491011),(31,34439453636603083914495764008721517119694925086724),(34,9408979005407664808023),(46,19948751844240868136501252),(48,347130056084793448002111224317278105796766),(51,626470505518216469602405982295),(54,7379382259649973657732),(57,5030552625516973389041000359534712),(60,8301958157414907936913),(64,15237447501881062907935),(66,586852495510515058780119662724),(67,345764107516461582118808967110381446242440),(68,29319919505384022590332953),(70,2311233771883464649764128513226125755007452896059478941727),(71,131401304367238),(72,4523492377869821477881241731743884),(74,9335137999664080085165),(77,1035950524204638342),(81,84627611588889214233673734),(87,100067639189659),(88,117661972979867),(89,959367336615452819),(97,2039832),(98,1148557008704356559),(107,3456759802610970293228846808983953707041439748),(108,287228385206301860954808418323),(111,17047412862),(117,93696104843578564000686087),(126,963870386419859607),(128,8301904129064263057567),(130,15827450544176243048456),(137,322625571301587072201745016780799788613811),(138,250093206342352544623625445398),(139,38386604753960420403027993),(141,113945058951344181303648287),(144,9408947493956987871391),(145,631416521838774196876183052438),(146,9335052420825128099997),(159,106115355779241),(161,1144053406526062620),(166,299617156877492785292129910806),(173,711652309847171095),(177,711654512695975969),(178,299616552193177004301131112470),(184,1139542661415051351),(189,7121271975400382390425),(193,84628386433217748785111057),(201,28412966733120985182158868),(202,8265145769249180598430),(203,1148554810352263394),(204,136903493337142),(206,1144053406526062644),(208,93091567993669817861308421),(210,89464348029139843910148101),(213,10773132750418941878276),(214,105565197295772),(229,108203325431501441642864647),(232,9335137992515241050271),(249,9408668240540165546134),(251,807226369962101599172454383657),(254,9187550532977523703905),(260,1085493418036633764),(263,1769972931565568044),(266,72846562326915467196104877),(268,9335065917328345866399),(269,12483674284),(273,59156568563266547544185103954687098884),(275,71335183677961894102442152),(279,98967322140813),(284,108203214755541699464142895),(285,544994935452770340),(286,108203214755541699262930991),(289,36573843357957120254713887),(292,9335137996364337193141),(301,14905446628855839596585),(303,8892375605650314944687),(305,299612018352387029025778114582),(307,72845197011121893276901521),(312,1148557007965905055),(317,8892235968219517862033),(328,17613609726801645310645872814238875652),(331,169328347742228),(335,1116976830227611700),(336,3984960646211910934569),(345,1396149973036613654),(346,9335137996365679403184),(349,819741999438700567),(351,42374031015688258422060771272803410093),(352,136903560601686),(353,855785096552431766),(356,596756922297743321976731410582),(357,1148524020133961878),(366,1950114167545806889),(367,136904768413865),(371,9408979000460064317536),(376,299617156619161780678117629977),(387,1265563178176503830),(389,1144046262788087982),(391,12953436317),(406,138551351476380),(409,136903426383968),(414,139652204601409),(418,74961665921339462178242693),(430,105015642783903),(431,140200551833772),(434,631425893744305110674795061368),(442,15237433991081509568537),(450,70126147096801536703266948),(451,36574359997418662925844516),(452,262474421489161483201370275844),(453,190088477613795643723285369790105210165707028899897353),(454,138554573168781),(455,108311694327940),(456,109411205955716),(457,116008275722372),(458,124804368744580),(460,178125984538628),(466,8560320698774204096645),(467,1031444175731146949),(471,954875284611965060),(472,1026932878649892996),(473,22016455613198549334353988434453447192413432250520),(477,1148557008301383839),(481,968384434159108228),(485,963883583378350214),(486,1035941177416278150),(487,1035945575462789254),(488,1035945575865442438),(499,184724061036560),(500,107598678058756989990314020),(501,15053020595190753755202),(503,112709740839044),(505,103367843486942513972305945),(506,113809252466820),(508,1387172460864380964),(509,120406322233476),(510,586853704731351957705168593062),(514,4575283464424686755886),(516,12147499094),(521,76473745654667421163258040),(523,1148538315932745878),(532,8117526774615312507028),(537,315820256148460409418912161102249963167880),(540,113260906135695),(545,9408852908468201922720),(558,11363649242107861958661),(559,9076798001594171441302),(564,981902380739747986),(571,9408708772936409096342),(572,1540282755446259734),(575,28412966809682178847457300),(584,616568497283720817802066059390),(587,1148557009039925461),(600,337600155543030895470603947192690024898712),(605,28412966863738020437475350),(607,959367338091946117),(616,9335047913376740638877),(621,139103322218524),(625,1139548160047816861),(626,631425893485996656496056279221),(630,1008928926440464542),(633,1144031963700273247),(634,12618104421206980812825),(637,12483674277),(640,8892344074404334141599),(647,8560320698775009566884),(661,15436906723),(667,1148550411634589886),(679,124825649627337670324174870),(682,8560320698774472663204),(683,16712073429),(687,1071984270166769830),(689,1148554810352246968),(704,136904701386921),(710,1121531562514907305),(717,13134604256868827963460),(718,15237433991081509568534),(719,93696104699460626340372505),(720,14499708363666732302394),(721,15089828501747556081668),(723,1148555359906750654),(724,140203705229375),(728,1639378441399271468),(736,9335097462319832473769),(737,1135039063399170220),(738,1135037413527748780),(740,124825391327875843876003871),(741,1648386740299874350),(751,93997782959210404992327709),(752,1144046262788145326),(753,1144045712428351662),(757,9408947495606993559729),(765,1396180210076278806),(769,3579060201952221798408),(775,136905372393641),(798,11437841561061196996633),(819,556767253001527639625914131648641593843741),(820,140200686117036),(827,1144052860663316666),(834,93696436993080272397582358),(839,140203706269886),(840,77078356088867936370335912),(841,9408965508355497320620),(854,1751936540138848260),(855,3481897),(856,1751958533056086060),(857,1787965337157812228),(858,1148557008100057247),(859,1823994134176776196),(860,1842008532686258180),(861,959366236768223379),(862,3514653),(863,3547445),(864,2393579378198651005213107135160345),(865,1148557009912447198),(868,12618104422856248451091),(872,3514649),(873,3547417),(875,3969690553638714945877731433676775144420655140),(876,3547421),(878,3514655),(882,136905774579814),(884,71335183677961894102401192),(885,1337586683192983560),(887,3547433),(888,32039854998555396720312336),(889,126035018231867610875183154),(890,1783483730447679532),(891,1819512527466643500),(892,72846340826363998915141768),(895,2531609),(896,11437512780696078565398),(899,6247269392052798127521004553142278),(900,1265575270522699796),(904,3547447),(908,954869236693827710),(910,3547457),(911,3219821),(913,136354877857879),(914,139654890127481),(916,32040297760945562395926534),(918,8781695141208258961583),(920,77078356138427326098120900),(921,981897982156013608),(922,1639378441399271473),(924,3383639),(927,3514711),(929,1026940575633997924),(931,15348127970173423058976),(932,3514721),(933,109960961769604),(936,3416421),(937,3481957),(939,292187098531873319065309487142),(940,3481959),(941,93998336375069806460190758),(943,116558031536260),(947,7121298997547902492832),(948,864771401797632064),(949,1134987379439861884),(950,1143994578694602878),(953,3449209),(954,3383655),(958,131951194325124),(959,963850593599782998),(960,981897982156128310),(961,3416445),(964,16712016084),(970,8892344075503711551645),(976,810742502202318997),(981,1148554809747972277),(986,1148554810352263352),(987,981897982155882520),(994,119989097627488584571437060),(1004,1607851595344543848),(1005,8523251547150365327510),(1013,292183169190855128898783649817),(1021,8892393620597305114799),(1022,711649014467035166),(1029,819750800968704151),(1030,292182262238091884605905018905),(1034,13208413748962578186278),(1035,13208413752811003355174),(1036,9408961006405741690977),(1037,1008886589873487968),(1038,1693419987123232809),(1039,8892371076208741654664),(1040,11437373174605322534943),(1041,26296534901074886576562205),(1043,12617964804669589348377),(1044,1085473625350774944),(1045,9408924972109419585729),(1047,9408839377876499710124),(1052,981897982156111924),(1057,1035953269896061033),(1059,108211478896886720403791879),(1066,9408979023553701355727),(1067,13208364209366676987945),(1080,9408965508355497320607),(1081,11474167581911202127901),(1088,15975402840918275301417),(1093,1031424932129874068),(1101,4706083583113257583045430704406660),(1107,1032508491543344742373878308905),(1109,1026930674324283433),(1113,1117012568181407864),(1114,1035953266741813289),(1115,13134545706772720951337),(1116,14942159953224739758086),(1117,8560329705973257527462),(1118,119860996194508),(1119,1035937876733272169),(1120,1112516666678870180),(1122,1116972980930379896),(1124,1148541615004549255),(1126,11437553330685045284895),(1133,10330568516986596392967),(1143,299616552193145467007030992916),(1152,299612623073582792313586130969),(1160,41210956504515735694680840013048119432),(1167,118479379190005248588890142),(1168,139653077966974),(1172,77078097884006443927199901),(1173,292182262238136920602178723865),(1176,9371981942711529709673),(1177,9335137994716411928752),(1179,869278299288141848),(1181,9408708772937214402710),(1183,76169447894168094276288566),(1190,12618009843414641926169),(1191,7261870196598804012851693875413014),(1192,3383607),(1193,18740379517029239962648584),(1195,1391629878721429524),(1196,140203706269907),(1197,347130055983373972343875418848068887773342),(1198,292182262238213470250569220116),(1199,1540282755446104086),(1200,11437512784544503603222),(1201,11437373172956055117855),(1202,140204713017564),(1203,11363716796102272589849),(1205,130306355986532),(1206,139104798736604),(1207,106115691282591),(1208,108203214782563847118823494),(1209,12080578612),(1210,16711680064),(1211,12885884992),(1212,2039961),(1213,1253496),(1214,16711352344),(1215,983064),(1217,1148557009375502556),(1220,869283245211238424),(1221,1253472),(1222,1843353),(1223,623997346740324037168890609694),(1224,257522661221316976361771155481),(1225,2548021),(1226,631405037375556232685008658455),(1228,8486529217774857560160),(1229,4464643547771903033364),(1230,76171219038349435975631020),(1231,11363739315200122454036),(1232,1148550412171165868),(1233,1148557009375584449),(1234,77078356138431175059841200),(1236,9408708773486836048025),(1237,8449437547607555735699),(1238,9408695262688423854230),(1239,9408668240540568223894),(1240,125358553636981),(1241,139654620700759),(1242,3416373),(1244,69822882502625414171771012),(1245,7010591510958125162646),(1246,140204444549304),(1247,1148554809747873961),(1248,72846340790327503502999688),(1250,9408924951217222000800),(1251,85838345315523856779345932),(1252,72845197092194933510815880),(1253,8560320698775009263749),(1254,116561118470241),(1255,9076816018191838306482),(1256,1148557009711120606),(1257,5829855722268025618455),(1258,9408965512754617892927),(1259,76171182117838041390874820),(1260,16980025518),(1261,1387172460595945508),(1262,828762948898160788),(1263,136903493091352),(1264,9335097462319832735945),(1265,11437512784544503603238),(1266,16979968157),(1267,9224480046622017282231),(1268,136903493484630),(1269,1387164214124494889),(1270,14905446628856175190060),(1271,7379566925379119857680),(1272,1139543212849692845),(1273,74357498236005667501957255),(1274,107598678076773038303895588),(1276,16711745622),(1277,76171219038349435975893196),(1278,140204578291884),(1279,26297162157928486757777430),(1280,139654688579710),(1281,17047691390),(1282,869295894964723869),(1283,16711868616),(1284,8523251547150365376678),(1285,10330613552982870114321),(1286,9408924974859943280809),(1288,12953493678),(1289,10330415389651463372805),(1290,9408830389920510238877),(1291,9076653869361651695667),(1292,11437373174605322436639),(1293,864776896871931929),(1296,7859141737249454235781),(1297,1148557009711120574),(1298,990909030104334357),(1299,1085498367650930864),(1301,9224480046622218576019),(1302,1400683259343814676),(1303,139654889152577),(1304,77078356174462718710292510),(1305,132504104681649),(1306,72845455265533977341075592),(1307,1121523316177813670),(1308,963857191877664901),(1309,136354543083640),(1311,16711950536),(1312,106115020210300),(1313,954849988259815447),(1314,9076694401758298259591),(1315,138553766912117),(1316,9408924972109151125670),(1317,900803498021822473),(1318,9408924951217289207968),(1319,1013416031312748701),(1320,8892199939423438373021),(1321,1387199402724466738),(1322,9372081014208897974367),(1323,125356406153333),(1324,8523251547150365376687),(1325,9408708773487305965734),(1326,1035937873579024425),(1327,138552693170293),(1328,138552693219449),(1329,1148553160883462334),(1330,1022418282630906004),(1331,8892402626148500578480),(1332,1067447680156934276),(1333,72846488431839036399018144),(1334,4464575992129231691817),(1335,9408947485157673500831),(1336,6937351642939749948146845980237846),(1337,103367511432038389123325971),(1338,8449437547608159715461),(1339,1148555360443285615),(1340,9076874545743393079471),(1341,38551668815298424077125357069942259849),(1342,1878056573507805204),(1343,8523251547150365401238),(1344,828761849185280148),(1345,1108009767241474226),(1346,9408979020804251001025),(1347,1950122414017257508),(1348,1148557005549920437),(1349,9408947495607329104049),(1350,37222603058978762911321896711393214600),(1351,16980123822),(1352,138550546129052),(1353,1148553160883159219),(1354,138551887863873),(1355,9408947495606255337644),(1356,77077913371533558647488681),(1357,1139516820879122592),(1358,9335065917328413089937),(1359,1387164214258737193),(1360,7047444454062500708488),(1361,1148557009710989502),(1362,10330320812410021150725),(1363,178128199131140),(1364,869299739899117598),(1365,77078171589914098054824056),(1366,13909236883231651323929),(1367,10330424396851120906248),(1368,1067478469435760805),(1369,178128199131145),(1370,981897982156210240),(1371,3969951915256404081234029026778228285875068969),(1372,9076667383459068944534),(1373,93696104730988573316341785),(1374,108312969494662),(1375,9371972902526926135401),(1376,342311506240749574),(1377,2454463750953809441887488074571801),(1378,138552895250556),(1379,9408924967160811806901),(1380,959376134184804486),(1381,224305472905220),(1382,106115019800604),(1383,1697874653382606856),(1384,299617157098853675141968347144),(1385,9298163434072474353694),(1386,178126320082948),(1387,16913195132),(1388,9408924972660920287408),(1389,107598678076773038438522948),(1390,138551351042169),(1391,9408965510005369061566),(1392,66498779337646440900370566),(1393,76170185763930494244798588),(1394,139654621298785),(1395,15680200863405396246536),(1396,138551350992993),(1397,9408911461862038323398),(1398,3088743),(1399,132506789404792),(1400,981902380337037398),(1402,9408947493957323702462),(1403,9150670547930928717944),(1404,9408979020804251230383),(1405,9408947495606255362220),(1406,1148548761762930847),(1407,1135043454063018081),(1408,7895918079571503816727),(1409,1396163716931960851),(1410,564567156877952006079993413780),(1411,2804215876716876439558),(1412,9408947495606255190175),(1413,1004420927826411550),(1414,138551887667265),(1415,15680200859556904206344),(1416,11474018942780788867080),(1417,9408979023553701093557),(1418,1130504673687797908),(1419,36573584959419950697750550),(1421,609136625549358428175966994566),(1422,1144052860663341242),(1423,9408965512754818957487),(1424,1148557009375371469),(1425,9408979023553700946079),(1426,881451091183166767883663024196),(1427,1148557009911996597),(1428,93696104744499372198453273),(1429,1067478469435760772),(1430,123159597752416),(1431,93696104915636158038458375),(1432,7674638256168252850309),(1433,1107991623487627433),(1434,11437274089914821238809),(1435,139651399524449),(1436,1148557009173799084),(1437,1139548160853319900),(1438,9335137974922451017888),(1439,1148550411634352305),(1440,114852565098911131977351245),(1441,8892375604549595537584),(1442,1148550411634647238),(1443,9408979023553701093566),(1444,131404995559591),(1445,567037293304356864596162691204),(1446,1139516819939516569),(1447,68915560935102388437680260),(1448,990912328840544404),(1449,8892375604550803300525),(1450,4706088545150464936051577227116678),(1451,564567156693471053444235296900),(1452,136905372786872),(1453,15237542081323005001750),(1454,1121531563320582328),(1456,4464598511229094764585),(1457,373894466224182261681051869204),(1458,1121527164602982497),(1459,9335174030110769250488),(1460,1148557009912316094),(1461,139651399524473),(1462,53198824209243672341971077),(1463,8892393620598513279152),(1464,1144052852139696225),(1465,3088695),(1466,9224480049372071608498),(1467,10330415389651731947542),(1468,10330613566177009647636),(1469,1148550411030347951),(1470,9224412492627606724791),(1471,5172571572729642436756382589108252),(1472,9408695262138332397718),(1473,1855549574849921128),(1474,72846082666534654052663312),(1475,9076883578784056991945),(1476,9408884439714182586569),(1477,1148555360108077278),(1478,1148548761964372158),(1479,1148550411231813822),(1480,76473265998789109008048296),(1481,616566986052645809671420412072),(1482,1148550410023714975),(1483,2353026940507877404979661744947236),(1484,136353804632183),(1485,93696437024583479422345241),(1488,138554572218465),(1490,1387177408398270484),(1491,1387172460595945492),(1492,1693419988264484917),(1493,9408852908468268695711),(1494,8892393620597372362921),(1495,126034501659974902867107860),(1496,1693419987324559413),(1498,9408852908469007302810),(1499,140201759989950),(1500,9408852908469007327386),(1501,138554573168844),(1502,1121531562716307637),(1503,9408924972659309617328),(1505,15237433991081979469849),(1506,1139548159443722414),(1508,1468229559052197894),(1509,9408663734191759081622),(1510,299617157098853675141968347156),(1511,1022438075987951764),(1512,8449599694789079015572),(1514,631425591254555267487008948396),(1515,12618577314011262107670),(1518,9335137994714801275044),(1520,140204712976577),(1521,10330307299411780313096),(1522,1148557009375518910),(1523,1085495065357164625),(1524,1026932878649892999),(1525,9335083949871347564708),(1526,140200484135007),(1527,1121531563320213673),(1529,1400686012485501032),(1530,136900472651816),(1532,9335137995816191819944),(1533,1130524467044843668),(1534,1008926177124515936),(1535,9335137999664684048585),(1536,299616552193145460409961259033),(1538,767599900499239686596781842456),(1539,11363649242107862130708),(1540,8560118009301034123397),(1541,76775275592795592061239316),(1542,954848886466486293),(1543,71939646596761015184359593),(1544,1387175209375014932),(1545,8117526774614708363397),(1546,11437373172956055117849),(1548,9297870650066969813079),(1552,1148550411634647206),(1553,9076870068535266394247),(1554,11437445230550093045801),(1555,1148555360108077246),(1556,93695551328666361425813529),(1557,1148555358832697527),(1558,76167972019532010070442038),(1559,8892393620597372477639),(1560,10330316306611169271816),(1561,1148555360645005502),(1562,9335137994716076343465),(1563,1112518865903722692),(1564,609136019573626447386241253544),(1565,1085497268072390852),(1567,1135026966690889852),(1569,9408924967160811864245),(1570,8892344059559182409887),(1571,1085493419445690537),(1572,1085493417432424617),(1573,1148550411030290604),(1574,76169447754543311553478708),(1576,1148550411030225055),(1578,107598678076772488547999780),(1579,140200551743647),(1580,1148555358832615596),(1581,9408979020801029611692),(1582,45036951140437893180497942),(1583,107598678058758090038738980),(1584,631425892784817696620036784276),(1585,140202632265839),(1586,53199193144132843315757192),(1587,132503634845865),(1588,72845197060661489580671112),(1589,10330568523584068886553),(1590,9408978994411810848921),(1591,299616552193145448315199102996),(1592,77078245480481431196590214),(1594,9408924972659376521391),(1596,9408848406517640323168),(1597,8892402623947866505385),(1598,1387164214124494893),(1599,106115691372716),(1600,76775681952659249403863214),(1601,107603142224867673034735652),(1602,8523251547150365376681),(1603,8449514115399096279176),(1605,4888516330822665503396764843049092),(1606,8892344075504718569632),(1607,4706083587042524787242653369860265),(1608,9150409306713055330424),(1609,74356280539203979342659716),(1610,74357830281905344559308966),(1612,10330568524683647590420),(1613,8892393607403165581487),(1615,9408956492908697215096),(1616,631422266376464884737781342367),(1617,8301904129064263000223),(1618,1860050971695439894),(1619,74960153085638142573183096),(1620,75263897376242568776720536),(1621,1148554810351878313),(1622,139104932503616),(1623,631425591254555265834251837612),(1624,77077913376036608720371869),(1625,626470506219354899280937099433),(1626,9297983259302731743356),(1627,8892393620597171101872),(1629,8560226109437797523465),(1630,136904567087273),(1632,77078356093388578293022750),(1633,9335137994715203707037),(1634,596757225156310956348273844374),(1635,315820256148460409418912161107197832716433),(1636,1148557009375207607),(1637,1855500640340590612),(1640,140204712665279),(1641,1148557009710866622),(1642,238047824478228),(1643,8892344059559383851165),(1644,4706083592785844875715963922743428),(1645,119860593524936),(1646,1391626030229389320),(1647,9335079428127026618500),(1648,98967322140804),(1649,8892375605649040023728),(1650,8412724196295184293984),(1651,8523251548799699968166),(1652,70124818818631641123307656),(1654,77077581330138582339649705),(1655,8412526037911579992116),(1656,72846304040963890478440617),(1657,207261498900500),(1658,8744301683124866555945),(1659,154484940767252),(1660,1139543212916793537),(1661,35666780058359724769517593),(1662,76471642451064060195110953),(1663,8892402627796626956433),(1664,1085497268139057319),(1665,1148557009375125661),(1667,8892393620597372199077),(1668,8486313017508107706533),(1669,1121531563320352952),(1672,626468995062080377694524375208),(1673,10330568516987066195975),(1674,864796143896592540),(1675,9408884439714383716527),(1676,8892375592454497632431),(1677,8621046651157975999391358970568708),(1678,215421214167868895066855833631),(1679,1130507972356915350),(1681,1148557009375125685),(1682,9408979020803848183967),(1684,1396220895697494038),(1685,626473226634530961219808526527),(1686,9335137974922383720601),(1688,70125372288515545213755527),(1689,8486511172590022500448),(1692,9408979020804318355639),(1693,631425893486010170043717460149),(1694,1022421581367271574),(1695,5132046386344492420580376065286249),(1696,8486529178192438960152),(1697,1035937873579024485),(1698,1035953272043544681),(1699,40047699464041621140919992578110488745),(1700,124809201172684),(1702,136903493484640),(1703,16711745632),(1704,116561722409056),(1705,626472924403044530714580517032),(1707,5132004285198932490058302759346201),(1708,16643981408),(1709,140204712886445),(1710,139102449573916),(1711,3763563672035219521540),(1712,1139534415615656142),(1713,1040457422299799716),(1714,123709353689128),(1715,9335169515514951745656),(1716,105015844151468),(1718,16644841592),(1721,123709353787444),(1722,9334921797191997907104),(1723,1139533863979843612),(1725,76473450416678704055328929),(1726,11363649242107862032389),(1727,4464575992130506760233),(1730,36572035423899014700122132),(1731,36573216024538476708044820)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728368,get4 s2728368 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728368 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1284471869f111d 0x19e0338045003e 0x2f4060ccf7021d 0x8146048cde8263) (w 0x1b2c5bb87dc84eb 0x30c43a80e30b3a 0x128430788e309de 0x35d40aa81c30642)) (q (w 0x9e413a827905de 0x14fa175c2ef0b26 0x16cc5b3832788de 0xd8e2ce8cca86c3) (w 0x2fbc309836105d5 0x128442c82ef0b26 0xda602288e285d7 0xa0405e870916f1))) (q (q (w 0x7c250836886d7 0xffe34f897686d3 0x114175865d06d2 0xe9a022c01f00ce) (w 0x19e59d8c350cda 0x27fc15c86090eb5 0x116022817085d7 0x277a1b4c24b13b1)) (q (w 0x19245894427894a 0x51408e825a885b 0x2de436e88b910e6 0x254c365870f00ae) (w 0x13c419d8081166a 0x23643ee81c91462 0xc9450d84a11076 0x10b401e80e312ea)))) (q (q (q (w 0x151a08ec2af084e 0x16cc2c282a508de 0x13345ab41459306 0x10bc1e58cdb0006) (w 0xda45bc855f016a 0x1734040861f0d96 0x20642bc819717ca 0x2c8423988d71462)) (q (w 0x10b407189750942 0x5160a2856284b7 0x514213811d04b5 0x4745938874823b) (w 0xdbc573411d8942 0x51608689530d9e 0x96e4c8860d05d5 0x11408e8a01003d))) (q (q (w 0xd8208ec171003e 0x32b2175cb5d0c26 0x11400f811d0d3e 0xd8634f8974823b) (w 0x1284655831b11c6 0x7c08e804505d2 0x2d84486401f82e2 0x217c48a88411216)) (q (w 0x127c66482f6808b 0x4764b285ab008a 0x174c43d821d1671 0x29b433384070b62) (w 0x24343f1804517fa 0x22c448a88411216 0x47426a84cd10be 0x2c845f083210e46))))) (q (q (q (q (w 0x1e3438f87910cf2 0x29f405e8142808b 0x127c32f87cd0ee2 0x24644938abf14ae) (w 0x26cc4a4886d109e 0x204a022c045023b 0x24320a1c7f11802 0x2454420890b1afe)) (q (w 0x146c347417190be 0x19a451985d50706 0x125c2dd8311151e 0x11408e8be102e2) (w 0x174c5ca895a808b 0x13341b9837b17fa 0x16cc5908983092e 0x1afc46d8706823b))) (q (q (w 0x2ea405e877b0da6 0x34fc24f82370f9a 0x1fc43158bf9151e 0x232c427893d1232) (w 0x4744d9894910da 0x29aa08ec32108e6 0x86c6688bb71af6 0x125c266831117fa)) (q (w 0x16cc590831f1306 0x300424f87cc82e3 0x34fc51981011026 0x18ac5fc831f0622) (w 0x252443689190fe2 0x114190811d02e2 0xdb400f86790d56 0x229c30d8ab6808b)))) (q (q (q (w 0x1dc43a8877b0d7e 0x18fc00f811d8cbe 0xb643df41718c56 0xa5c14080bd10f6) (w 0x197c3bd86bf0532 0x24543158ce50c7e 0x210442f890b0346 0xdbe22288d286d3)) (q (w 0x1f8a213c5d70bea 0x33940b884e106d2 0x217c48a88411216 0x1a020b8c045003e) (w 0x27ac30d860b1906 0x68c3a884d5114e 0x1dc435f88d506d3 0x295c455865f0ef6))) (q (q (w 0x359424d88df0936 0x35cc022863f02e2 0x264c466417182e2 0x25bc14088050532) (w 0xc7c59e838310f6 0x472216c3111466 0x339448588410c7e 0xdbc6bd411d803e)) (q (w 0x13745fe81a3085a 0x242c52b811d099a 0x7c42f89151082 0x33ea08ec171008a) (w 0x4043f9836f89ee 0x18fc18f83111466 0x127c3d683210fa2 0x1dc435f8368885b)))))) (q (q (q (q (q (w 0x15bc1b4c65f0ef6 0x1f92237c63f086f 0x1f0440384f719f6 0x18fc519810108de) (w 0xc4418f8321093e 0x4062168d5914ae 0x43405a849b0715 0x1fd406e8157179a)) (q (w 0x1b4c3e9868308e6 0x127c3d7865f0ef6 0x295c19081d10c7e 0x404434883319de) (w 0x11400f8171023a 0x4062c388d2808b 0x47618f85b31a22 0x133426e842717f9))) (q (q (w 0xc445478a33023a 0x1e84238411d8b66 0x28cc64d41718a8a 0x111c0e8c311151e) (w 0x186c3368171074e 0x1354340831f0c32 0x7c02285b3023a 0xb9c1af8060808b)) (q (w 0x2012030cb210caa 0x2f944a882711042 0xa8414c890d0dfa 0x16ac030887b0502) (w 0x22542398d5b12ca 0x274208ec85f0346 0x174c32a8b39012a 0x21ec1408386812b)))) (q (q (q (w 0x4742668bfd012a 0x2464590862b0c72 0x217c0d188950d3a 0x21044858ce5003e) (w 0x964411411d803e 0x2edc5ca85f5100a 0x4044f841718ba6 0x25443d81711a2a)) (q (w 0x13343f18bfd0ba6 0x4742d9898309c2 0x225434e89191642 0x11400f885f122a) (w 0x20d419d82428203 0x49409c80fd16fe 0xca424f812f1a06 0x20dc27c8bb50606))) (q (q (w 0x13542398679109e 0x126c46a40fd88c2 0x295c31c80fd06d2 0x47627c8b8a81fb) (w 0x19f407e8abf1086 0x10dc39940fd8b76 0x166469541258e86 0x174c24d86510d1e)) (q (w 0x111c26a885509fe 0x213c31c83688273 0x49409c8927157e 0x18e433e85b901fa) (w 0x2afc1b440fd94ae 0x13544b2884f124e 0x3f607e8a570c72 0x20dc44b8cfd06d1))))) (q (q (q (q (w 0x40402280fd0d3a 0x4046b98a570c72 0x238a07ec1011476 0x49626a849b1306) (w 0x4940b8c69d111d 0x126c46f81258936 0x116022810101fa 0x149c4108cc11219)) (q (w 0x1c443a8852f0c16 0xe5c32f877b0ee2 0x18a431c80cb08e2 0xf6c67f879e81fb) (w 0x43425983d900b6 0x1dec05a86d308e2 0x5a4071865f179a 0x1f8c23980fd0f7e))) (q (q (w 0x24543148639064a 0xc8c2ea8b3910f6 0x59207ec9650b56 0x13a419a880501d2) (w 0x18544ac8a231646 0x21ec48a862901fa 0xc8c4ec85d51672 0x406074826281fb)) (q (w 0x20140e4833b1a39 0x1e7c5ca890d02da 0x96413782470af6 0x234c22285f50bde) (w 0x3f4266867f17fa 0x27642ea8b3910f6 0xc8c59083250fc6 0x3394420831b112a)))) (q (q (q (w 0x225207ec9151216 0x3f448c869d0636 0x3f6022801f122a 0x31420b6c1670219) (w 0x11243cf42438a1a 0xdc412c82610bea 0xcec50c89510e2e 0x724121880502b2)) (q (w 0x2be404a890d10f6 0x13344ec8bfd0baa 0x1a7448c8b211306 0x3f42d9831b112a) (w 0x7c48a88410fc6 0x59207ec045064a 0x56607484f7068e 0x98e3d489890a01))) (q (q (w 0x9be27b815712b9 0x212138c31b0089 0x126c09480050192 0x1edc042c461176a) (w 0x2c8424b8d250272 0x127c3e683130cd6 0x1eca173c4d5064a 0x114173869d093e)) (q (w 0x1cca173c27101fa 0x125c6928139010a 0xc94427866b1642 0x2ac4630408589aa) (w 0x2c1423084f908e2 0x19ac26a81390936 0x2f321b4c4971642 0x1d0c0b486290ade))))))) (q (q (q (q (q (q (w 0x4a45dc8ab5001e 0x13541928d250272 0x2d40648b210cd6 0x40c17c831306d2) (w 0x4e469282ba8273 0x18e418980851a46 0x126c44740859242 0x21407e81398d3a)) (q (w 0x9c402280fd05ce 0x492042c0fd1476 0x3f402280850636 0x11607e849b11be) (w 0xa2042c5951a31 0x9e42ea802f0c2a 0xe8c44d40fd951e 0x12cc1ee83db049e))) (q (q (w 0x49610884710052 0x21ea138c63906dd 0x266460582e78502 0x22c12b81d703a6) (w 0x175c138880512de 0x1f8c2dc80bd17fa 0x186c23083210d02 0x11cc07e8919024a)) (q (w 0x217c547821104f2 0x3f648a898b0f7e 0x266459c82e71335 0x2a3c1088be10baa) (w 0x234c133879e84e3 0x20146c2815502ce 0x99e54780e3022e 0x355c4dd856716c5)))) (q (q (q (w 0x21ec16b8c8f18fe 0x9e4485862904ce 0x9c448c8a8f0422 0x2d46bb863910be) (w 0x24544c587bf01fa 0x21446940fd8636 0x13742668bfd04f2 0x266467188d2810b)) (q (w 0x21454742678ace 0x9c61ad8b94810b 0x11407e801f0109 0x18540924085803e) (w 0x279440282691646 0x2f438887e31652 0x197c4cd877b016a 0x24543df890b0c52))) (q (q (w 0xff207ec85f0502 0x2f945e282470496 0xbd407e85671332 0x225448a806110f6) (w 0x1864b28d5b0cd6 0xa422b8bd712b1 0x2f343b780b50e72 0xa631c84730cbe)) (q (w 0x33b41e2861f15c1 0x159c4cc8c0f11a6 0x2ce443d80e30052 0x1f8c13485d502d2) (w 0x18419289d90626 0x18a431c84731ab6 0x245444a87bf1216 0x2f46c3887a8053))))) (q (q (q (q (w 0x22540b4885f012a 0x1b5c10f86f680c3 0x13d41b8860b050e 0x90c402833b1652) (w 0x5a448788b1046e 0xd445c89d9083e 0x1b4c3a88739021a 0x1dc43b7871d0e22)) (q (w 0x22c432f8bcd0ef6 0x38c0b486290c72 0x174c1918b3910f6 0x99c13489d881fb) (w 0x1f8c5fe806101fa 0x1efc01484e1099a 0x1a7448c8b21165a 0x1144858085112a))) (q (q (w 0x2ff2014c01f122a 0x19c030c4cd09ba 0x319c3fd821a810b 0x16cc30c866f0b82) (w 0x1fec54740fd8b12 0xbfc633412584f2 0x174c2f785f1176e 0x49444a869d1232)) (q (w 0xa42d98589010a 0xa6022801f122a 0x3c3c0880d0ff9 0x1edc41c8007001a) (w 0x13a427c85031192 0x17541ac86550d1e 0x2c8418d8321005e 0x3e5478639093e)))) (q (q (q (w 0xc843f880bd1335 0xa0424f87cd0c72 0x24c467888e2810b 0x8645278142824b) (w 0x127c3e680851112 0x249c3148125033a 0x3e5478279001e 0x31ec47183591719)) (q (w 0x2a3c13c800f0bae 0x15f40eb855e801f 0xa4c1e586250cb6 0x14bc00280030a4a) (w 0x2d423883970762 0x118434085ab0536 0x85c26a83f10cda 0x3419080d2810b))) (q (q (w 0x127c26a8b05000e 0x16e422685f4824b 0x9e463d8085024a 0xff424d8112810b) (w 0x118434086250bca 0x492089c4d50cda 0x35c01f41258936 0x305405c80bd0682)) (q (w 0x11c41cb859b0f72 0xa6405a81a9034e 0x1a042ca861b0536 0x44c09285b9056a) (w 0x1744127852b0cb6 0x1c4435f8751010a 0xa045d8877b0ee2 0x85c24f827908e6)))))) (q (q (q (q (q (w 0x1a0c26a8a8f046e 0xfe157803d14ae 0x1f94042c0bd1821 0x1dec3e086bf0642) (w 0x127c6b98bb1007e 0x44e24d8874807f 0x165451c806d1915 0x31fc64781d31376)) (q (w 0x9e416b8219153a 0xfc089406d8422 0x11cc24f8a8f00da 0x12c1b98256807f) (w 0x75c2af8d470796 0x84413c8d450ba2 0xfc239849b0ace 0x114014800f151e))) (q (q (w 0x22c3ff403f8636 0xae419a81c304ae 0x1dec0718711182a 0x5645d8828104c6) (w 0x18e424f801f1ae6 0x111c2fb856718f6 0x135454785d704f2 0x11cc52b806d10ea)) (q (w 0x2a3c2eb8c7b001e 0xfc18d849f04f2 0x1a3a007c029008a 0x3c51d403f89f2) (w 0x127c3dc400f8052 0x1c4431e406d8936 0x197c2ea877b0d1e 0x2e2c1818d450436)))) (q (q (q (w 0x18e423084f9176a 0x2c846ad885919b6 0x22e52b84d50cd6 0x2e405f80350d6d) (w 0x126c04588e2806b 0xca468188748117 0x356c2308bb50606 0x340c069411389aa)) (q (w 0x1e040038b05001a 0x40c26a8b210226 0x64a089c06d11c6 0x126c089412581ba) (w 0x2d5a045c06d0116 0x2ed409480050192 0x2c846928cdb08c2 0x13544ec8217064a))) (q (q (w 0x4e4045849b11c6 0xf3c5f484708117 0x94468a843b0276 0x19443478c8d178a) (w 0x174c6ad84ff0c2a 0xfb426a866b10aa 0xd437b4113888e 0x2f340868339066e)) (q (w 0xa040718c1518fa 0x1dec35f86d30e22 0x18e432f876f0e72 0x11cc08988e2806b) (w 0x10ec01283ce8227 0x1a3c646818f04a2 0xfdc1f684ff1a4a 0xc8c4ec85d7088e))))) (q (q (q (q (w 0x175c2fb857d11c6 0x111c23989d904d2 0x13540898325093e 0x126c04581710936) (w 0x3c022802911be 0x19a007c0290936 0x13540078b3b01fa 0x96a007c0450052)) (q (w 0x7c489402581c6 0x7240124029801e 0x3c24d88dc808b 0xcd4631400f8052) (w 0x38c3b78aad0a9e 0x19e05380d28053 0x4c2045ca2d1829 0x11207ec1690346))) (q (q (w 0x7c46940458c86 0x3c24e800f0942 0x7e0c58d2c801f 0x68c1908c0d052d) (w 0x197c3bd86bf107a 0x3c3dd88f30c72 0xd7c27c8a968227 0x1a042dc8233117a)) (q (w 0x195442a8d610cd6 0x31627f80c48253 0x254439c83b514e1 0x4340e186cb0abe) (w 0x4c6071864712a6 0x164c177827904e9 0x9e42c489a48273 0x224447b88f112d6)))) (q (q (q (w 0x14b433c86a70d36 0x56627c88bc8287 0x358445e866d0d01 0x9e415a85f9088e) (w 0x11e20b8c5b30b12 0x1dbc014873909d2 0x3c467402981c6 0x67618d885a831f)) (q (w 0x26c440e877b1102 0x866007883d11d2 0x21dc3488d7f10b5 0x23c454288eb0432) (w 0x239c0c7869b11ee 0x90e00788e9107a 0x91e32782db1a15 0x357212dc3b31179))) (q (q (w 0x12ac3dd80e3022a 0x216c12388770502 0x90c47988f10636 0x20f4473818f11d2) (w 0x184c5a34243801e 0x33442c384e50dd2 0x23dc478896b063e 0x14b447386790d36)) (q (w 0x216c360897e84c7 0xc8418d88770fbe 0x3c479883d048e 0x3c4788643031e) (w 0x2ef46a988f0848f 0x162c12388eb0c96 0x63c121826311e6 0x33fa121c00f11ce)))))))) (q (q (q (q (q (q (q (w 0x11444ec82478baa 0x514179805b0f36 0x63c15781c901c6 0x20f42b589bd1122) (w 0x31520a2c00f11d2 0x1d4c39088b7154e 0xa5c06c87030d5a 0x3f405e805700b2)) (q (w 0x3c4548d030fbe 0x2c9c42d86310346 0x224441e814510ee 0x91a07ec00f11d2) (w 0x12dc3cd8bc508a2 0x2ffc098825b00b6 0x34e42e6833510ee 0x3f4475881917ca))) (q (q (w 0x25ec33588f1107a 0x1a7c47b897f02ea 0x1a9c0c788f30f12 0x3c121889111ce) (w 0x8246848b8081fb 0x64c45e836701aa 0x11cc27484b7032a 0x13c4495413190b6)) (q (w 0x2f409886b51002 0x18843ef81ad0c86 0x2e4c681809511d6 0x16cc42d82f31aa6) (w 0x5d407e89831a76 0x1e244de897b12fe 0x1a7c47988f711e2 0x63c12188910d4e)))) (q (q (q (w 0x23204ac00f11ce 0x239c5a6880109e2 0x332443b831b10b6 0x1dec35f800f012a) (w 0x23ac2b48bb1095e 0x3324542885b10ee 0x26c447b88f10636 0x63c23988f30d36)) (q (w 0x23600788e911ce 0x1b2c08480bd1ab9 0x70c6ba859d02aa 0x9e4656885b0272) (w 0x38c47b84ef11e2 0x32a43dd89bd10ee 0x23417784ab0b2e 0x3c473818f08e6))) (q (q (w 0x23c2046c36d012a 0xbbc2c686131966 0x2342c7814311e6 0x25400788e7031e) (w 0x81c37e8a52811b 0x200412583e10102 0x17545918a230bee 0x23c418a89e518ce)) (q (w 0xdac3ef82810c92 0x21dc25587bb01c6 0x23dc4df885b05be 0x23cc0c787890d3e) (w 0x25404688910d4e 0x18c4040c00f11ce 0x23dc4df885b11d2 0x25447987890d3e))))) (q (q (q (q (w 0x239c04688910d4e 0x254469440fd801e 0x2de427486cb16d2 0x191c07180bd0fd6) (w 0x330c27184d08263 0x260c04081310fbe 0x1eec43b885b01fa 0x12ac16f866b137e)) (q (w 0x23cc47b88f10f12 0x23444886a70d3e 0x63c00788e7012a 0x63c10c8d508103) (w 0x23600780810a2a 0x15bc4d8801f0225 0x23443b84a711e6 0x20f4474818f0102))) (q (q (w 0x7e007819d001e 0x24cc046c26d151d 0x23c4040818f003e 0xb743bd401f801e) (w 0x3c41e8281103a 0x7245f98a18812b 0x56207ec56f0c8e 0x15ec0628b8b0492)) (q (w 0x349440041138cd6 0x216c08988eb01fa 0x1a7447b88f1012a 0x20441e818f1362) (w 0x3c474801f1122 0x3f625388f2812b 0x3c040818f012a 0x1a7409488f6812b)))) (q (q (q (w 0x21dc00f889111e2 0x3f40078081012a 0x2560078081031e 0x161c2f785d31ac1) (w 0x23c44b58983089e 0x14b433c869d11ee 0x224404a811381fa 0x2040c7800f003e)) (q (w 0x9e44d18c7a803f 0x110c2588800812b 0x1eec01a815502be 0x23b445484730952) (w 0xd64d8865d11d2 0x1a02098c8231001 0x224433580350b72 0x63c040801f012a))) (q (q (w 0x9640984035801e 0x136c27f8bbf1942 0x22442ca80351ac2 0x63c040801f012a) (w 0x12a43dd4035801e 0x340c3ef8c010263 0xd443b83bb1002 0x63c040800f1362)) (q (w 0x13e45ff88bc806b 0x19ac0628b8b0b9a 0xf8c1cb82228273 0x1ab408686e100a6) (w 0x1b4c3a883b50772 0x1dc401480bb016e 0x5a432f8bcd0ef6 0x21dc25487bb01c6)))))) (q (q (q (q (q (w 0x216c19281290fbe 0x23ac2938569006a 0x165404a88910272 0x2040c788a9089e) (w 0x18e4474801f03d6 0x3c478800f1362 0x1adc1a086f68053 0x21dc0508c15039a)) (q (w 0x18c03482d70ebe 0xed41dc891107fa 0x205c4b883970386 0x1c443a887750a5e) (w 0x1dc43b781a70352 0xa545d4823b0ef6 0x197447688a908e6 0x165413c89b10c72))) (q (q (w 0x15a429387bb0b56 0x16545b7819d11d2 0x12a413c8c7b0b8e 0x23dc34e889111e2) (w 0x63c040801f0052 0x33e44754035801e 0x23c413c8c7b006a 0xa447b869d1122)) (q (w 0x7c040818f001e 0x2040c7800f01fa 0x5c408988908053 0x20400f802911e2) (w 0x2fb2007c00f031e 0x18645c8401f866a 0x3262014c5b31676 0xb640bd403582d6)))) (q (q (q (w 0x2560f18a088103 0x2a9205dc0590b45 0x16450940fd80b2 0x4a65608c068227) (w 0x2dda073c0e70f89 0x2e435c413981c6 0xe841f14143817e 0x163c28741458b1e)) (q (w 0x57e68089c882b3 0x1ce42ce854b08f1 0x34f40fd82cc82d3 0xe520b8c6210c26) (w 0xd2c673417b81ee 0x118450a418f99d2 0x6b605e8bcc833b 0x38607083b908f1))) (q (q (w 0x151210cc45b14e5 0x86a111c1bb075a 0x19cc12f855b042a 0x2cfc2d386190ce2) (w 0x29d210ac3550b9a 0x2b3c32f424381a2 0x7160e28290848f 0x2382038c40b00e1)) (q (w 0x245c47a82498936 0x18ac679865e84b7 0x99e34b88f484c7 0x1440f2427591ce) (w 0x2e6a0f2c55d0ab6 0x92c3b342918c82 0xb6606d8bcc856b 0x233a16ec00f11c9))))) (q (q (q (q (w 0xb7e00788e5091e 0x3c24d848711a1 0xb5c4dd42df85be 0xbd630a84c085cf) (w 0xbe602d8167048d 0x30aa18ac0510599 0x374137432589f2 0x2f4092426f8c7e)) (q (w 0xce63158c008653 0x23ea1b4c6351211 0x16c618436b8b66 0xe1e5b989e286df) (w 0xaca1c5c65313a1 0x3c57f43b197e6 0x676267819c8767 0xeee2ec83c715d5))) (q (q (w 0xf3e08680130211 0x191c0e783b90049 0xee60c6809c804b 0x192c29485730ab5) (w 0x2d140288c2087b7 0x6ec53289ca80a3 0x107e2b985428817 0x30e41c1828f1465)) (q (w 0x10b605380fa884f 0x2702045c2810115 0x3c42e44378b26 0x110e2b6865e8877) (w 0x186c2e983cd0909 0xf36329868d0d1e 0x26d43a889f508b9 0x1c0a0d4c1a90c62)))) (q (q (q (w 0x112614086fd1a36 0x15842ad824f0bc1 0x8441ac832e88bb 0x764101432f85fe) (w 0x36c50542d185a2 0xb2c0268a5a88df 0x2240c28b059e 0x68c06c44a58172)) (q (w 0x280c4a444af8172 0x7e637581f88963 0x12f60e48527172d 0x134632782db16b9) (w 0x252a26dc5b50a7d 0x1a8448c44e38d42 0x3c4a588e30936 0x139625880df1212))) (q (q (w 0x2f414b44f791ee 0x14362038ac08a03 0x14462e883d70abd 0x11441e2805f07c5) (w 0x108e21187288a4b 0x37c484800f145d 0x177c15c40df8962 0x107a258c2810392)) (q (w 0x9e4102441f8a52 0x12441ed454b85c2 0xe421edc5290dca 0x32da054c02b0152) (w 0x16242fc44918b7a 0xfdc273454f8b6a 0x94c10d458b87da 0x166600180d28b2f))))))) (q (q (q (q (q (q (w 0x165a2cdc64f0cc5 0xbfc2fc85f70466 0x192453181fc8b2f 0x71614381c483fb) (w 0x14ca2d1c50b1251 0x17444ce45a583da 0xc3a2d8c30f063a 0x2d0a2dfca0504da)) (q (w 0x16d461d45c18896 0x5660da81588ba3 0x177e5a280510795 0x30ea2f0c65515f5) (w 0xec59745ed8b6e 0x1816244885a8077 0x1ee1cf807b0839 0xe2a21dc6050875))) (q (q (w 0x21621c5c5d30a12 0x2bea21dc86b0876 0xefc0a246058ca6 0x31c238414580c6) (w 0x1662063c3a108c6 0x9ac18743bf8012 0x2f1412989d084d7 0x1a4a2ccc66b0d1a)) (q (w 0x2fc252460b9342 0xbfc1148d68894b 0xda64d983688453 0x18ce3de80bd0fc1) (w 0x5c1cc463590ba 0x18f60078942802f 0x18fe32c83c513e5 0x170c25c8b87187d)))) (q (q (q (w 0x14fc0db84710832 0x358c23180c91456 0xe943b586590742 0x15d447a85290c7e) (w 0x1cb412982cc8c83 0x32129c65903c2 0x10541d785c3170e 0xc4c15285430a82)) (q (w 0x14294865914fe 0x119c05684630426 0x14a432c8a8305fe 0x1c9447942138516) (w 0x6dc1198540854b 0x14a40f0821b08cf 0x19b400646578426 0x2b84152465b93c2))) (q (q (w 0xf2c312865b163a 0x94c16a80f5015a 0x86c68b8c9514f2 0x22ec2ae843108ce) (w 0x196400482130cae 0x29d2056c28b0a52 0xb60dd83a5005a 0x158422e81e307e9)) (q (w 0x14a432c802d1926 0x233a109c0ad0516 0x15840f1875f074a 0x117629480ad0cb2) (w 0xfdc10d84691505 0xe942a083cb0b6e 0x233a1fbc0030376 0x11741fb875f0c7e))))) (q (q (q (q (w 0x97c056828b0cb2 0x2762152c529054a 0x22ec027845d84a6 0x195e294828b03c6) (w 0x117232dc0ad0ebe 0xb4c145865b1472 0x16cc1c7853e85a7 0xb4c01682130cae)) (q (w 0xa94056828b0a52 0x254016875e8427 0xa2c2948353059e 0x19e456e4095815a) (w 0x23dc109809511e6 0x17741e588ba812b 0xe944ec81e10e5a 0x84e294865b0006))) (q (q (w 0x86a04ac09511ea 0xeac23385c30626 0x6ec1fb85430a82 0x156c39681e30722) (w 0xa2c29486590aba 0x18fc1d742a5815a 0x275c2a081bb157a 0x189423483f10b86)) (q (w 0xa2c294865913fa 0xa942e68213015a 0xb4e29484668427 0x291404ac2d50129) (w 0x14a432c81e31176 0x84c056875f0516 0x25401643af85a6 0xa2c2948213075e)))) (q (q (q (w 0xe941e5402d85a6 0x94c45d804f0722 0x14a401681e10bba 0xb615280ad0516) (w 0x11841d384db0015 0x13c16683090c4a 0x86c14585590796 0xb4294825f16a6)) (q (w 0xe3a04ac5cf0cb2 0x1d2a109c5431396 0x78c152c2130376 0x14a405680950ac2) (w 0x84a04ac659005a 0x156c0f183910376 0xb405685290aba 0x6ec3be43098cb2))) (q (q (w 0x119c1af42138426 0x13c12982cd0616 0x14a410981e31176 0x196401680ad0516) (w 0x1a5c40d41e38612 0x14fc2d986410936 0x18fc1d283a109ee 0xc240f180950b9a)) (q (w 0xb60568529005a 0x2b415240958912 0x27ca04ac0950a52 0x170a0f1c6590792) (w 0x150400383130b9e 0x14a41c78abd0756 0x150c0dd875e8427 0xb4c10d89cf0426)))))) (q (q (q (q (q (w 0x19642b0855b03c2 0x78c04a80ad0516 0x170a04ac529005a 0x18940f08c950cfa) (w 0x1c4e784650436 0x6ec2a185410756 0xa2c32c82d30722 0xf1c29481e3015a)) (q (w 0x2372016c02d012a 0xb601685750ae2 0x14fa04ac00f11a1 0x347c34540ad874e) (w 0x84e117841c83c7 0x17b2117c6a51229 0x2f45f142538742 0x3f468986b2854b))) (q (q (w 0xb4e2b983da81fb 0x182184c65d06d1 0x140c63c406189aa 0x1c611280708617) (w 0xb9a112c54905a5 0x191c36442d386a2 0xc4e068840a85cf 0x10da192c6710649)) (q (w 0x161c2e0436985de 0xeae2bd8524871f 0xbc21d7c3511421 0x191c07542f18c8e) (w 0xf2631b844281d7 0x165a10ac6550429 0xa0400d43cb8452 0xf6e2c38d3a8037)))) (q (q (q (w 0x53206cc0b901b1 0x18ac0d6414d8c8a 0xd8e0718362835b 0xea1fbc56b0979) (w 0x15a4492403b8c8a 0xb5c642440b925e 0x84c104441d98fe 0xe742e842138b6a)) (q (w 0x476338811c886f 0x110e492856f1099 0x20f222ecb3f15b1 0x14c2232c8eb0ada) (w 0x31fc1624467843e 0x5bc3cc4469859e 0x54408c80830266 0x18bc4b34083829e))) (q (q (w 0x4ce16d8a508233 0x191c413842308f5 0x311c10d414f81c6 0x5be69e89bb02a3) (w 0x546310828f02a1 0x5be163828f02dd 0x29415c8ac10b49 0x38c0a7860d0c12)) (q (w 0x3c42640a580ae 0x19c421b8c3e829f 0x41608287048847 0x12f60cd80c90559) (w 0x26d460380bf0035 0x1c343ac86af0e16 0x23d226dc2b90037 0x253a292c8e10942))))) (q (q (q (q (w 0x1dec3b787110eea 0x156624488f48a87 0x15b40e485430791 0x126c47a45438c6e) (w 0x204457e8ae88ab7 0x13a427784f11296 0x18040a684bb0b8e 0x152c5d0455d8bfe)) (q (w 0x4fc102454b95d2 0x6cc2c7854a8ac3 0x15740e181c9109a 0x245c3158a4710d6) (w 0x6cc18685608a97 0x5cc3d2456185c2 0x14c035810d0b2f 0x21ac252899e8b4b))) (q (q (w 0xf3c0b587ef0632 0xd2438988c70002 0x1534379400186da 0x116c389847d0b42) (w 0x190c15880010692 0xac61b681cd01c6 0x25844358c431285 0x5943bd84e90e22)) (q (w 0x1296071863b0cbe 0x18ac52381b310d5 0x252c1ad84a48a9b 0x1296071816509de) (w 0xac627584f10561 0x130c1f48bd11249 0x1741c4843f0a32 0x2f3456883cf016a)))) (q (q (q (w 0x115c22c816111c2 0xb9c23d84790002 0x23d446389390562 0x1afc0e6802501c6) (w 0x1ce43b887510ef6 0x197c3bc87490ede 0x2382158c69b0c76 0xfa607185150a96)) (q (w 0x149c298850d18bd 0x14c10181b3124a 0x5ac01a80b715a2 0x21ac17083190fde) (w 0x1afc3a8813f13b6 0xac43bd877105f6 0x18ec0e183e90cbe 0xac6426802501c6))) (q (q (w 0x13bc27882870001 0x1afc1ba82b91606 0x197c3bd876f0e22 0xac40a6855d0482) (w 0xac601280e30c76 0x38c31d855d0761 0x129460c81648763 0x59607182b107d2)) (q (w 0xa640cd8c691285 0x169417d82b90386 0x1afc38884a30f96 0x197c3bd86d3050e) (w 0x238431c8a4711ea 0x160c0b2892e8563 0xb841018ce90336 0x1f2c2d282b110d6))))))))) (q (q (q (q (q (q (q (q (w 0xcdc450813f0946 0x1b4c15c82b70386 0x18e432f877b0e22 0x23d4523828705f6) (w 0x245a158c84d11c2 0xac647082b10ab6 0x31142e38a550d0d 0x1c4456e878b18f6)) (q (w 0x252c1a08665056e 0xa1c31d844f15b2 0xcde17d8c6708e6 0x1a6c4a5831717a9) (w 0x245c57482fb18ce 0x159c4a1840b066e 0x21ac42688e10562 0xbee0b581ac8563))) (q (q (w 0x9ee4a1827b11c1 0x1d5a19bc4a311c1 0x31321a0c1c90c8a 0x8321f4c0d501c6) (w 0x16dc3344457836a 0x129613c8a0d1532 0xafe2e682bf06bd 0xfda275c1830f49)) (q (w 0x17340fe43f7833e 0x19c4283868c83fb 0x2d2469881e68a1b 0x16862ff8b5a8abb) (w 0xf5c48b8b4516e1 0x250c47084430936 0xf5e426856d125e 0xa345ba865116e1)))) (q (q (q (w 0x2b245a8876b0972 0x11841d08529074a 0x252c62b8ade8b83 0x173e27884ef1022) (w 0x1f6c32c82bd16e9 0x221c408835d198a 0x11fc06a80e301ba 0x1fbc0b580bd0b9e)) (q (w 0x2f4426784b9096e 0x170443581bd0056 0xef44838c3f08c2 0x96c1f18489076a) (w 0x94c21b83ab07ae 0x110c2b38d630742 0x2384228856d125e 0x1f2c47a884d1286))) (q (q (w 0xaf425188f4857b 0x21c414942bd91c2 0x204400285070242 0x118430181bd16ea) (w 0x108c61f83b50b82 0x19440288b450b9a 0x94c6b185291712 0xaf43d2805b086e)) (q (w 0x24bc47a84a30f96 0x110c470884d0ada 0x2dd2090c5671286 0x30fc147867508c2) (w 0x196412f8b870436 0x97e21b82530a52 0x245a090c12116e1 0x238447a81210936))))) (q (q (q (q (w 0x4842ac89068243 0x1a6c48b412191c2 0x23d415ec49b0527 0x2f421aecb451296) (w 0xbec01587ef099e 0x245c2e0886b037a 0x30fc071849b08c2 0x97c21b87cb110e)) (q (w 0x23d46b182530946 0xef41e289070c72 0x97e090835d0782 0xe8c470435d9286) (w 0xcde19b88f48757 0xb4c3b5804105a1 0x153428788f485a3 0x63e0ed818e8783))) (q (q (w 0x2ee08480bb021d 0xf5e11a841b0b89 0x108e21d86a112e5 0x28c05d8727002d) (w 0x30e2051cd131582 0x8c28740bb94f2 0x189221dc61f070a 0x2df2057c0b1015e)) (q (w 0x217a058c21b13fa 0xf3c1c444238846 0x5844a680dd0432 0x544163444389e2) (w 0x1a422b42c785a6 0x216424d885a88af 0x153606e847888ff 0x29a2211c47f0845)))) (q (q (q (w 0x15f456c447f846a 0x1a141ba455984f2 0x38c3bd87110ede 0x274208807c8b83) (w 0xc5c11482511542 0x12ac468407d9422 0x16ac1504251920a 0xa864c1896511f6)) (q (w 0x2392208c2e31499 0x2bc2255c8d10936 0x132c26b85ef0ba6 0x234459d85b3089e) (w 0x19ac2b3856911f6 0x174611485f48b9f 0x13fc2e984470d1e 0x16cc26584d715e2))) (q (q (w 0x174226bc66b1676 0x104421144ff8b72 0xd6c61488028823 0x15c40f245b9866a) (w 0x79632885cd0a52 0x2ec22b8ca110845 0xe9c4724387870e 0x17d45f584b7176e)) (q (w 0x1754309819b0d1e 0x260c547802f13b6 0x220447d85b3011a 0x18ac5d8877b0d7e) (w 0x23f42b6831b0846 0x332443c408d97ca 0x236668883f011a 0x159c2b4836b0be1)))))) (q (q (q (q (q (w 0xc842ea86351336 0x108c43c8281151e 0x31b418d8a9b04f2 0x2f9447e8637011a) (w 0x1a84449890719a2 0x240c25588f90d4e 0xdae25588f8811b 0x23604689090d36)) (q (w 0xe5c23880b51335 0x21e414087d915b6 0x2ce431b85690c2a 0x16ac2ea88fd005e) (w 0x356c4b28a8f17c2 0x260c52b88fb0846 0x23e434d89090636 0x7421cbc8e505be))) (q (q (w 0x13345788bb70cfe 0x24241cb88e509ba 0x74616f88f90d36 0x7421cbc31b0845) (w 0x746481808d06ee 0xe9e227857b08b9 0x21e402d8b110b71 0x1a841b5445d86aa)) (q (w 0x108a1b5c1d1120e 0x147427f44ab861a 0x17340628b8b15e2 0x3163358be5023a) (w 0x1a8c4838b2111c9 0x240c449869d1212 0xbd455144ff86d6 0xbd633584f90996)))) (q (q (q (w 0x1a3c55185e912d9 0x2e3c57884f90996 0x1a7448484ff0452 0x1a8c48386a711f2) (w 0x132e1b589031126 0xdc438d87730cbd 0x173c31b862902aa 0x23ec04680c511fa)) (q (w 0x23e434e890909ae 0x224c35189070d4e 0x200c19d836b1206 0x241c35388f91a4a) (w 0x240c34e89090d46 0x1ada1b8c36b1126 0xa1c15b803b01ca 0x6ac37086e30d62))) (q (q (w 0x14c4297821f003a 0x1dbc38887510eea 0x197c293877b0ee2 0x125c4ec85ab046e) (w 0x22b447f81eb11ca 0x18dc26b88fb0c52 0x23406288fd0b9e 0x23e469288030676)) (q (w 0x242435189070d4e 0xdac44989030d3a 0x2cd200ec42306e2 0x1e740c487bd17e6) (w 0x7441f82610392 0x135c47d862906e2 0x31447e85cf0c6e 0x108c6928803011a))))) (q (q (q (q (w 0x1a8c48386a711f2 0x240c449869d1212 0x316c43c401d86d6 0x240c2118323003a) (w 0x1a8c483869d1212 0x2bc200ec36b1126 0x86c5c7830305ea 0x13545908d5b178a)) (q (w 0x1a9c47c890311ca 0x241c34e89090cd6 0xee1b588930d46 0xa8441f8c7b11a1) (w 0x2ce443c88e509aa 0x7401d82110baa 0x23e406288fd0996 0x1a8c3538909120e))) (q (q (w 0xdac44989030d3a 0x1a8447a401d811a 0x324168403b801e 0x4fc44584bf1482) (w 0x163c47040c5861a 0x7543b540e58ac2 0xab45108a410192 0x3940e182b904fe)) (q (w 0x18e432f877b0e22 0x3c19b87cb01c6 0x26aa072c1b305c2 0x834021876b0192) (w 0x3942b383130ac2 0x3c0d9830d027e 0x75c28840e585c2 0x250c4708a11103e)))) (q (q (q (w 0x4fe17085670816 0x1ac56881670f49 0x6262c18ce900a6 0x66c10182651421) (w 0x1dec36981650b4a 0x156c09f89170cbe 0x18e40f580e301ca 0xb8400783370f96)) (q (w 0xe0c24d819082cb 0xcdc13d831904f2 0xc5c63f82c3196a 0x221c4a184bf05c2) (w 0x596007892f02ca 0x594523858f0ac1 0x3144434165801e 0x31600781b301ca))) (q (q (w 0x396007816511c1 0x197a0b2c5770ac1 0x3920d5ca47027e 0x75c508416582ca) (w 0xa2c18b841c83af 0x2b340c488e08407 0x1f2c07182e10c72 0x221c5088217066e)) (q (w 0x594523813f0406 0x1df20b2c00f03ae 0x28842788001097a 0x156c621827f122e) (w 0xae41598b0309d2 0xdd447082b11296 0x170438886d30d7e 0x940a6877b0ede))))))) (q (q (q (q (q (q (w 0xa5431c813f0356 0x70c49782e103d6 0x3c19b87cb01c6 0x39412581d5046e) (w 0x3241ca400182ca 0x163c1e084571696 0x75400080c511c2 0x394170800f04ca)) (q (w 0x2842000ca1102ca 0x394000888703a6 0x31ba000c00f02ca 0x96a062c26f0bfe) (w 0xb3c52d894b0d36 0x2382072c8870516 0x1c9434d891714ce 0x172a09fc683148e))) (q (q (w 0x154c2a88765076e 0x1cf4369875901fa 0x20bc274847b0e82 0x24fc65a881102ae) (w 0x90c09f894b07d2 0xa542fe85ff148e 0x3940e18639118e 0x1fbc19b87cb016e)) (q (w 0x221c167828b0632 0x5960be8b6c827f 0x162c0ca4189996a 0x118c5e8849b105e) (w 0x62451c80fb169e 0x11cc18c894b127e 0x1e944708053049a 0x1dec37781f500b6)))) (q (q (q (w 0x93c122813f0cbe 0x70c31c823703be 0xd4452c892f01ca 0x66c0908a110422) (w 0xb3c14580b5055a 0x213419b87cb110e 0x21a09fc8e1057a 0x23843d2817d0936)) (q (w 0xcdc3e5884d00b6 0x43c0aa82b4810f 0x70c0fa86ed0da2 0xd4465a8086821f) (w 0x5943d2408780a6 0x43c029805b010e 0xcdc3e5884d0336 0x9141268121059e))) (q (q (w 0x5960648ae2810f 0x93404381890595 0x16c3d28053048a 0x594156819b021e) (w 0xb3c090828b03be 0x21e42683370f96 0x162c0ca85e11741 0x118c5e8849b122e)) (q (w 0xa2c1678b4f0ed6 0x24fc51c81650632 0x21c40880c51296 0x3940ef813f11c2) (w 0x1f2c0908a110422 0x221c18c87ef066e 0x1284470408788e6 0x21e04380c5928e))))) (q (q (q (q (w 0x241c2048487122d 0x2f32043c08701cb 0xd40b586cb194a 0x197a087c0e30c76) (w 0x1b444a887790bf6 0x92448b413f8d96 0x1f2c5628907021e 0x33c3f780b5066e)) (q (w 0x4fe31d813e821f 0x1f2087c335021d 0x1e940298aa1004e 0xcd409f836f021a) (w 0x36c1bb8a410632 0xcdc3e58acd02ae 0xab4540896f1022 0x43c0908087109a))) (q (q (w 0x2842013c121010e 0xc5c334407d86ae 0x43e23d807d14aa 0x1f2c55d807d1021) (w 0x23209fc335066e 0xddc06d8ad7021e 0x197c2ff807d1022 0x1c3c4a8873f0ede)) (q (w 0x1f2c013827f027e 0x21c31d8121066e 0x147c149894a804f 0x9b42f283830d16) (w 0x304c20c8bbb1482 0x291c1d683130446 0x38c072407d8cbe 0x23619b87cb056e)))) (q (q (q (w 0x12cc03282a30061 0x197419b83a900ea 0x7dc4a6811e80eb 0xc4037813505fa) (w 0xeac0b584b300ca 0x29436a872b07ca 0x12d435986b903de 0x5ac27380b715a2)) (q (w 0x2b3418c82a3006a 0x197446389390986 0x1d4436c86ef0022 0x2343b787390ee2) (w 0x1c4415c81c901d6 0x245c50587a504fe 0x188c03e877b0da6 0x18ec30b861d0c42))) (q (q (w 0xcdc3e5890701c6 0x2341a28470811b 0x245c50587a500ea 0x2b1448380e30492) (w 0x1b4c32e8925148e 0xa343b5807d0ef6 0x185c30e86210c46 0xcdc3e5863b02ca)) (q (w 0x2eec2c388e080eb 0xc4c1118c130832 0xa343b58075075a 0x28a03ac6210c46) (w 0x1f62998531080e 0x1f43048527006d 0xd40b580b715a2 0x126c483891701c6)))))) (q (q (q (q (q (w 0x1d4439c88e10912 0x1dec3b8876f0da6 0x90c4928a47103a 0xcdc3e588c70022) (w 0xab40cd8acd0c76 0xae2008c16500ea 0x7241d88349050e 0x11ec01b84ef09e2)) (q (w 0x23602c80e30c76 0x232051c57506b9 0x1ce41ba871508ea 0x1dbc046c8b90e22) (w 0x197c5688bcd0ef6 0x72401280450a96 0x5ac07180a3125e 0x126c2448917120e))) (q (q (w 0xcdc3e5884d118e 0x286050863b0242 0x1ddc15c86010cbd 0x7d437386af12a2) (w 0x28447040a58c76 0xdb4008876b169e 0x1d45208237159a 0x21340438121004e)) (q (w 0x2dc046401182ca 0x2f34120877b0ede 0xec40a6865f15a2 0x231c0e480450a96) (w 0x5ac47080e30c76 0x7b403e4027922e 0x9fc03ac6090572 0x1d4439c8b4f006e)))) (q (q (q (w 0x2d405b87110da6 0x1dec3b8876f00b2 0x291c40e8ad1179a 0x9c49780a3124a) (w 0x231c48b816b11c2 0x38c31d8121109a 0x241c2ad83370f96 0x440018033158a)) (q (w 0x2b34470836d010e 0x2360e4814c8023 0x43456885a10d95 0x23842ad80268143) (w 0x1d2012c907004a 0x1d4439c80370c1a 0x16405b87110da6 0x2f343bd87710ede))) (q (q (w 0x2494523881d15a2 0x245c0b588e10146 0x94071892f0492 0x2134463836d120e) (w 0x18ec09083370f96 0x3145628acd010e 0xc3c1358c64804b 0xde2848aaa804f)) (q (w 0x238203ac2890389 0xc6c46980878d2e 0x293447188cf093a 0x9d447b40a385ca) (w 0x1284172831b149a 0x23c2051c0a3094e 0x28c062c8dd0942 0x92c27d40a38846))))) (q (q (q (q (w 0xf2c1f089c906d2 0xbbc13c838305fe 0x2243ef40e58b22 0x1a5c47a832110ee) (w 0x25bc27988e50e32 0x23da044cc7f0cd2 0x13c4400410f86b6 0x18d406d845c823f)) (q (w 0x20fc401887911fa 0x1ed41aa811f0f3a 0x47e0b1829509e6 0x239440083290fbd) (w 0x99c0878163023e 0x1144044831d063e 0x3942c883830796 0x20f2044c4950942))) (q (q (w 0x1b2c400879b08de 0x239427988771786 0xcd41a5834f069a 0x171c1a08876821f) (w 0x30cc4748c3911d6 0x20f432485630f6a 0xc0447a869711ee 0x9f40878311060a)) (q (w 0x22412c826d1466 0x22624a84a101ca 0x23d2087c1c909b5 0x47e4728697001e) (w 0x1e6c187845118e9 0x1b4408c8a0b0fbe 0xae4385870f136a 0xdcc0fe88eb0392)))) (q (q (q (w 0x23dc01c88f506f6 0xa040718647023e 0x1644472883d10ee 0xe604482db01ca) (w 0xe2044c43f0a31 0x28c06289790942 0xa0400d8c248073 0xe624a803881cb)) (q (w 0x23842138355166d 0x183c59e8b591522 0xa5416d864f0266 0x167436581828267) (w 0x4fe277813581c6 0x8920b1c37b0b61 0x19c466d41898b9a 0x16dc3348c33176e))) (q (q (w 0x2a2c2f885f7144e 0x27e20d5c5850c92 0x46438286d1006a 0xa0418787dd017a) (w 0x46437f82a4838b 0x6ac2ea81c483ab 0x238c099887511aa 0x7162ea830e8357)) (q (w 0x206403f84e9028d 0x235c0b080db012e 0x19a407287ff00ee 0x1de13e833506b6) (w 0x65c4f5844911ad 0x16403b8c330c32 0x1de0e2828100a6 0x235c38181c9161d)))))))) (q (q (q (q (q (w 0x32c40cb89eb0ace 0x14b41408c330c32 0x584557407f8346 0x1dc03f835b0ffe) (w 0x24a203bc27d038a 0x60c3ff88d11616 0x27aa03fc8e308de 0x1dc36d8097936a)) (q (w 0x1924140807f0f32 0x25c366407791c6 0xf3203bc28100ee 0x2c2c1ad80831032) (w 0x36c35e88d10ffe 0x45438280d501c6 0x1f7405e84c70232 0x1a5c47181ab00ee))) (q (q (w 0x4cc43a82811076 0x1de0518039018a 0xbbc03fccab166d 0x1de01c80c500ee) (w 0x20e470800f13f1 0xe6061803900ee 0x353a03bc333119d 0xe403b84a10072)) (q (w 0x25e2508d4c8073 0x28e41d81a30a01 0x21d2072c60f10e9 0x4ce05e860f174e) (w 0x4e4468864d0cc5 0xbbc2c987050da2 0x18c409980e5028f 0x16cc19340e582aa)))) (q (q (q (w 0x4644708b3b0826 0x18443098281028e 0x235465e858d10ea 0xbbc2c9815501ca) (w 0xc8403f88e081cb 0x3943ee818511a6 0x604525407f85de 0x1b4408c810d0fba)) (q (w 0xae4385870f136a 0x55414080e30392 0x13d436b40e58c86 0x26d43a8873907f2) (w 0x1b3436583b704ba 0x374505860303f2 0x6043ff87991496 0x18bc452815502f2))) (q (q (w 0x4ce0d185270c86 0x1c143a986d100f9 0x4cc3ee80a30e06 0x159c29381a3095e) (w 0x193c268866311aa 0x234446b80e510ea 0x12742458b5911a6 0x1fc41d88a502aa)) (q (w 0x25e401c88cf0c5e 0xae407189f880fb 0xa040e486450036 0x1484469401b91aa) (w 0xa42072c1fd15b2 0x1f743ff80a31326 0x1a5c469818502fe 0x6c46b80e511c6))))) (q (q (q (q (w 0x6e03f883b11aa 0x2f408c80db0209 0x6343ee87ff1496 0xa040aa818502fe) (w 0x2f44ab81188147 0x27e2072c0db0502 0x19142cf41058306 0x238c0c488d70392)) (q (w 0x41436589510522 0x3943ee81810f32 0x752072c28102aa 0x5f43ee87991496) (w 0x234c07287ff02f2 0xa04330801b0146 0xb6c1c0837910ea 0xe403f883b00fa))) (q (q (w 0xb7200dc08312f2 0x22a03ec4950942 0x1f7c40080bd068e 0x21dc47b818502fe) (w 0x23da03fc62f11ce 0x1fe01c807f023e 0x23dc1d381fd11cd 0x1e6a045c59111d6)) (q (w 0x6140c088e70306 0x1b2c37e81190fbe 0x1a0c03f40a38502 0xae419a81c90116) (w 0x191c0518951182a 0x23d4472828101c6 0x21dc01c801b00fa 0x1f641e801b092a)))) (w 0x164403e82db0b35 0x1f600d84a10036 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,64382421152935905049124951),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,2072663),(8,623986162220998111853112426617),(11,178125984538633),(12,51177630844841241789245522049671249926),(13,9187564026181668216857),(14,14362288214),(15,140195182403647),(18,9298118385985264091260),(19,58336574470668106882711688),(20,76473450466229845700911272),(22,127008962437301),(23,1148557009711145153),(26,84628386433217747979804692),(27,9408956492909435781240),(28,16711688352),(29,116556353511511),(30,1491011),(31,1148548761964470462),(34,31435871731111196889522201),(40,1148550411634647175),(46,19948751844240868136501252),(48,1139532216055480416),(51,6641530511650326749316),(54,15101239320),(56,1207024624592855044),(57,5030552625516973389041000359534712),(58,262463237633895815541051154436),(59,16711843936),(60,8301958157414907936913),(61,71334740861516989435453573),(62,9187564022331699798041),(64,869295345141801113),(65,16711745660),(66,11363739315200122396697),(67,138551887913057),(68,106389051217826614702506001),(70,36574064795469738422902806),(71,131401304367238),(72,4523492377869821477881241731743884),(74,16980295880),(75,16711852128),(77,1035950524204638342),(80,2454463747326663160739470982168584),(82,299612923607698523470040317960),(84,896314743211597958),(86,71335183677961896652873934),(87,619044376919488645341228990619),(88,77077544414123640489361580),(89,959367336615452819),(93,609138741132487128346504085672),(96,1955517018993661739016),(97,2039832),(98,2040048),(99,8449599694788474675347),(107,3456759802610970293228846808983953707041439748),(108,35062058741003645136085011),(111,17046683713),(112,12618036868861837647879),(115,14647106643980540108804),(117,11437373169107428777991),(126,8052809885368284702762095335383058),(128,299612018352387029025778114591),(135,2393579379406396224198170376347670),(137,10330415394599735599109),(138,250093206342352544623625445398),(139,38386604753960420403027993),(140,11363757328498918924313),(141,113945058951344181303648287),(142,1148550411634614491),(144,1134999473396588649),(145,631416521838774196876183052438),(146,28412966733120985584836628),(148,6247232244784786599469680049668102),(152,123709286850584),(154,240188780588105906463541764113),(156,84628017354219986402648089),(159,314466089639593433929370247185),(161,15089733919008555704326),(162,69218862422775455957721223),(166,36574064795469738422878230),(167,92367298945064),(168,8892362068459999576233),(172,8449626716386238996613),(173,711652309847171095),(175,4888645092303709269723058216968328),(177,623994626140793147029368283293),(178,9298118379386046562428),(180,124825465155388385798840342),(182,10330307299411914530824),(183,609139345558503447513672261782),(184,8375677594009993519254),(189,8375646055617254277252),(193,84628386433217748785111057),(196,9408961006405741748350),(199,70126220802706441380372616),(201,28412966733120985182158868),(202,8265145769249180598430),(203,1148554810352263394),(204,136903493337142),(206,1148538315798208669),(208,93091567993669817861308421),(210,89464348029139843910148101),(212,126034501659974902866935813),(214,299617156655902133792211673110),(226,1148550412171223197),(229,108203325431501441642864647),(232,1139528366421909590),(241,77078097870478052188012694),(242,77077913371533558110601384),(249,9408668240540165546134),(254,77078208564476386293039201),(260,1085493418036633764),(263,1769972931565568044),(265,4888627757516640124024896825491624),(266,9408924972660920164535),(268,12618104422856248205331),(269,12483674284),(275,71335183677961894102442152),(276,1564849),(279,1117015861279785025),(284,108203214755541699464142895),(285,544994935452770340),(286,108203214755541699262930991),(291,299617157098853675141968330760),(296,117658012811350),(297,8892371100950303678637),(303,5111763977345377464972581509496953),(305,4464643547771902918676),(312,1148550410023739551),(331,169328347742228),(335,1116976830227611700),(345,1396149973036613654),(349,819741999438700567),(351,631422266376505413835221835959),(352,136903560601686),(353,855785096552431766),(355,4990069518815370949518593885544598),(356,596756922297743321976731410582),(357,1148524020133961878),(361,869295345141883030),(364,2454463750953809410349645024141332),(366,16980295892),(367,2072801),(371,1540282755446136851),(373,76473745654669071571656888),(376,36573806464465124410597401),(380,2454463750953809347297600570818577),(381,299617156656100303720688066582),(387,1265563178176503830),(388,139652339015799),(389,1148540514217484384),(391,12953436317),(393,8560320691626237665413),(394,74356280566225577106915463),(402,1148541614736023735),(406,138551351476380),(407,1148556456263803036),(411,16912687228),(412,36573843357952170841579545),(414,139652204601409),(431,140200551833772),(432,136902083600481),(433,28412966742131483441569812),(434,631425893744305110674795061368),(436,9187564022331767816328),(439,10330361345906179227665),(442,15237433991081509568537),(450,70126147096801536703266948),(451,36574359943352377787457574),(452,262474421489161483201370275844),(453,1148557009375387855),(454,138554573168781),(455,1085493418036633776),(456,109411205955716),(457,116008275722372),(459,16980123700),(460,178125984538628),(466,8560320698774204096645),(467,9408924972110761763009),(471,106115691372725),(473,1116962534630105175),(476,68009752068149049088393352),(477,9408884439714182652111),(479,810733705035423879),(481,968384434159108228),(484,1693419988130258985),(486,5172611205551537461992838841680006),(487,1261025489527685125),(488,1035945575865442438),(491,138554371768461),(493,77078356138427325427032245),(499,184724061036560),(501,15053020595190753755202),(503,112709740839044),(505,103367843486942513972305945),(506,113809252466820),(507,287234733911821991750637297705),(509,120406322233476),(510,586853704731351957705168593062),(511,105561640075361),(514,4575283464424686755886),(516,12147499094),(517,9298194966416557285481),(520,9408924951215678365748),(523,1148538315932745878),(527,1121523316177797284),(529,1474612),(532,8117526774615312507028),(534,7895918115861831000198),(537,315820256148460409418912161102249963167880),(539,1085494519158907081),(540,113260906135695),(541,4706086068968265568331064403099785),(545,465552803321283097726092635656624212795417),(555,70126147051758943091368069),(559,9076798001594171441302),(562,1035944473803038825),(563,881448370804924729788666880045),(564,74356059173770395689255078),(571,9408708772936409096342),(572,1540282755446259734),(575,130302598029444),(576,1148524020133961863),(584,8892375591354986004653),(594,9408924972111030132905),(597,12953542708),(599,287232617701125675311106826259),(600,292184982837694851586086641686),(605,28412966863738020437475350),(625,1144052852273913953),(626,17047396478),(629,5679698654328172285917706078986265),(630,1008928926440464542),(634,12618104421206980812825),(635,2080894),(640,1387137824704405529),(646,1148553159608090783),(647,8560320698775009566884),(658,16913473660),(661,15436906723),(667,1148550411634589886),(673,36574286151876881368293398),(678,12617996332615759814681),(679,8892362082205639770281),(682,8560320698774472663204),(683,16712073429),(684,9408924972109620846761),(686,4848070368971887026478075889385639),(687,1071984270166769830),(689,1148554810352246968),(696,12953436212),(704,136904701386921),(709,1135030266232430748),(715,9297807599672186118169),(716,1148557009710989532),(718,15237433991081509568534),(721,77078097884002595636502685),(723,1148555359906750654),(724,140203705229375),(735,1085473625417703581),(737,1135039063399170220),(738,1135037413527748780),(740,124825391327875843876003871),(741,1648386740299874350),(751,77077913371533560258347208),(752,9408924967160811806892),(753,1144045712428351662),(757,9408947495606993559729),(770,9408924967162288283820),(773,77078245457959033134047404),(775,136905372393641),(793,7895909108658213396501),(798,16107143255),(820,140200686117036),(827,1144052860663316666),(839,140203706269886),(841,9408965508355497320620),(854,1751936540138848260),(859,1823994134176776196),(860,1842008532686258180),(861,959366236768223379),(862,3514653),(863,3547445),(865,1148557009912447198),(872,3514649),(873,3547417),(876,3547421),(884,71335183677961894102401192),(887,3547433),(888,32039854998555396720312336),(890,1783483730447679532),(892,72846340826363998915141768),(895,2531609),(896,11437512780696078565398),(904,3547447),(913,136354877857879),(920,77078356138427326098120900),(922,1639378441399271473),(924,3383639),(927,3514711),(931,15348127970173423058976),(932,3514721),(933,109960961769604),(936,3416421),(937,3481957),(939,292187098531873319065309487142),(943,116558031536260),(948,864771401797632064),(949,1134987379439861884),(950,1143994578694602878),(954,3383655),(958,131951194325124),(959,963850593599782998),(961,3416445),(970,8892344075503711551645),(981,1148554809747972277),(986,1148554810352263352),(1029,819750800968704151),(1034,13208413748962578186278),(1035,13208413752811003355174),(1036,9408961006405741690977),(1037,1008886589873487968),(1038,1693419987123232809),(1044,1085473625350774944),(1045,9408924972109419585729),(1057,1035953269896061033),(1059,108211478896886720403791879),(1067,13208364209366676987945),(1109,1026930674324283433),(1113,1117012568181407864),(1114,1035953266741813289),(1115,13134545706772720951337),(1116,14942159953224739758086),(1118,119860996194508),(1119,1035937876733272169),(1120,1112516666678870180),(1122,1116972980930379896),(1143,299616552193145467007030992916),(1152,299612623073582792313586130969),(1167,118479379190005248588890142),(1179,869278299288141848),(1181,9408708772937214402710),(1190,12618009843414641926169),(1192,3383607),(1196,140203706269907),(1199,1540282755446104086),(1200,11437512784544503603222),(1201,11437373172956055117855),(1210,16711680064),(1211,12885884992),(1212,2039961),(1214,16711352344),(1215,983064),(1217,1148557009375502556),(1221,1253472),(1222,1843353),(1223,623997346740324037168890609694),(1226,631405037375556232685008658455),(1228,8486529217774857560160),(1229,4464643547771903033364),(1230,76171219038349435975631020),(1231,11363739315200122454036),(1236,9408708773486836048025),(1238,9408695262688423854230),(1239,9408668240540568223894),(1242,3416373),(1244,69822882502625414171771012),(1246,140204444549304),(1250,9408924951217222000800),(1251,85838345315523856779345932),(1252,72845197092194933510815880),(1254,116561118470241),(1257,5829855722268025618455),(1258,9408965512754617892927),(1261,1387172460595945508),(1262,828762948898160788),(1267,9224480046622017282231),(1268,136903493484630),(1269,1387164214124494889),(1270,14905446628856175190060),(1271,7379566925379119857680),(1276,16711745622),(1277,76171219038349435975893196),(1278,140204578291884),(1281,17047691390),(1283,16711868616),(1285,10330613552982870114321),(1286,9408924974859943280809),(1288,12953493678),(1291,9076653869361651695667),(1297,1148557009711120574),(1298,990909030104334357),(1299,1085498367650930864),(1305,132504104681649),(1306,72845455265533977341075592),(1307,1121523316177813670),(1308,963857191877664901),(1311,16711950536),(1312,106115020210300),(1313,954849988259815447),(1315,138553766912117),(1316,9408924972109151125670),(1317,900803498021822473),(1318,9408924951217289207968),(1325,9408708773487305965734),(1326,1035937873579024425),(1327,138552693170293),(1328,138552693219449),(1331,8892402626148500578480),(1334,4464575992129231691817),(1335,9408947485157673500831),(1339,1148555360443285615),(1341,38551668815298424077125357069942259849),(1344,828761849185280148),(1347,1950122414017257508),(1348,1148557005549920437),(1349,9408947495607329104049),(1350,37222603058978762911321896711393214600),(1351,16980123822),(1352,138550546129052),(1353,1148553160883159219),(1354,138551887863873),(1355,9408947495606255337644),(1359,1387164214258737193),(1364,869299739899117598),(1369,178128199131145),(1370,981897982156210240),(1372,9076667383459068944534),(1377,2454463750953809441887488074571801),(1379,9408924967160811806901),(1381,224305472905220),(1384,299617157098853675141968347144),(1385,9298163434072474353694),(1386,178126320082948),(1387,16913195132),(1388,9408924972660920287408),(1389,107598678076773038438522948),(1394,139654621298785),(1396,138551350992993),(1398,3088743),(1399,132506789404792),(1402,9408947493957323702462),(1403,9150670547930928717944),(1405,9408947495606255362220),(1408,7895918079571503816727),(1411,2804215876716876439558),(1412,9408947495606255190175),(1414,138551887667265),(1417,9408979023553701093557),(1418,1130504673687797908),(1419,36573584959419950697750550),(1421,609136625549358428175966994566),(1423,9408965512754818957487),(1424,1148557009375371469),(1426,881451091183166767883663024196),(1429,1067478469435760772),(1432,7674638256168252850309),(1433,1107991623487627433),(1438,9335137974922451017888),(1439,1148550411634352305),(1440,114852565098911131977351245),(1442,1148550411634647238),(1447,68915560935102388437680260),(1450,4706088545150464936051577227116678),(1452,136905372786872),(1458,1121527164602982497),(1461,139651399524473),(1463,8892393620598513279152),(1469,1148550411030347951),(1472,9408695262138332397718),(1473,1855549574849921128),(1474,72846082666534654052663312),(1475,9076883578784056991945),(1477,1148555360108077278),(1478,1148548761964372158),(1479,1148550411231813822),(1482,1148550410023714975),(1484,136353804632183),(1488,138554572218465),(1490,1387177408398270484),(1492,1693419988264484917),(1493,9408852908468268695711),(1494,8892393620597372362921),(1495,126034501659974902867107860),(1496,1693419987324559413),(1499,140201759989950),(1503,9408924972659309617328),(1508,1468229559052197894),(1509,9408663734191759081622),(1510,299617157098853675141968347156),(1511,1022438075987951764),(1512,8449599694789079015572),(1514,631425591254555267487008948396),(1518,9335137994714801275044),(1522,1148557009375518910),(1523,1085495065357164625),(1530,136900472651816),(1533,1130524467044843668),(1534,1008926177124515936),(1538,767599900499239686596781842456),(1539,11363649242107862130708),(1542,954848886466486293),(1546,11437373172956055117849),(1552,1148550411634647206),(1553,9076870068535266394247),(1555,1148555360108077246),(1558,76167972019532010070442038),(1559,8892393620597372477639),(1562,9335137994716076343465),(1563,1112518865903722692),(1565,1085497268072390852),(1567,1135026966690889852),(1572,1085493417432424617),(1573,1148550411030290604),(1576,1148550411030225055),(1578,107598678076772488547999780),(1579,140200551743647),(1580,1148555358832615596),(1582,45036951140437893180497942),(1583,107598678058758090038738980),(1589,10330568523584068886553),(1592,77078245480481431196590214),(1597,8892402623947866505385),(1599,106115691372716),(1600,76775681952659249403863214),(1603,8449514115399096279176),(1608,9150409306713055330424),(1612,10330568524683647590420),(1615,9408956492908697215096),(1617,8301904129064263000223),(1619,74960153085638142573183096),(1621,1148554810351878313),(1623,631425591254555265834251837612),(1624,77077913376036608720371869),(1629,8560226109437797523465),(1635,315820256148460409418912161107197832716433),(1636,1148557009375207607),(1641,1148557009710866622),(1642,238047824478228),(1643,8892344059559383851165),(1644,4706083592785844875715963922743428),(1645,119860593524936),(1646,1391626030229389320),(1648,98967322140804),(1658,8744301683124866555945),(1667,8892393620597372199077),(1673,10330568516987066195975),(1675,9408884439714383716527),(1676,8892375592454497632431),(1689,8486511172590022500448),(1694,1022421581367271574),(1696,8486529178192438960152),(1697,1035937873579024485),(1698,1035953272043544681),(1700,124809201172684),(1702,136903493484640),(1703,16711745632),(1708,16643981408),(1709,140204712886445),(1711,3763563672035219521540),(1713,1040457422299799716),(1715,9335169515514951745656),(1718,16644841592),(1726,11363649242107862032389)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728368 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fe253869711cd 0x32042f8408b8942 0x7041b440a38bf2 0x2392072c00300c6) (w 0xa5c38286d10272 0xda40cd87df017a 0x93c19085f707c2 0xff42dd80e503d2)) (q (w 0x9e42c8829502aa 0x128424a88770b02 0x57a072c2ef0c1e 0x9e42fc80a307c2) (w 0x28c2d980e48147 0x1a0c04588f50b02 0xbbc25085910072 0x23da045c01b00fa))) (q (q (w 0xbbc65540a38942 0x6c03e808b0146 0x1f2a00dc97912fa 0x1fc47a407d801e) (w 0x1eac25088f70942 0x1fe211800f0b22 0x1274469800f010d 0x7241b14087919e)) (q (w 0x3ec0648b4e8117 0xa2c16584811472 0x16b42018ada8147 0x146439b83e70de2) (w 0x131c04980b701fa 0x22940aa87dd0322 0x1ffc278862d11b2 0x6043cc409391a6)))) (q (q (q (w 0x1d143a780930306 0xdd404583b70d96 0x28c43a81c9008a 0x2d6446b87ff09e2) (w 0x20ec3d5856711c2 0x12b4469856311aa 0x19245898cab147e 0x11cc0aa897d11c6)) (q (w 0x25e401c807f010e 0x11600d842305ca 0x95c43a81c30269 0x13a40a4814b1572) (w 0xc5c5088afb0baa 0x1140a0835b13de 0x17ac41d8a3f11a6 0x238c32487ab1956))) (q (q (w 0x25f4172807f010e 0x25e401c801b0846 0xe624a82c08037 0x6e00d804593f2) (w 0x1914087407f818a 0x122447840878502 0x23c2045c00f1206 0x22c5d089130936)) (q (w 0x1fc4a0809391ba 0x23740458ba08147 0x282045c07f1282 0x244a072c4f101ba) (w 0xb3c211408b8116 0xb5c2c1818e81f7 0x1f2c34a87cc820b 0x47e34a88f6821f))))) (q (q (q (q (w 0x23da099c4190b89 0x3034211413594c2 0x18e431b88fc8273 0x51e13b84908283) (w 0xe9c0a5c69509ed 0xfb422783e307a2 0x57e1cf80030046 0x82441e856f11d1)) (q (w 0x33520bcc56702be 0x20f4474877b0346 0x4e431386390cbe 0x57c10441ab852a) (w 0x5e447281ab0b0e 0x23ac2bd816282bf 0x20f447481a30476 0x1ec10981798b56))) (q (q (w 0x113c16b815f09b2 0xb7c24788f5073e 0x4145aa407b852a 0xfb4001859500d2) (w 0x335c0af4105873e 0x23d4227810500f6 0x1e6a03dc2df091e 0x290c41e880106de)) (q (w 0x28e4165811e820b 0x1ec211882902fe 0x12a416f88f50f76 0x1a03dc49b091e) (w 0x47c1aa8325171e 0x1ec24d82df11ea 0xb7c09a407b8146 0xc945c788bc82bf)))) (q (q (q (w 0x28c24d815f06aa 0x75e07a83ee83ab 0x23ac0f6c3a702bd 0x2b1c21141ef8936) (w 0x20fc1b7879c83eb 0xee2082c1051006 0x119432f41f784fa 0x152408286d10ef2)) (q (w 0xb5c4e441058c6e 0x1043dd81f7020a 0x3c407b804d008e 0x23d431380d5089e) (w 0x27140af404785be 0x3c60d588e4809b 0x20a41c784231086 0x4140c6827d00f2))) (q (q (w 0x152416f88f50c4e 0x146c2f0811e80f3 0x1e42ca804d028e 0x3cc05580a70f76) (w 0x7bc02383ef01da 0xb7c24d88f501aa 0x51c0f985e2808f 0x16544dc82d318f6)) (q (w 0x1361f682d704f2 0xc3c2ea81790be9 0xb2c21180f119ae 0xe3c16f88f5089e) (w 0x1d5a03cc38f1086 0x2e0441f88fb0386 0x171c1478a430412 0x2a2c5198105037a)))))) (q (q (q (q (q (w 0x1e412c827d04ee 0x23d4313814111d6 0x108c1aa865505be 0x11c026815f0596) (w 0x2ae098815f1056 0xb7c47a8079023d 0x210c18780f080f3 0x9b413b81bd0412)) (q (w 0x12a43dd81ed00f2 0x2ac0bf88290846 0x11c16f88f5009a 0x1ec0ea848f0936) (w 0x292c56840478146 0x1363dc883b117e 0x108c599865516d5 0x9e42a78d450672))) (q (q (w 0x1ee43ee80dd009a 0x5540c58185031a 0x18e416f88e10c4e 0x2fc4cd404d889a) (w 0x257c10c84790712 0xf243b7873909ea 0x271406e883b117e 0x108c27485130f72)) (q (w 0x1344148523093e 0x238431388d911ae 0xfb4468863905be 0x134c22683f10802) (w 0x28945d7404d8ffe 0x16ac595861b0ee2 0x22ac2fa85a71752 0x173459f883b11aa)))) (q (q (q (w 0x144c1aa89c50bbe 0x18e441485230846 0x11341f883ed11a2 0x854471407989a6) (w 0x292c56886950ace 0xb7c47086271076 0x76c53d407b8f72 0x9e42be82c9031e)) (q (w 0x1ee406e807b05ae 0x1e40aa818b031a 0x234431c87ff009a 0x2ae2818b6a80f3) (w 0x1e4076c17f0a46 0x134c22682df11c2 0x2384076804c80f3 0x11c269844d05be))) (q (q (w 0x16f410d404d8146 0x78c2fa867303c2 0xd542e68b3f0b4e 0xfc41f685131472) (w 0x127c0558659089a 0x113416f88e10a46 0x28c023807909a6 0xb5c16440ab809a)) (q (w 0x1ffc51c80dd00f6 0x62c0bf818d0f72 0x1e402680ab02aa 0x11c46886390146) (w 0x1e61aa8b6a809b 0x2dac1928b8f19b5 0x13416f88e100f2 0x233c24380470146))))) (q (q (q (q (w 0x1a844704047808e 0x1e634d88d2809b 0x13403c8cc911c5 0x1e602388d30146) (w 0x241c47a80010021 0x4619b87ca8003 0x1a6c03dc695122d 0x3d440d40ab808e)) (q (w 0x171404c84ed00ca 0x17dc2fa858707ae 0x4440c840ed88a2 0xdfc2ea824d01da) (w 0x52418c83171422 0x2b1c165848114b6 0xa2c1678919149a 0x3c6350833681db))) (q (q (w 0x264276806503ad 0x17d42c383d70b8a 0x3c40c884510bee 0x293456382cb0292) (w 0x28cc18b8319059e 0x93c12681df061a 0x19607684e31422 0xb3c0328a5b09c5)) (q (w 0x28c05580ed0516 0xc6c2118079008e 0x3c0e840658846 0x2ae24488e680f3) (w 0x2c1a076c00f11f1 0x2acc62f40f1880e 0x66443b40f58476 0x4464bc87ba820b)))) (q (q (q (w 0x6614d80b90031 0x2c208fc5c30dd1 0x122c47340b19a2e 0x5e625388ce82bf) (w 0x22720c6c6bf0a01 0x102421140a38146 0x169c15f88d2831f 0x65c2e687b50c32)) (q (w 0x3c29286991232 0x57c47c41978af2 0x31400d8895032e 0x12740bc415f90f6) (w 0x25da0afc15f02f3 0x25447041978d4a 0x125416e88f48333 0x1a94041c0830942))) (q (q (w 0xafc44741ab82be 0x15e40d588a303fa 0x3145ac82db02be 0x2d6416d83ff020a) (w 0x4140af80c50cba 0x41611985c4818b 0x3c4ba86a50a49 0xbbc3da808a82bf)) (q (w 0x57e28a8a0302be 0xaca057c0af02a5 0xabc01e82b700ea 0x6ae2ec8b8c80eb) (w 0x107a0e8c22b044d 0x38c58041d58aaa 0x76e003839283af 0x7562b9852903a9))))))) (q (q (q (q (q (q (w 0x76a03bc09700ed 0x122c0cc40978016 0x3c20441998942 0x25dc352819911ea) (w 0x1fc03b84230cba 0x76e25089e880ef 0x301a0efc00f0089 0x1a5c44a41e199ba)) (q (w 0x16b400b41e38d32 0x1c840f885330a62 0x25443a986ad0572 0x1bf4381805700b2) (w 0xabc01e8c0703c2 0x5e0d1862f0502 0x25da02bc4c51681 0x16bc4f681ed80fe))) (q (q (w 0x1c8402b83990a6a 0x305407586b70d5a 0x1afc4a887530f0e 0xf432e86fd0e06) (w 0x68c3178281055e 0x128447684a711ce 0x116c00b80bf0c0e 0x11432380e30c12)) (q (w 0x1dc06281df0a4a 0x18bc14082990186 0x1dc0d181df0a4a 0x20644784017818a) (w 0x12ec27484ef1406 0x128447380770502 0x30c02280e3094e 0x11ea02bc017018a)))) (q (q (q (w 0x1bf439c847d1abe 0x3ae0e38647153e 0x71e05f805903c1 0x3ac257817503d9) (w 0x38c00b8057038e 0x152432e804511ce 0x129c06180c50502 0x77c292862f0942)) (q (w 0x1a640f6401780ee 0xe4473883d02be 0x1284253865d002e 0x57a00bc1df0a4a) (w 0x129c473883d0d2e 0x23940ef85250942 0x48a02bc4950942 0x13a450181770bb6))) (q (q (w 0x253423c83f31002 0x314061803901c6 0x129c4738b650fbe 0x3ae00b84a111d2) (w 0x2ba091c62f150d 0x23c2ed8c5713fa 0x3ac40084e91406 0xed44a6847907e6)) (q (w 0x1400180ff1636 0x40c157864b037a 0x7ac24a857f052a 0x14a425388e716ca) (w 0x48c3a0801711d2 0xe407184a10336 0x30c0ef852500ae 0x1611680c500ee))))) (q (q (q (q (w 0x47c1c681d10131 0x1a5c3cd8a030312 0xae438786d10306 0x28dc58d81c30092) (w 0x15041ec83d307ba 0x14a4002841f03aa 0x191c07188e711d2 0x192c02b81eb0072)) (q (w 0x1dc1408295055e 0x129c2bf80c3018a 0x5c0ef85250942 0x129c01a88e6800b) (w 0x1c1436880bd0942 0x149414080050232 0x30c062807703be 0x16250849511ca))) (q (q (w 0x233a00bc07f111d 0x2e9201cc1db000a 0x462024c1090dfe 0x12202bc0bd19ba) (w 0x4e43ef880102ae 0x1400b408f852a 0x20e50180830d32 0x1ed4179815f1a9d)) (q (w 0x20c341807f11ba 0x1dc14a80050072 0x31415780c30206 0xe61748422800b) (w 0x108a03bc3190845 0xc1433b408385ca 0x31600d8848815f 0x212c41f86a1029d)))) (q (q (q (w 0x122441d40eb818a 0x12ca075c83d01d6 0x18ec16c40ff8852 0x47e24d883c8233) (w 0x20ea091c5b70bf1 0x3ac420811f823e 0x33e067842281d7 0x210435380eb106d)) (q (w 0x3c5fa40eb823e 0x213209cc0eb1096 0x31441b81390d4a 0x47c42080eb1096) (w 0x3ae2858b08818b 0x143208fc28d0845 0xb8c211413986ce 0x57e06a895e829f))) (q (q (w 0x108a0bbc2ad0845 0xc5c211418985aa 0x32e0658422838f 0x108a069c29501a5) (w 0xa9c21140c98192 0x346068842283a3 0x108a0eac2a90845 0x6c421141db85c2)) (q (w 0x78614584228363 0x108a0f6c2950661 0x6dc21141b38366 0x6ee0dd8422836f) (w 0x6f20f7c29505ed 0xa540e041bd852a 0x7c614a832c8383 0x108a0fbc2950655)))))) (q (q (q (q (q (w 0xb2c21141f98556 0x80e540842283fb 0x108a108c2951521 0x290421142179572) (w 0x88e5268422843f 0xe12112c6bb0845 0x27742114227852a 0x8de3d584228457)) (q (w 0x108a121cc870845 0xf6c2114245874a 0x92e18984228493 0x19a126ca890845) (w 0xa546704067852a 0x9662408422849f 0x84a12dc3af0845 0xa541df4213852a))) (q (q (w 0xb6016842284bb 0x108a130c4690845 0xa5421d4265962a 0x6000842284cf) (w 0x108a0b2c1650845 0x744824025804a 0x9be351889084d7 0x117a0d0c0bf0341)) (q (w 0x103445942758ca6 0x1a944a3427b896e 0x251a145c00f0513 0x1a54444428d801e) (w 0x8842334291910e 0x61e0c384108443 0x194c33885050d11 0xa5630b81768527)))) (q (q (q (w 0xe742da85870a7d 0x288c11485f08543 0x8fc12083868453 0x3c462f423f8c76) (w 0x15a43148531133e 0x6c48240f18a4e 0x9064818893003a 0xc2135c07f04d5)) (q (w 0xc60dc8545046a 0x225211ac6971291 0x16cc05642a38d46 0x2522056c4e71a92) (w 0x13da152c8850caa 0x19c16342a78d36 0x128c16b8c7f08ae 0x9e41d08c490b0e))) (q (q (w 0xaae34a89188553 0xf42156c2351229 0x512158c3ed086e 0x25c1138393088a) (w 0x5162c383a108c6 0x1f2a15ac6a1110d 0xaac48b42b78d42 0xaf434d84e2857b)) (q (w 0xaec0eb8878857b 0x227c334868e8577 0xafe1d986a509ee 0x2104699862705f1) (w 0xb0648b87e30f3e 0x96350802515d1 0x2aa444386550a19 0x16c07282f11022))))) (q (q (q (q (w 0x30fc3d28121125e 0x1a8457480250f96 0x7406282bd0d36 0x1a843d240e58282) (w 0x128c07282b702e6 0x112c222849b0912 0x3c00e40e588a2 0x39624480e50243)) (q (w 0x394163cb45054d 0xf5416340e587aa 0x2bec2f38c36858f 0x165c3e542c98d1e) (w 0x138426680ac8597 0x1ef40b9879c815b 0x1b2a165c2cb001e 0x2d408c8c9902d2))) (q (q (w 0x141c0718bd11022 0xb2444384e9096e 0x90c33482d70c56 0x22843e58c3f125e) (w 0x1a6c353800f1296 0x11142258587003a 0xe840728c4907c2 0x114435082cb058e)) (q (w 0x2f4208cc4a30912 0x12dc28381910276 0x9e433482c90706 0x161c25182bd15d2) (w 0x39462484510936 0x111461f81190742 0x122409086a10896 0x118c230809681cb)))) (q (q (q (w 0x2f4426787e28233 0x128c3df80b5017a 0x20140ae8124858f 0xb1c16484e90616) (w 0x1a8c44a82430cd2 0x161c1d08c49057a 0x2ff425187bf07c2 0x245c47c84510f3e)) (q (w 0x464072848901da 0x49624d844b088a 0x91c0ce815d1009 0x16c48b86270582) (w 0x91e699879f1082 0x21ec3f180e302d9 0xb1c5e88065099e 0x1dec3698247016a))) (q (q (w 0x2d1444a890d0792 0x2ff41ea82bd0d46 0x245c31388f90c72 0x210402d848901da) (w 0x3943df84510f3e 0x126c22584450232 0x122072c1250946 0x26540c9412581c6)) (q (w 0xb5c62c815109d2 0x86c255812510f6 0x331c4024151912a 0x5540b381570f3e) (w 0x23e425187bf02a2 0x17dc2ea85590912 0xe84624858704f2 0x1f8a0a8c49b112a)))))))) (q (q (q (q (q (q (q (w 0x12ac1638151061e 0x9e42fb85d50436 0xaf43518671112a 0x3b448b80e50b0e) (w 0xe84624849b0912 0x9e45df82bc82a3 0x245c2c386a3112a 0x55e24d848901da)) (q (w 0x1a8c5df8a8b1129 0x3b448b85870ba6 0xe3a0b6c49b0912 0x2eb444a419384f2) (w 0x55c5fe85b50d46 0x245c072858702a2 0x54624d848901da 0xa840ac81450365))) (q (q (w 0x54430f84610a1e 0x1a4c15541518b0e 0x10c448682f110f6 0xc41f18b87085e) (w 0x89c13382a1012e 0x187c231846108da 0x161c1d086150c36 0x3b448b88f901ca)) (q (w 0x1efc0a888410912 0x21ea018c4a30936 0x243448c82f11896 0xf8c21783bd0d2a) (w 0xe842db81bd0046 0x54442080e50b0e 0x3b448b84a30f7e 0x25e24d848911f2)))) (q (q (q (w 0xe840118c2f07c5 0x9dc2fc41578b0e 0x161c04b8157037a 0x544351889501ca) (w 0x126c24480ed122e 0x1f8c0c6877a812f 0x84c48684df0792 0x189c07283a1086e)) (q (w 0x210424480ed122e 0x128c24d87bf02a2 0x6f413b812282af 0x1f8c2678bd1019a) (w 0xf243bd86bf0a02 0x189c0728587121a 0x54435188951082 0x245c01884a30f7e))) (q (q (w 0x55c5fe848901da 0x33604b849b0336 0x12e434a8b8b1231 0x6f40158bd1096e) (w 0x55c5fe80cd04a6 0x3b448b819b012e 0xc424d81510912 0x3362748afa812f)) (q (w 0x2741f1804b18e1 0x22540aa805304fa 0x3744778bcd0216 0x245c31388f90c72) (w 0x1434402412381da 0x18e4123835f0246 0x1dec3698d3311f2 0x189c420890d0792))))) (q (q (q (q (w 0xb1c15e80ed122e 0x1864460803101ca 0xe842a385b70a1e 0x23e4178887b0b0e) (w 0x210404b8d63121a 0x3b425187bf02a2 0xb32018c49b0912 0x10e1f180430082)) (q (w 0x126c24480ed00f5 0x174c1af868a80f7 0xc45fe807b1232 0x18642db82f110f6) (w 0x8242878547121a 0xe8404b88c11ac6 0x210424488f90b0e 0x128c24d87bf02a2))) (q (q (w 0x19c41508bfc8063 0x13c18a407b8c32 0x245c03282a2809f 0xc424d848901da) (w 0x13a44ea82b2812f 0x5341ba87110b8e 0xf240e4877b0ede 0x38c420890d1a66)) (q (w 0xe4408f86248247 0x1445a282450232 0x1ec0918529086e 0x161c04b887b02da) (w 0x189c47c84a30f7e 0x126c24480ed122e 0x151a018c03102a2 0x29203dc5b7036e)))) (q (q (q (w 0x38c0e485431976 0x66c43d890d1a66 0xc446086550ca2 0x245c31388f901ca) (w 0x544420848901da 0x161c251849b0f7e 0x3b448b82ab0742 0x2f3a018c49b0912)) (q (w 0x1a6c0184097819e 0x1f2c178892e814b 0x314350802504be 0xc42c384a3001e) (w 0x17bc21a80ac804b 0x16cc59087311306 0x2b624d85870742 0x9624480250039))) (q (q (w 0x7208fc61315e9 0x184c34541238912 0x2ba20a8c5d30c32 0x9462481578cd2) (w 0x48c00780310742 0x75c4e9415182a2 0x55e007815682db 0x86c5e78c5d0955)) (q (w 0x1f2c2ea84b702c2 0x1a84574868b0d1a 0x55c286816d001e 0x186401880251892) (w 0x5446a483a10c26 0x128c24481230412 0x5b4350881082db 0x8240a88d490a1a)))))) (q (q (q (q (q (w 0x48c0ab8613001e 0xe8401880251892 0x14e45d68ae882a3 0xc4072858702a2) (w 0xaf4091800f004a 0x546091800f0936 0x1fba0a2c4610289 0x5a20abc4cf162e)) (q (w 0x1dc4084865f0a2e 0x1bf438289b50da2 0x55c5e880b5133e 0x15645df892f187e) (w 0x38c3508ae904f2 0x3c31d803101ca 0x29427b819b0246 0x143c0d981450c56))) (q (q (w 0xa8401281590b0e 0x48c00782b702a2 0x7c2012c0310946 0x29626784b70bc2) (w 0x30fa091c49b0579 0x2efc3508887014a 0xc42c381230326 0x9e41d08c49004a)) (q (w 0x5442d98bac82a3 0x4820a8c0e50b0e 0x544090cae90912 0x174c6a441518062) (w 0xaf41af80a50d16 0x151c2db82b50c32 0x23041048bdd0a1e 0xc424d85870742)))) (q (q (q (w 0x10bc6254157804a 0xac409180a5000e 0x6f4001802307c6 0x39424485870742) (w 0x341a052c15102ae 0x3942c380a50b6e 0x15b413140a582ae 0x20fc47e83090c66)) (q (w 0x3c05684e11876 0x128c1d080a50b66 0x66c0a880e50912 0x3c15a40a582ae) (w 0x1224052812390f2 0x2222052c0250062 0x54601280310d36 0x12840a8806515c9))) (q (q (w 0x2ba20a8c0a50062 0x2b4052803100ca 0x15c2052c0e502a2 0x2b415a415798a2) (w 0xc401280a501ca 0x122409140a582a2 0xc2012c0250062 0x143461f41238d42)) (q (w 0x3940568123172a 0x2b601283670caa 0x141c26081270c15 0x29c0bd41238ce2) (w 0xa84104821302e2 0x29407283a1015a 0x47a056c02506ce 0x1c08fc09b0ba6))))) (q (q (q (q (w 0x358c104850f07c6 0x2b4001802b0042 0x12242c383a10246 0xd9c23680a501ca) (w 0x341c2a340ad804a 0x3942c383a10b6e 0x10a056c0ad0247 0x12c1f14043809e)) (q (w 0x9a40e9806304ae 0x143c10d81bd0baa 0xe840218621051e 0xd7c32a80e50b0e) (w 0xb32027c0250246 0x8040fd83e30152 0x161c1d081bd02de 0x48c1af865501ca))) (q (q (w 0x2b4027842d004a 0xf42054c4a30912 0x2c7c0f3411f823e 0xb3408f83e303fe) (w 0x143c30c86211a7a 0xe84027842d0152 0x39424485870946 0x48c1af80ad0caa)) (q (w 0x47c1f1404f804a 0xc01580210a1e 0x12242c383a1009e 0x94091835f01ca) (w 0x13c29480b0809f 0x11b401285870246 0xaf2027c031054e 0xf8c04d84310d26)))) (q (q (q (w 0x16dc5c380030046 0x186c08c81450b66 0x143c29f82a10c2a 0xe840278bcf17a2) (w 0x39424d84890b0e 0x482027c025014a 0xc4012804f00ca 0xd7c63f8ae4804b)) (q (w 0x1ec24d89150086 0x128401283a11182 0xc62c3850f0c42 0x19a4021c3b31291) (w 0x126c48a86a5113e 0x24141d0858700f6 0x13e01284890942 0xdd2052c0630485))) (q (q (w 0x4fc3658949019a 0x60423f40a98306 0xf8c0258099013a 0x2a43d1827d00be) (w 0x25fc052884b0392 0x1224482849b122a 0xe842a388c100f6 0xc6b1892d0b0e)) (q (w 0x65c01284a1110a 0x9424d89150062 0x65c48a40318942 0x17e24d84a1004a) (w 0x8ac1258c910859 0x29612d80fb042e 0xdcc25b8a970085 0x1dc5e7817709ce))))))) (q (q (q (q (q (q (w 0x2b631089150192 0x2a412a8b310f45 0xdf41bd81c90bee 0x92c0ed884b0ae2) (w 0x29444280ad118a 0x25fc251803100be 0x19e403d849b122a 0x24b410483a11182)) (q (w 0x122401289051ac6 0xc62c3850f0942 0x2304027868b0085 0x179c30c8489120a) (w 0x128401289150a8e 0x161c28780310936 0xecc48240318742 0x126c48a8489009f))) (q (q (w 0x25a052c0250942 0x7541114097899e 0xa2c5e78191113e 0x25c625827b193e) (w 0x245425180a51292 0xe842c3807b0936 0x114424489050062 0x9457b84450896)) (q (w 0x9ec15f40978942 0x14fc2f381f917a2 0x112c2228119012e 0x94482849b122a) (w 0x161c03d84890942 0x8ba03dc0310742 0x25e24d84a1004a 0x195405d8a8b0bed)))) (q (q (q (w 0x96c07d83b31292 0x24542c38097113e 0x78401881b30936 0x12240128905005a) (w 0x2522016c07b0942 0x13c4277880f02ae 0x2454244890509d2 0x1ee25080250936)) (q (w 0xf44025847f0131 0xf8c56c85f9177e 0x4343d1805304fa 0x26648280e30306) (w 0x70c0e48c211259 0x252404c86cb06ea 0x161c097816b0766 0x1dc3f64099920a))) (q (q (w 0x25c44f807b0132 0x6cc425897f0376 0xe8401688850062 0x9424d89150912) (w 0x1ec0cb40978942 0x1d340b9843d0a32 0x11443d18a0b0da6 0xc40d9884b012e)) (q (w 0x2414016888501c6 0x126c25089150912 0x1fb2016c02512fe 0x130c2638bd1019e) (w 0x112c2228119005a 0x12840128915012e 0x94482828d0936 0x2412016c4890942))))) (q (q (q (q (w 0x12840128031801e 0xdec05d407b8912 0x327c34585f90326 0x22142f0827b032a) (w 0x1a5c09282ff1292 0x2f42c581f103da 0x24542c3812f02d6 0x17ca04bc947120a)) (q (w 0x65c187826d0bae 0x133c26f8af71166 0x14a429c80970fda 0x25fc2c386130c42) (w 0x251c244849b122a 0xb4250802500f6 0x65c4a34097845a 0xc3c1368d188133))) (q (q (w 0x1892052c4cf1166 0xc0434b8125054a 0x1fb40f6816b017a 0x25c1508099014a) (w 0x126c48a897f0b0e 0x251c2358489120a 0xb4250802500f6 0x2940fb4097845a)) (q (w 0x2bc33982a109ce 0x8b404b86190972 0x9403d849b0b0e 0x252204bc02d0942) (w 0x139c25b869715f6 0x65c4a38915014a 0x230410485470b6e 0x24542c383a1012e)))) (q (q (q (w 0x9403d89470936 0x2f4092407b8942 0xa8408c409782d6 0x1ec1d08bd1179e) (w 0x241402f828c8133 0x17e24484a1004a 0x2522014cc350051 0x4ec033869703e6)) (q (w 0x19e63f82d70706 0x1e8c407813d004d 0x5cc0b087ed00a6 0x49401a810b02aa) (w 0x2d414b87050da2 0x2f44033888501c6 0x25fc251838f028a 0x1224482849b122a))) (q (q (w 0x1ec01489470336 0xb425080250b0e 0x9e40da83a11892 0x9e016824f00be) (w 0xf8c04d8afb0085 0x26430a8445170e 0x6e40118bd1179e 0x17c01380030056)) (q (w 0x126c48a85870742 0x12242508025120a 0x714345402380f6 0x9f40638072804f) (w 0x1e8c40787ed08a2 0x25fc0b9816102d6 0x126c2508025122a 0x17542ae402980f6)))))) (q (q (q (q (q (w 0x2214334868b1796 0x29c34b81251292 0x31c44a4402b816a 0x34c010869707c6) (w 0x19a4013402184ba 0x241401580210086 0x2524334868a8043 0xa401085e70766)) (q (w 0x241424d891512fe 0x251c6b188c10912 0x16dc310861917ba 0x8c2878bcf0a8e) (w 0x128c03d83a10b0e 0x65c01284a1005a 0x2f744a3849b122a 0xe8401184a1004a))) (q (q (w 0x115c0638ca68043 0x31fc16b82a9058a 0x230401680250942 0x1ec2878bcf0c42) (w 0xe8401185470b6e 0x8601082790b0e 0x17c01081251109 0x1224482802d12fe)) (q (w 0x12840128bdd128e 0x8c2878bcf016a 0x8603d83a10b0e 0x840ba8029113d) (w 0x126c012897f122a 0x8e4a080218942 0x932013c4f50885 0x1b1403840298312)))) (q (q (q (w 0xb624d88f28057 0xd6247807900fe 0x31202fc487012a 0xd4467406785da) (w 0x1ae4565403580be 0x1c619f896280bf 0x15246a080250f71 0x9bc47a40258f76)) (q (w 0x2fc02c80c080f7 0x256246826a80b3 0x239a04dc20d0189 0x2561358493012a) (w 0x252052c2650d15 0xe5c19b40958d42 0x12344794095812a 0x23ca04ac09504d6))) (q (q (w 0x252053c8df0046 0x239a04ac26b0932 0x263404540a98d42 0x26405488f2815b) (w 0x289c2fb8bb708aa 0x19a40c385d5133a 0xe5c19b81c70ae2 0x12ac5198237131a)) (q (w 0x2edc1ef84548133 0xa5405240a989da 0x2a42fa85c50a76 0x61c2ea8b7b09da) (w 0x25423985710cd2 0x2644c68397038e 0x12ac519814f1352 0x1a841554099815a))))) (q (q (q (q (w 0x263404c8397066e 0x26341cb8337055a 0x2634045801b0132 0xa7c01d88e68037) (w 0x6c065809512f2 0x16dc2fa401b931a 0x22e5b588e08077 0x14241dd86191715)) (q (w 0x15642be840f17fa 0x17341498b3f141a 0x12144058564812b 0x25641ac83550c32) (w 0x14241e385371716 0x234a04cc6510b9a 0xa4c04c8bfd1056 0x41204ac5cd012a))) (q (q (w 0x17342f8852d01da 0x20ac59f80950af6 0x12940f2409591a6 0xd641aa80951216) (w 0x2b645db8bfc812b 0x1a2c3388b3f144e 0x2562e68651012a 0x234a04cc0e90b39)) (q (w 0x3b204ac0950af6 0x1447e40a58156 0x1615786451732 0xba054c17f1755) (w 0x3c3bf802f8ca6 0x206a056c76b0efa 0x1db43b580350d36 0x1fc4594035815a)))) (q (q (q (w 0xfbc1fd83f5006a 0x2b635388c4806b 0x2b2057c00f0ed5 0x1da4243881b0916) (w 0x22f4057877f006a 0xd61fa83ef07f6 0x12056c5950189 0x6c49b40058c8e)) (q (w 0x2c634d83b2815f 0x258205dc6550271 0x18ec38040c78c76 0x3361ac8b1e8197) (w 0x982067c0210491 0x194c07540d383c2 0x28631c80a081cb 0x9a074c63b1585))) (q (q (w 0x164c06240278c86 0x47e13980c481d7 0x312090c2790189 0x15f406241238b12) (w 0x4be16b80c4824f 0x31209cc1db0189 0x18c062406b80d6 0x4ee0d880c480c7)) (q (w 0x31209ec1d30189 0x6bc062413f83ba 0x1a603480c4828b 0x3120a7c2010189) (w 0xe4062415183b2 0x55e10280c48073 0x3120acc20b0189 0x7ac0f340c5840e))))))))) (q (q (q (q (q (q (q (q (w 0x5be0f581be82db 0x5620b8c1eb03dd 0x1ac37c41758242 0x1a8401a417b815a) (w 0x195454982c4830f 0x61e0c3881a8313 0x4840c6c12f0705 0x65624d874a8327)) (q (w 0x1fc4624187830e 0xd43528769030e 0xd63af81951036 0x61e1ad85370799) (w 0x215c480801f0565 0x291a00fc0e30392 0x203cc65f00f2 0x2bb440b41958272))) (q (q (w 0x18dc52389250cbe 0x484056809a832f 0x8449280010346 0x262000c19b11ea) (w 0x4bc06288870386 0x221a0d7c121015a 0x6bc00f81a301f6 0x2ba407a819b0002)) (q (w 0x38410c86b90e4e 0x2b445e680530026 0x374463816109e2 0x1d443bd8711124a) (w 0x1dbc3ba87390ee2 0x291c2a4840b0cbe 0x11cc47a88e10042 0x5414e40018c86)))) (q (q (q (w 0x312009c0bf0216 0x5d200ac11f028a 0x48c2fc40f5825e 0x42e22685b50242) (w 0x17e2b781a500bd 0x51605c82850539 0x4840bac3550319 0x22520c6c6a3112a)) (q (w 0x6963518913012a 0x70c30e8a77102d 0xd5432a84771276 0xf1409f855e835f) (w 0x6c62de85f4827f 0x86a0d9c00f122d 0xd7c14782c3027a 0x2b446941b5935e))) (q (q (w 0x6e6107891e836f 0x26f20ddc2250069 0x69c29840eb81d6 0x19ea0dec62f0b5e) (w 0x6fe30385ff0f06 0x244c0e2c02111a5 0xaf40d288e71332 0x720d2c00f122e)) (q (w 0x2ae46981a50156 0x234a0d2c50517f9 0x122446940a5814a 0x6dc04d41d391ce) (w 0x7160e2890a836f 0x9fc4d6812f0346 0x7561aa829b052e 0x15c20ebc6530b45))))) (q (q (q (q (w 0x1f8c04281c7195e 0x7c09080ad1962 0x1dd446980211216 0x1dec3b787110d7e) (w 0x243431b86270cbe 0x262c3df88e7012a 0x4f406941d9922e 0x6da069c1c70ae2)) (q (w 0x257c02982990336 0x6d427480d50142 0x1afc09781210bc2 0x2ea43b787390ef6) (w 0x1efc04a890d0c6e 0x3540ea40a19316 0xc743f180bd035a 0x2ea43bd86bf0142))) (q (q (w 0x189c0c6815501a6 0x239c04a890d0c6e 0x21ec32a898b0f7e 0x245c0e988f903b2) (w 0x29415e80ab1226 0x2ff41c788d28143 0x68c13880bb1216 0x1f8c19c8501100a)) (q (w 0x1dec35f8277063a 0x1efc04a890d0792 0x712069c6271316 0x3fa0c6c95f13d6) (w 0x137c18780cd0c36 0x2d405e830b0fc6 0x35406e81d5100a 0x34c2f084e9031a)))) (q (q (q (w 0x1afc32a88e70cba 0xf243b787390ef6 0x262c3df8095121a 0x284032862711f2) (w 0x74c47c81d910f6 0x2ac0528917057a 0x6942cc40959226 0x194c1c58b2100c2)) (q (w 0x246448b80ed11ce 0x25444a86a30d3a 0x133444840619226 0x2865908890812b) (w 0x2561c58095156a 0x28455a85050b31 0xbc1c58653012a 0x23ac0468876805f))) (q (q (w 0x3c017801c812b 0x3362017c0610d4e 0x105c30280410b6e 0xc1e1800b0a0a) (w 0x1062f385e50012 0x173441582930015 0x249467a85f48143 0xe3c22580ad125e)) (q (w 0xa4c0058a270142 0x19c07887ca8143 0x19e06281590336 0x172c12080e70ec9) (w 0x171c11f84250142 0x70c0cb80cb102a 0x1d443ba8d7d00ce 0x1dc43b787110d7e)))))) (q (q (q (q (q (w 0x231c1408bb10ef6 0x2b45df80630066 0x19e49285690242 0x18c056815101e9) (w 0x19c65887ee80c7 0x18c44380ad0242 0x2b42e6813e80cf 0x19c24481948143)) (q (w 0x19e01080a1125e 0x54a050c4f10131 0x19cc13a812d0096 0xd6c0eb850d01f2) (w 0x24408898f15a6 0x19c470404b8ca6 0x1a6c3538ae911ea 0x40412040678d42))) (q (q (w 0x10ac4088d490a0a 0x2e2c19a835b09d2 0x289c30c88870d16 0x173456c8c23042a) (w 0x1444928b3f0ca2 0x1442bd88e080a3 0x1dd400f801080a3 0x20743bd876f0e22)) (q (w 0x1ab414181a0803f 0x1cd411c875d080a 0x1f2c052c14500be 0x1bbc35f8775035e) (w 0x8ec200877b0ede 0x68c536800b0792 0x221c12c80bb01ee 0xcc4638629003e)))) (q (q (q (w 0x2382055c56d0c6e 0x39e49280d38042 0x12c13882410156 0x2ba4353869b1022) (w 0x12e03386a111ea 0x1f2a055c0e711e9 0x1d8439a40ed891a 0x44c0a286b900be)) (q (w 0x1b4c37786bf080e 0xf240d1877b0476 0x3b40c7816114da 0x23d401988c708e6) (w 0x2bb403c40338c52 0x1f44438c2d035e 0xcc1208001003e 0x15b402580ab0a5a))) (q (q (w 0x19c028892f0c6e 0x1a8435380090006 0xe030802f15d2 0x1afc0d7815f13d5) (w 0x1dbc3ba87390ef6 0x221c073862b0792 0xf243b784f10b92 0x5b423b40098c56)) (q (w 0x39a019c0ef0102 0x20440198887003e 0x17c2004c5490012 0x15ec5ea80338466) (w 0x238459f85cd0042 0x1f40578009125e 0x29411d400991ea 0x30fc0d18a6d0802))))) (q (q (q (q (w 0x221c13880bb00ca 0x400f81cb1022 0x1dec35f86ef118e 0x291c32f876f0eea) (w 0x84492856f0c72 0x221a00fc8f511c2 0x27ec10a845109d6 0x24bc2e6882b0af6)) (q (w 0x197c3bd86d3003e 0x844928a470ade 0x90431c800911c2 0x23d40018ae90d4e) (w 0x2603086a1005e 0x7e4088ad3030d 0xbc3508ad70011 0x285c4cd400980c2))) (q (q (w 0x12e17d80bd01aa 0x1462ea813d0311 0x102a02fc0ad0099 0x1fbc025806581a6) (w 0x144497830f0c6e 0x19541aa812f042a 0x74244801e8097 0x1a6c06a80e301b6)) (q (w 0x102a00fcae90d42 0xcc2e681e9002a 0x3a4368810d00a6 0xd644b088110e1e) (w 0x48419a866906b6 0x221c140863b0c56 0x3c449240158096 0x3140cd88e10042)))) (q (q (q (w 0x14c0e786bf0ea2 0x2b440a6877b0ee2 0x24bc0f480651752 0x4842e385d50b9a) (w 0x12c443863b0c56 0x169c000892e8067 0x141433888110482 0x1a3c5db8c3f0a0e)) (q (w 0x5401985f7144e 0x175451340018242 0x9c40ce8c3f061e 0x5ac0b087ef1022) (w 0x12c443801f0002 0x23d409086a700be 0xbc57480030012 0x6ea000c0610d42))) (q (q (w 0x994095813b0906 0x39430280cd0a0a 0x12ac03b81c7043e 0x59409c81950ca6) (w 0xc35088f50002 0x1840178ae90012 0x184017804c8003 0x1a8400087cb0946)) (q (w 0xbc47a802f00c2 0x1a6c27b80610d42 0x18435380a300c2 0x17e2001c2df0003) (w 0x2609185b7023e 0x2a5200ac00300f5 0x200fc88f0006 0x5400f802f8936))))))) (q (q (q (q (q (q (w 0x340058034802b 0x6143ca4007800e 0x1a3433880068017 0x3632984fd171e) (w 0x7e46784870001 0x1ee4042830f0fb9 0x2dec3bd86bf002a 0x24c5c7800709f2)) (q (w 0x2143ee40338002 0x54000800b0f72 0x4c1c4400b8126 0x11ec22c88d90f72) (w 0x2c27482e708f2 0x1ce43bd86bf0da6 0xa04315865f0ede 0x2a40ad88d70802))) (q (q (w 0x21d401984d3089a 0x7c00e81410cbe 0x24c467849f0c56 0x2e12005c001002a) (w 0x2f4024815502ce 0x1f7446b802501c6 0x132427c8b7b061e 0x351443a810b000e)) (q (w 0x745c7800b00ca 0x24c467849f003e 0x2e0008003002a 0x1c446028c1510e9) (w 0x740a0865f0ef6 0x5419a862b003e 0x24c00c80248027 0x57408680550c56)))) (q (q (q (w 0x235c01287ff0f32 0x1c2c38789b50da2 0x56c00480c708a6 0x21d46a28d430502) (w 0x19a41ad821d0026 0x127c01e800b066a 0x400a8093119e 0x2dea004c01f003a)) (q (w 0x4841c185710a36 0x2409c80010126 0x71c334400b802a 0x2600a80090016) (w 0x127c3dc82f111ad 0x7446788750002 0xfa005c009003e 0x2e3c0468cdb0b8e))) (q (q (w 0x235c07180010126 0x5400d87b914ba 0x197c274811a8027 0x1ffc2e386270d1e) (w 0x38c001808d11c2 0x134c22680a911ae 0x24c43a87b90026 0x29740008141119e)) (q (w 0x54005801b0012 0x2e0a009c01f003a 0xacc47089510c4e 0x21d40ad88d70392) (w 0x6c009833506b6 0x5040048a5d0016 0x54001801f003a 0x289c22380068013))))) (q (q (q (q (w 0x474093812115b2 0x11340d8400b8b9a 0xe0c0b881d08027 0x17d420a84710a36) (w 0x28cc269844d093e 0x6ac30d8673000e 0x173408e8537184e 0xec082400b8016)) (q (w 0xc00384470bea 0x19a413b85cd023a 0x400488cf0016 0x4c04980150cba) (w 0x233c005866904ee 0x432e80090b9a 0x40238093002a 0xc09a4009802a))) (q (q (w 0x24001808a8017 0x4e001810e8013 0x32a00cc0030521 0x14c4a880c50386) (w 0xa0404280570dfa 0x40988008803f 0x940178008804b 0x17541878014804b)) (q (w 0x4478844f0bee 0x14f4219402f8012 0x8c40b381330f36 0x4940548ca3029e) (w 0x1f7c606808f003e 0x2dbc43b80e3005e 0xe9c0568121008e 0xc47888f5089e)))) (q (q (q (w 0x123c00e8025002a 0x21da00fc0090002 0x11c017c8eb05e2 0x126c478801f074e) (w 0x4247801d004a 0x2a00fc009002a 0x7c00480010936 0x7a41bc8156803f)) (q (w 0x51c1188041001a 0x2dbc1d384fd0c0a 0x4842fb85d5177e 0x23a006c0ad089e) (w 0x3447a87bb0576 0xc049804710ee 0x62c0bf81850012 0x126c0008015003e))) (q (q (w 0x22006c0090002 0x1eea012c001091e 0x11c012801d005e 0x62c0048093074e) (w 0x340008015003e 0x1fdc19c87d4805f 0x12c43e040338f62 0x1f9a01dc7a70f86)) (q (w 0x56c01d82f1035a 0x18e402388b50066 0x24c00e83a70042 0x24006802f091e) (w 0x62c0bf818502aa 0x360008015003e 0x252c40881170fdd 0x64247801d0296)))))) (q (q (q (q (q (w 0x62c0098009008e 0x400f818502fe 0x360068003002a 0x4842fb85d50ae1) (w 0x4049844f015a 0x4e00a800d0012 0x1c441ba85a90565 0x2543bd876f0b8e)) (q (w 0x23ac0e4856d0792 0x1eec43b80e3074e 0x24c0238025003a 0x6c00480010026) (w 0xc52f8015001a 0x4004849b0016 0x114428381908003 0x289c2fb8a67000e))) (q (q (w 0xcbc2ea8b7b133a 0x6c5df82230ae2 0xe0e38077072e 0x1d419f83430de9) (w 0xae414381b88013 0x1334003400b8566 0x4e09e8a8e801b 0x194c2cc8b21006d)) (q (w 0x6624488de802b 0x245200ec02311bd 0x12200fc9470d2e 0x8e06d83eb0286) (w 0xb0a00cc01911e5 0x3d2012c12f0026 0x4e056806b0026 0x1e26f84cf000d)))) (q (q (q (w 0x561c58d670029 0x62017c69f0145 0x1a9447a4033940e 0x6424a8032806f) (w 0x6414689048033 0x221404b828c8067 0x8d201dc019120a 0xc844a389411962)) (q (w 0x1f24010803b0fda 0x227c09088df015a 0x21c491403b9282 0x250447980210076) (w 0x1f2444280e311be 0xee4968019120a 0xec016c02d1229 0x58c2df403b91be))) (q (q (w 0x2504479802115de 0x251c44280970fda 0x6448287c9001e 0x237c44f803b005a) (w 0x4f403480f48077 0x945478c91007f 0x96056889f06a6 0x6d453780f30121)) (q (w 0x22cc2fc81470836 0x9c432a850d15ee 0x251c10886971292 0x2b41a98193004a) (w 0x250444f812f0242 0xd2012c03b11be 0x94059830f007e 0x227c4a08063015a))))) (q (q (q (q (w 0x96479803b11be 0x315407e802b138d 0x1d4c36886bd00b6 0x1c0c38280c100b2) (w 0x5ac06c80bd0a02 0x230c01986310346 0x24b43e48019120a 0x64027402b804a)) (q (w 0x5cc02d80c0807f 0x1cc5fd87a3016a 0x1a2c0038af70736 0x9c432a850d193e) (w 0xc3c4a48b7b0baa 0xd4c2df837b007e 0x8449181a30f92 0xac3f689410166))) (q (q (w 0x227c4a080211246 0x23cc012803b11be 0x9610a8042800f 0x1c00c890515de) (w 0xb44a0889f0076 0x2fc0d4400791be 0xedc01180d70b5a 0x13d410c81cd037a)) (q (w 0x5a4038894d108e 0x254439c87750132 0x37436686cb0ea2 0x149c14084f102c2) (w 0x6fc21f87468047 0x11ec26285ad00ba 0x1dd40b48027108e 0xf3c08684f10e72)))) (q (q (q (w 0x37401181090172 0x22402e402b82c2 0x13c401380e1098a 0x58406e83cf021a) (w 0x35c0d389da804f 0x1c440388c150686 0x1bf43a280270e82 0x4241e780b90056)) (q (w 0x248c31880330046 0x230c14088f30042 0x58406e8941126a 0x237c003880f0f92) (w 0x644828723125a 0x2cf400981908047 0x227c09789470642 0x19ec5f385188027))) (q (q (w 0x2522013c62f098e 0x1fb4015c0b11962 0x1d3423d8607004e 0x1b2c36987830e72) (w 0x1f240b080dd0d9a 0x484056880f09e2 0x4c44f89050e46 0x145446f8023110a)) (q (w 0x9e00c8941000e 0x8b40bd83a30381 0x14c0ba809b0322 0x2f434b81071292) (w 0x1f240b080dd0fda 0x4840568905101e 0x1454009889f025e 0x237c0108019000e)))))))) (q (q (q (q (q (w 0x25341da802b1282 0x484056880f0f92 0x8c442889f120a 0x840138019000e) (w 0x2a32019c94111be 0x1bc21e80f50872 0x14640298bbf02ea 0x131c0838949026e)) (q (w 0x3743f680bd0d2e 0x203c27887c902c2 0x227c09080ad120a 0x1c28a88df0026) (w 0x1d1401580191282 0xcc3a087390db2 0x4840568021004e 0x8c442889f120a))) (q (q (w 0x23cc00c894111be 0x1fb40108cb08027 0x1a5c04b88f31292 0x237c05687c9110a) (w 0x251c4a0889f0242 0x8e00c8905001e 0x251c01182150469 0x25040568013001e)) (q (w 0x237c00c8905113e 0x4541838c6a8027 0x4a2011c4f101ba 0x3154070895f0b5a) (w 0x26d43a88739116e 0x68c31886cd0d96 0x17d412a830e804f 0x27c04e83d704fa)))) (q (q (q (w 0x1e8c228827d0302 0x9c086836f00a6 0x8c3f68321128e 0x248c31881a301b2) (w 0x250449688f30042 0x1f240b080dd113e 0x2414003880f09e2 0x1e00988df0032)) (q (w 0x1fb40108b3f1961 0x1a5c04b88f31292 0x2bbc3e4889f110a 0x3c4a3894111be) (w 0x9400c8905000e 0x227c4a0800715de 0x237c0168019120a 0xa2400c8030800f))) (q (q (w 0x23cc2518d59000e 0x327c29b400791be 0x86a009c35b1056 0x260c6ad852b13ce) (w 0x288c6b381190baa 0x19ac32a8be519a6 0x8e47983651642 0x6631e80191205)) (q (w 0x6600c86a50145 0x25d2012c2510f79 0x1a013c00700fe 0x77c47a402b8332) (w 0x234a015c0070056 0x9c00384a10d4a 0xb401b88e6805b 0x9e013802b0cf2))))) (q (q (q (q (w 0x1b0c2cc85d30019 0x1a015cb210c92 0x129c003402d893a 0x1e013802d119e) (w 0x1a013c0211a99 0x137400640078002 0x23840108942801b 0x76000801c805b)) (q (w 0xac11484350019 0x19242d985851306 0x25d434f88d2801b 0x842c282eb0106) (w 0x244a015c007093a 0x74015849d005e 0x34471402b805a 0xb401585570042))) (q (q (w 0x1a94013400d803a 0x72006c01d001a 0x3600680278aae 0x3400e8021002d) (w 0x76467800d804e 0x34010c00111e5 0x23d4067833c804f 0x1c03f800d1122)) (q (w 0x2732015c01d004e 0xac013807f001a 0x5da013c00d11e2 0x1c07d402b800e) (w 0xbe00380c8805b 0x782018c00701a1 0x1c1cb4033800e 0xfe00385708077)))) (q (q (w 0x80a020c00703f9 0x1c0fa4043800e 0x126003818e808f 0xa2025c0070445) (w 0x1c12c4029800e 0x13e0038076809b 0x6a01cc0070071 0x1c09c401b800e)) (q (w 0xe003800280a3 0x1e013800d11cd 0x400e84a7014d 0x448a4007800e) (w 0x76000889e801b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,121),(1,77077913376021765313462448),(2,14362271799),(3,229),(4,65803073630516355561479434714822656004),(5,421971072716484102983650821692595774930966),(6,16644833376),(7,2072663),(8,16912449560),(9,631424382328731132763183505528),(10,77078356169959120089817208),(11,16711745600),(12,16107110497),(13,1581209),(14,16644571200),(15,1135043460572635256),(16,2031828),(17,9408979024653212639352),(18,117655797940248),(20,140204713124023),(21,101167016476820),(22,12953526455),(23,14295408787),(24,14295408773),(25,1499315),(26,9798992004),(27,138552692973633),(28,16711622696),(29,2072769),(30,1491011),(31,1581230),(32,140200686051478),(33,101167016550548),(34,2039894),(35,1148550411030372535),(36,794710),(37,1148550409084141728),(38,140200686051463),(39,1581213),(40,12953526312),(54,15101239320),(63,2040001),(80,15237447501880391680031),(81,1966144),(86,132506789158952),(88,136347965464663),(97,2039832),(111,17046683713),(117,1148554810351878184),(126,8052809885368284702762095335383058),(136,16711843864),(144,132504104607784),(183,1026915284114505769),(188,2040033),(193,84628386433217748785111057),(217,123153624596567),(239,2072825),(241,123158188253309),(272,107598678058756990325628973),(286,108203214755541699262930991),(325,1116958684795822145),(326,136347764326487),(345,1396149973036613654),(432,136902083600481),(487,1261025489527685125),(507,287234733911821991750637297705),(626,17047396478),(635,2080894),(678,12617996332615759814681),(740,124825391327875843876003871),(860,1842008532686258180),(924,3383639),(927,3514711),(932,3514721),(936,3416421),(954,3383655),(1116,14942159953224739758086),(1190,12618009843414641926169),(1192,3383607),(1306,72845455265533977341075592),(1308,963857191877664901),(1316,9408924972109151125670),(1386,178126320082948),(1394,139654621298785),(1414,138551887667265),(1426,881451091183166767883663024196),(1508,1468229559052197894),(1514,631425591254555267487008948396),(1578,107598678076772488547999780),(1673,10330568516987066195975),(1718,16644841592)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728368 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x9e006868315c9 0xbe01780310069 0x9c01d8001003d 0x2c4013c045003f) (w 0xd6021816e8063 0xc201dc3610061 0x9a018c03b00fe 0x9e0f180310366)) (q (w 0x7e013807f003d 0xaa013c0011ada 0x9a015c007006a 0x1f2200fc01f02f2) (w 0x252200dc89f0036 0x7c0128941002a 0x46008800f0002 0x24144a380151281))) (q (q (w 0x8400f80011292 0x54000828c802b 0x9624d800c802b 0x8401286a50029) (w 0x292200ac00111be 0x7c06f4025876a 0x128407588dc804f 0x23c400a80270072)) (q (w 0x5401c802701d6 0x9e00f84f6802b 0x14409080ad0005 0x28c000889f11be) (w 0x2272001c027002a 0xc01c88a301d6 0xa00ac01f002a 0x42001c01500fe)))) (q (q (q (w 0x44401040118186 0xacc11e800a802b 0x2e001801f0392 0x4400e86a50019) (w 0x400d400d802a 0x36061800d06da 0x32008c01f09c9 0xfa006c01500da)) (q (w 0xa2a00ac17d146a 0x24b200dc0490942 0x1aa200ec1c3004a 0x15ec5ea401f803e) (w 0x17243a74025800e 0x67c012892d18aa 0x18b433c821d0b5e 0x9600380031246))) (q (q (w 0x1084220856b1649 0x14643048bc915aa 0x1cfc3a4854d08f6 0x24385870f0ea2) (w 0x1449a84f1004a 0x9f400680e308e6 0x248c31687370f46 0x203a004c0070006)) (q (w 0x7c2638009002a 0x1ae43c787270e56 0x22e4029845101fa 0x42408687a3016e) (w 0x38c0c18d13079e 0x227c02787ed02d6 0xc00680110942 0x172400e894c8013))))) (q (q (q (w 0xc39c84f10142 0x8842d783f6802b 0x24b42b585270016 0x18b400a880f0026) (w 0x25443ba800f128e 0x2436686cb0ea2 0x14071801b113e 0x340248473007a)) (q (w 0x442508923126a 0x128444280070006 0x2452002c0010032 0x400280078942) (w 0x12840118946800b 0x250401489428013 0x1400086a50012 0x122451c40098022))) (q (q (w 0x12c01781490056 0xb4020804d008e 0xcc05184a1113e 0x2400340038006) (w 0x40c00280010006 0x122001c011001a 0x234c00b8b0d001e 0xe001800111be)) (q (w 0x127446f40058936 0x600280030002 0x239c01081df006d 0x233c03f8891094e) (w 0x10042 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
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
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2728368 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3970 u42 42),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1029,Z1905,(R u57 Z2918 57)⟩,⟨⟨(R Z323 u5 5),Z4060,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u57 Z1239 57),(R u108 Z2201 108),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z563,Z4128,Z563,Z563⟩,(R u94 (R u85 Z1478 85) 94),Z2417,Z3566⟩,⟨Z817,Z1649,Z2682,Z3868⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3997,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1080 21),(R u37 Z1959 37),(R u121 Z2943 121)⟩,⟨⟨Z406,Z4077,Z406,Z406⟩,Z1317,(R u108 Z2263 108),(R u64 Z3276 64)⟩,⟨⟨Z645,(R Z4144 u56 56),Z645,Z645⟩,(R u94 Z1542 94),(R u108 Z2479 108),Z3632⟩,⟨Z897,Z1752,(R u37 (R u21 Z2720 21) 37),Z3913⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4025,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1144 21),(R (R Z2034 u36 36) u56 56),(R u57 Z3012 57)⟩,⟨⟨Z476,(R Z4096 u56 56),Z476,Z476⟩,Z1375,Z2325,Z3341⟩,⟨⟨Z724,(R Z4162 u56 56),Z724,Z724⟩,Z1566,(R Z2589 u122 122),Z3724⟩,⟨(R Z934 u81 81),Z1799,Z2797,Z3932⟩⟩,⟨⟨⟨Z175,Z4042,Z175,Z175⟩,Z1199,(R u121 Z2096 121),(R u108 Z3098 108)⟩,⟨⟨Z521,(R Z4112 u36 36),Z521,Z521⟩,Z1431,Z2374,Z3488⟩,⟨Z784,Z1595,Z2644,Z3817⟩,⟨Z980,(R u108 Z1862 108),Z2856,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3974,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1039,(R u37 Z1913 37),(R u57 Z2926 57)⟩,⟨⟨Z335,Z4064,Z335,Z335⟩,(R u57 Z1251 57),(R u108 Z2251 108),(R Z3258 u128 128)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4132,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u85 Z1488 85),Z2425,Z3572⟩,⟨Z821,(R u37 (R u1 Z1672 1) 37),Z2686,Z3881⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4006,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u94 (R u85 Z1104 85) 94),(R u101 Z1985 101),(R u57 Z2948 57)⟩,⟨⟨(R u65 Z440 65),(R Z4081 u42 42),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1328,(R u108 Z2267 108),(R u64 (R Z3286 u56 56) 64)⟩,⟨⟨(R Z665 u69 69),Z4149,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u94 Z1547 94),(R u121 Z2516 121),Z3645⟩,⟨Z903,Z1756,(R u101 (R u85 Z2746 85) 101),Z3919⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4030 u56 56),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1159 85),Z2047,(R u121 Z3026 121)⟩,⟨⟨Z495,Z4100,Z495,Z495⟩,Z1391,Z2356,Z3412⟩,⟨⟨Z757,Z4166,Z757,Z757⟩,Z1577,Z2594,Z3762⟩,⟨Z945,Z1811,(R Z2829 u56 56),Z3937⟩⟩,⟨⟨⟨Z183,Z4047,Z183,Z183⟩,Z1215,Z2112,Z3129⟩,⟨⟨Z531,(R Z4116 u42 42),Z531,Z531⟩,Z1435,Z2382,Z3509⟩,⟨Z789,Z1599,Z2649,Z3835⟩,⟨(R Z988 u81 81),(R u37 Z1879 37),Z2889,Z3955⟩⟩⟩,⟨⟨⟨⟨Z35,Z3979,Z35,Z35⟩,(R u85 Z1060 85),(R u101 Z1935 101),(R u121 Z2935 121)⟩,⟨⟨(R Z352 u69 69),(R Z4068 u42 42),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u121 Z1277 121),(R u108 Z2255 108),(R Z3262 u128 128)⟩,⟨⟨(R u108 Z598 108),Z4136,(R u108 Z598 108),(R u108 Z598 108)⟩,(R u94 Z1530 94),Z2430,Z3579⟩,⟨Z825,(R u101 (R u65 Z1698 65) 101),Z2690,Z3892⟩⟩,⟨⟨⟨Z87,Z4015,Z87,Z87⟩,(R u85 Z1109 85),(R u101 Z1996 101),(R u57 Z2955 57)⟩,⟨⟨(R u65 Z450 65),Z4085,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1352,(R u108 Z2273 108),Z3319⟩,⟨⟨Z678,Z4153,Z678,Z678⟩,(R u94 Z1551 94),Z2563,Z3668⟩,⟨Z923,Z1761,(R Z2777 u56 56),Z3924⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4034,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1169 85),Z2056,(R u121 Z3036 121)⟩,⟨⟨Z505,(R Z4104 u36 36),Z505,Z505⟩,Z1422,Z2365,Z3437⟩,⟨Z775,Z1584,Z2616,Z3776⟩,⟨Z959,Z1817,Z2839,Z3943⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4051,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1219,(R Z2168 u122 122),(R u121 Z3143 121)⟩,⟨⟨Z546,(R (R Z4120 u42 42) u56 56),Z546,Z546⟩,Z1440,Z2389,Z3517⟩,⟨Z793,(R (R Z1627 u28 28) u30 30),Z2674,Z3859⟩,⟨Z999,(R u101 Z1891 101),(R Z2907 u128 128),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3987,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1068 85),(R u101 Z1939 101),(R u121 Z2939 121)⟩,⟨⟨Z402,Z4072,Z402,Z402⟩,(R (R Z1310 u28 28) u30 30),(R u108 Z2259 108),(R u64 Z3268 64)⟩,⟨⟨Z618,Z4140,Z618,Z618⟩,(R u94 Z1538 94),(R Z2457 u44 44),Z3615⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1734 u36 36) u42 42),Z2697,(R Z3906 u36 36)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4021,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1130 21),(R u101 Z2000 101),(R u57 Z3002 57)⟩,⟨⟨Z462,Z4089,Z462,Z462⟩,(R Z1365 u28 28),(R u101 Z2310 101),Z3327⟩,⟨⟨(R u94 Z700 94),Z4158,(R u94 Z700 94),(R u94 Z700 94)⟩,Z1558,Z2574,Z3716⟩,⟨Z928,Z1785,Z2793,(R Z3928 u36 36)⟩⟩,⟨⟨⟨Z155,(R Z4038 u36 36),Z155,Z155⟩,Z1182,(R u57 Z2076 57),(R u121 Z3040 121)⟩,⟨⟨Z516,(R Z4108 u36 36),Z516,Z516⟩,Z1426,Z2370,Z3458⟩,⟨Z780,Z1588,Z2639,Z3789⟩,⟨Z970,(R u108 Z1855 108),Z2849,Z3947⟩⟩,⟨⟨⟨Z288,Z4055,Z288,Z288⟩,Z1226,(R Z2192 u44 44),Z3158⟩,⟨⟨Z556,Z4124,Z556,Z556⟩,Z1445,Z2411,Z3525⟩,⟨Z806,Z1638,Z2678,Z3863⟩,⟨(R Z1015 u28 28),(R u101 Z1896 101),(R Z2911 u128 128),Z3966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3971,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1036,(R u37 Z1906 37),(R u57 Z2921 57)⟩,⟨⟨Z331,(R Z4061 u56 56),Z331,Z331⟩,(R u57 Z1242 57),(R u108 Z2203 108),Z3211⟩,⟨⟨Z565,(R Z4129 u56 56),Z565,Z565⟩,(R u94 (R u85 Z1481 85) 94),Z2418,Z3568⟩,⟨Z818,(R Z1657 u128 128),Z2683,Z3874⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3999,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1083 21),(R u37 Z1969 37),(R u121 Z2944 121)⟩,⟨⟨(R u1 Z408 1),Z4078,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u94 Z1319 94),(R u108 Z2264 108),(R u64 Z3277 64)⟩,⟨⟨Z647,Z4145,Z647,Z647⟩,(R u94 Z1544 94),(R Z2485 u128 128),Z3635⟩,⟨Z898,Z1753,(R u101 (R u85 Z2736 85) 101),Z3915⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4026,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1145 21),Z2042,(R u57 Z3013 57)⟩,⟨⟨(R Z481 u42 42),Z4097,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1388,Z2329,Z3351⟩,⟨⟨Z746,(R Z4163 u56 56),Z746,Z746⟩,Z1570,(R Z2591 u122 122),Z3756⟩,⟨Z936,Z1800,Z2803,Z3933⟩⟩,⟨⟨⟨Z177,Z4043,Z177,Z177⟩,(R Z1205 u56 56),(R u121 Z2100 121),(R (R Z3100 u122 122) u128 128)⟩,⟨⟨Z522,(R Z4113 u36 36),Z522,Z522⟩,Z1432,Z2375,Z3495⟩,⟨Z786,Z1596,Z2645,Z3820⟩,⟨Z982,Z1867,Z2858,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3976,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1040,(R u37 Z1915 37),(R u57 Z2927 57)⟩,⟨⟨Z346,Z4065,Z346,Z346⟩,(R u121 Z1265 121),(R u108 Z2252 108),(R Z3259 u128 128)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4133,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u85 Z1490 85),Z2427,Z3574⟩,⟨Z822,(R u37 (R u1 Z1677 1) 37),Z2687,Z3886⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4009 u56 56),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1106 85),(R u101 Z1986 101),(R u57 Z2950 57)⟩,⟨⟨(R u65 Z443 65),(R Z4082 u42 42),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u94 Z1331 94),(R u108 Z2269 108),(R u64 (R Z3288 u56 56) 64)⟩,⟨⟨(R Z668 u69 69),(R Z4150 u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,(R u94 Z1548 94),(R Z2537 u81 81),Z3651⟩,⟨Z904,Z1757,Z2753,Z3920⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4031,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1166 85),Z2049,(R u121 Z3027 121)⟩,⟨⟨Z501,Z4101,Z501,Z501⟩,Z1392,Z2358,Z3432⟩,⟨⟨Z759,Z4167,Z759,Z759⟩,Z1580,Z2604,Z3763⟩,⟨Z946,Z1813,(R Z2830 u56 56),Z3938⟩⟩,⟨⟨⟨Z186,Z4048,Z186,Z186⟩,Z1216,(R u108 Z2144 108),(R u121 Z3132 121)⟩,⟨⟨Z532,(R Z4117 u42 42),Z532,Z532⟩,Z1436,Z2383,Z3512⟩,⟨Z790,Z1600,Z2651,Z3841⟩,⟨Z989,(R u37 (R Z1888 u5 5) 37),Z2892,(R Z3957 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3980,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1062 85),(R u101 Z1936 101),(R u121 Z2936 121)⟩,⟨⟨Z353,Z4069,Z353,Z353⟩,(R Z1282 u81 81),(R u108 Z2256 108),Z3263⟩,⟨⟨(R u108 Z607 108),(R Z4137 u56 56),(R u108 Z607 108),(R u108 Z607 108)⟩,(R u94 Z1533 94),Z2434,Z3608⟩,⟨Z826,(R u101 (R u65 Z1703 65) 101),Z2691,Z3896⟩⟩,⟨⟨⟨Z88,Z4017,Z88,Z88⟩,(R u94 (R u85 Z1111 85) 94),(R u101 Z1997 101),Z2999⟩,⟨⟨Z455,Z4086,Z455,Z455⟩,(R Z1362 u28 28),(R u108 Z2274 108),Z3321⟩,⟨⟨(R Z694 u30 30),(R Z4155 u56 56),(R Z694 u30 30),(R Z694 u30 30)⟩,(R u94 Z1552 94),Z2565,Z3670⟩,⟨Z924,Z1763,Z2790,Z3925⟩⟩,⟨⟨⟨Z141,Z4035,Z141,Z141⟩,(R u85 Z1170 85),Z2057,(R u121 Z3037 121)⟩,⟨⟨Z506,(R Z4105 u36 36),Z506,Z506⟩,Z1423,Z2366,Z3439⟩,⟨Z776,Z1585,Z2618,Z3780⟩,⟨Z967,(R u108 Z1846 108),Z2840,Z3944⟩⟩,⟨⟨⟨Z284,Z4052,Z284,Z284⟩,Z1221,Z2170,(R u121 Z3144 121)⟩,⟨⟨Z550,(R Z4121 u42 42),Z550,Z550⟩,Z1441,Z2392,Z3519⟩,⟨Z795,(R u94 Z1633 94),Z2675,Z3860⟩,⟨(R Z1011 u28 28),(R u101 Z1892 101),Z2908,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3990,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1941 101),(R u121 Z2940 121)⟩,⟨⟨Z403,Z4074,Z403,Z403⟩,(R (R Z1311 u28 28) u30 30),(R u108 Z2260 108),(R u64 Z3270 64)⟩,⟨⟨Z619,Z4141,Z619,Z619⟩,(R u94 Z1539 94),(R u108 Z2468 108),Z3616⟩,⟨Z883,Z1749,(R u37 (R u21 Z2710 21) 37),(R Z3907 u42 42)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4022 u36 36),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1133 21),Z2009,(R u57 Z3003 57)⟩,⟨⟨Z470,Z4090,Z470,Z470⟩,(R Z1366 u28 28),(R u101 Z2313 101),Z3328⟩,⟨⟨(R u94 Z709 94),Z4159,(R u94 Z709 94),(R u94 Z709 94)⟩,Z1559,Z2580,Z3718⟩,⟨Z929,(R Z1788 u36 36),Z2794,(R Z3929 u42 42)⟩⟩,⟨⟨⟨Z158,(R Z4039 u42 42),Z158,Z158⟩,Z1187,(R u57 Z2080 57),Z3050⟩,⟨⟨Z518,(R Z4109 u36 36),Z518,Z518⟩,Z1427,Z2371,Z3462⟩,⟨Z781,Z1589,Z2641,Z3792⟩,⟨Z971,(R u108 Z1858 108),Z2850,Z3948⟩⟩,⟨⟨⟨Z291,Z4056,Z291,Z291⟩,Z1227,(R Z2193 u44 44),(R Z3183 u30 30)⟩,⟨⟨Z560,Z4125,Z560,Z560⟩,Z1447,Z2412,Z3546⟩,⟨Z809,(R u94 Z1643 94),Z2679,Z3864⟩,⟨Z1017,(R u101 Z1898 101),(R u57 Z2914 57),Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3972,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1037,(R u37 Z1910 37),(R u57 Z2922 57)⟩,⟨⟨Z333,Z4062,Z333,Z333⟩,(R u57 Z1245 57),Z2222,Z3231⟩,⟨⟨(R Z586 u28 28),Z4130,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u94 (R u85 Z1482 85) 94),Z2420,Z3569⟩,⟨Z819,Z1659,Z2684,Z3875⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4001,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1086 21),(R u37 Z1970 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u1 Z415 1),(R Z4079 u36 36),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u94 Z1325 94),(R u108 Z2265 108),(R u64 Z3280 64)⟩,⟨⟨Z648,Z4146,Z648,Z648⟩,(R u94 Z1545 94),Z2488,Z3639⟩,⟨Z899,Z1754,(R u101 (R u85 Z2742 85) 101),Z3916⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4027,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1156 85),Z2043,(R u57 Z3014 57)⟩,⟨⟨Z488,Z4098,Z488,Z488⟩,Z1389,Z2343,Z3375⟩,⟨⟨Z747,(R Z4164 u56 56),Z747,Z747⟩,Z1571,(R Z2592 u122 122),Z3758⟩,⟨Z941,Z1801,Z2804,Z3935⟩⟩,⟨⟨⟨Z180,Z4045,Z180,Z180⟩,Z1213,(R u121 Z2102 121),(R u57 Z3118 57)⟩,⟨⟨Z524,(R Z4114 u42 42),Z524,Z524⟩,Z1433,Z2377,Z3505⟩,⟨Z787,Z1597,Z2646,Z3821⟩,⟨(R Z983 u81 81),(R u37 Z1873 37),Z2886,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3977 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1041,(R u101 Z1933 101),(R u57 Z2928 57)⟩,⟨⟨(R Z348 u69 69),Z4066,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u121 Z1271 121),(R u108 Z2253 108),(R Z3260 u128 128)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4134,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u94 Z1527 94),Z2428,Z3577⟩,⟨Z823,(R u37 (R u1 Z1678 1) 37),Z2688,Z3888⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4011,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u94 (R u85 Z1107 85) 94),(R u101 Z1987 101),(R u57 Z2951 57)⟩,⟨⟨(R u65 Z447 65),Z4083,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1338 u122 122),(R u108 Z2271 108),Z3317⟩,⟨⟨(R Z669 u69 69),Z4151,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u94 Z1549 94),Z2541,Z3661⟩,⟨Z906,Z1758,Z2770,Z3922⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4032,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1167 85),Z2051,(R u121 Z3028 121)⟩,⟨⟨Z503,Z4102,Z503,Z503⟩,Z1393,Z2361,Z3433⟩,⟨Z771,Z1582,Z2610,Z3764⟩,⟨Z954,Z1814,Z2837,Z3939⟩⟩,⟨⟨⟨Z189,Z4049,Z189,Z189⟩,Z1217,(R u108 Z2147 108),(R u121 Z3137 121)⟩,⟨⟨Z541,(R Z4118 u42 42),Z541,Z541⟩,Z1437,Z2387,Z3514⟩,⟨Z791,Z1606,Z2656,Z3854⟩,⟨Z992,(R u101 Z1889 101),Z2897,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3983,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1064 85),(R u101 Z1937 101),(R u121 Z2937 121)⟩,⟨⟨Z359,Z4070,Z359,Z359⟩,Z1288,(R u108 Z2257 108),(R u64 Z3265 64)⟩,⟨⟨(R u108 Z610 108),Z4138,(R u108 Z610 108),(R u108 Z610 108)⟩,(R u94 Z1536 94),Z2435,Z3611⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1704 65) 101),Z2692,Z3897⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4018,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1112 85),(R u101 Z1998 101),(R u57 Z3000 57)⟩,⟨⟨Z459,Z4087,Z459,Z459⟩,(R Z1363 u28 28),Z2276,Z3322⟩,⟨⟨(R Z695 u30 30),Z4156,(R Z695 u30 30),(R Z695 u30 30)⟩,Z1553,Z2566,Z3689⟩,⟨Z925,Z1765,Z2791,Z3926⟩⟩,⟨⟨⟨Z146,Z4036,Z146,Z146⟩,(R u85 Z1171 85),Z2059,(R u121 Z3038 121)⟩,⟨⟨Z512,(R Z4106 u36 36),Z512,Z512⟩,Z1424,Z2367,Z3445⟩,⟨Z777,Z1586,Z2630,Z3783⟩,⟨Z968,(R u108 Z1849 108),Z2841,Z3945⟩⟩,⟨⟨⟨Z286,(R Z4053 u36 36),Z286,Z286⟩,Z1222,Z2181,(R u121 Z3150 121)⟩,⟨⟨Z554,(R Z4122 u42 42),Z554,Z554⟩,Z1443,Z2395,Z3521⟩,⟨Z796,(R u94 Z1634 94),Z2676,Z3861⟩,⟨(R Z1013 u28 28),(R u101 Z1894 101),(R Z2909 u128 128),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z3993 u36 36),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1076,Z1957,(R u121 Z2941 121)⟩,⟨⟨Z404,(R Z4075 u56 56),Z404,Z404⟩,(R Z1312 u28 28),(R u108 Z2261 108),(R u64 Z3271 64)⟩,⟨⟨Z621,Z4142,Z621,Z621⟩,(R u94 Z1540 94),Z2470,Z3619⟩,⟨Z894,Z1750,(R u37 (R u21 Z2716 21) 37),Z3908⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4023 u42 42),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1140 21),Z2011,(R u57 Z3010 57)⟩,⟨⟨Z471,Z4092,Z471,Z471⟩,Z1369,(R u101 Z2317 101),Z3337⟩,⟨⟨(R u94 Z714 94),Z4160,(R u94 Z714 94),(R u94 Z714 94)⟩,Z1563,Z2586,Z3721⟩,⟨(R Z930 u81 81),Z1797,Z2795,Z3930⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4040,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1188,(R u57 Z2083 57),Z3052⟩,⟨⟨Z519,(R (R Z4110 u36 36) u56 56),Z519,Z519⟩,Z1428,Z2372,Z3465⟩,⟨Z782,Z1591,Z2642,Z3810⟩,⟨Z972,(R u108 Z1859 108),Z2851,(R Z3949 u36 36)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4057,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1228,(R Z2194 u44 44),(R u94 Z3193 94)⟩,⟨⟨Z561,Z4126,Z561,Z561⟩,(R u21 Z1461 21),Z2414,Z3563⟩,⟨Z811,(R u94 Z1644 94),Z2680,Z3866⟩,⟨Z1020,(R u101 Z1901 101),(R u57 Z2916 57),Z3968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3973,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1038,(R u37 Z1911 37),(R u57 Z2924 57)⟩,⟨⟨Z334,Z4063,Z334,Z334⟩,(R u57 Z1248 57),(R u108 Z2250 108),Z3237⟩,⟨⟨(R Z587 u44 44),Z4131,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u85 Z1484 85),Z2424,Z3570⟩,⟨Z820,(R u37 (R u1 Z1666 1) 37),Z2685,Z3879⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4003,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1103 85),(R u37 Z1971 37),(R u57 Z2947 57)⟩,⟨⟨(R u65 Z434 65),(R Z4080 u36 36),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u94 Z1326 94),(R u108 Z2266 108),(R u64 Z3283 64)⟩,⟨⟨Z660,Z4147,Z660,Z660⟩,(R u94 Z1546 94),(R u57 Z2490 57),Z3641⟩,⟨Z901,Z1755,(R u101 (R u85 Z2745 85) 101),Z3918⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4029,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1157 85),Z2045,(R u57 Z3015 57)⟩,⟨⟨Z492,Z4099,Z492,Z492⟩,Z1390,Z2345,Z3388⟩,⟨⟨Z749,Z4165,Z749,Z749⟩,Z1572,(R Z2593 u122 122),Z3759⟩,⟨Z944,Z1808,Z2806,(R Z3936 u56 56)⟩⟩,⟨⟨⟨Z181,(R Z4046 u56 56),Z181,Z181⟩,Z1214,(R u121 Z2109 121),(R u57 Z3124 57)⟩,⟨⟨Z528,(R Z4115 u42 42),Z528,Z528⟩,Z1434,Z2379,Z3508⟩,⟨Z788,Z1598,Z2647,Z3830⟩,⟨(R Z985 u81 81),(R u37 Z1875 37),Z2888,Z3954⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3978,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1934 101),(R u57 Z2929 57)⟩,⟨⟨(R Z349 u69 69),(R Z4067 u36 36),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1274 121),(R u108 Z2254 108),(R Z3261 u128 128)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4135,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u94 Z1529 94),Z2429,Z3578⟩,⟨Z824,(R u101 (R u65 Z1692 65) 101),Z2689,Z3891⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4013,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1108 85),(R u101 Z1995 101),(R u57 Z2953 57)⟩,⟨⟨(R u65 Z449 65),Z4084,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1341,(R u108 Z2272 108),Z3318⟩,⟨⟨Z671,Z4152,Z671,Z671⟩,(R u94 Z1550 94),Z2562,Z3665⟩,⟨Z922,Z1760,Z2771,Z3923⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4033,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1168 85),Z2054,(R u121 Z3029 121)⟩,⟨⟨Z504,(R (R Z4103 u36 36) u42 42),Z504,Z504⟩,Z1421,Z2362,Z3436⟩,⟨Z773,Z1583,Z2615,Z3775⟩,⟨Z956,Z1815,Z2838,Z3940⟩⟩,⟨⟨⟨Z247,Z4050,Z247,Z247⟩,Z1218,(R u108 Z2154 108),(R u121 Z3138 121)⟩,⟨⟨Z544,(R Z4119 u42 42),Z544,Z544⟩,Z1438,Z2388,Z3515⟩,⟨Z792,(R u64 Z1615 64),Z2662,Z3858⟩,⟨Z995,(R u101 Z1890 101),(R Z2906 u128 128),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3985,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1066 85),(R u101 Z1938 101),(R u121 Z2938 121)⟩,⟨⟨Z400,Z4071,Z400,Z400⟩,(R (R Z1309 u28 28) u30 30),(R u108 Z2258 108),(R u64 Z3267 64)⟩,⟨⟨(R u108 Z611 108),Z4139,(R u108 Z611 108),(R u108 Z611 108)⟩,(R u94 Z1537 94),(R u64 Z2445 64),Z3614⟩,⟨(R u21 (R u1 Z842 1) 21),Z1712,Z2693,Z3905⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4019,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1129,(R u101 Z1999 101),(R u57 Z3001 57)⟩,⟨⟨Z460,Z4088,Z460,Z460⟩,(R Z1364 u28 28),(R u101 Z2304 101),Z3325⟩,⟨⟨(R Z697 u30 30),Z4157,(R Z697 u30 30),(R Z697 u30 30)⟩,Z1554,Z2567,Z3691⟩,⟨Z927,Z1782,Z2792,Z3927⟩⟩,⟨⟨⟨Z149,Z4037,Z149,Z149⟩,Z1180,Z2064,(R u121 Z3039 121)⟩,⟨⟨Z515,(R Z4107 u36 36),Z515,Z515⟩,Z1425,Z2369,Z3456⟩,⟨Z778,Z1587,Z2636,Z3784⟩,⟨Z969,(R u108 Z1853 108),Z2842,Z3946⟩⟩,⟨⟨⟨Z287,(R Z4054 u42 42),Z287,Z287⟩,Z1223,(R Z2191 u44 44),Z3155⟩,⟨⟨Z555,(R Z4123 u42 42),Z555,Z555⟩,Z1444,Z2401,Z3524⟩,⟨Z805,(R u94 Z1635 94),Z2677,Z3862⟩,⟨(R Z1014 u28 28),(R u101 Z1895 101),(R Z2910 u128 128),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z3995 u42 42),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1077 21),Z1958,(R u121 Z2942 121)⟩,⟨⟨Z405,Z4076,Z405,Z405⟩,(R (R Z1314 u28 28) u30 30),(R u108 Z2262 108),(R u64 Z3274 64)⟩,⟨⟨(R Z644 u5 5),Z4143,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u94 Z1541 94),(R u108 Z2474 108),Z3620⟩,⟨Z896,Z1751,(R u37 (R u21 Z2719 21) 37),Z3909⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4024,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1142 21),Z2026,(R u57 Z3011 57)⟩,⟨⟨Z473,(R Z4095 u56 56),Z473,Z473⟩,Z1372,(R u101 Z2320 101),Z3339⟩,⟨⟨Z719,Z4161,Z719,Z719⟩,Z1565,(R Z2588 u122 122),Z3722⟩,⟨(R Z932 u81 81),Z1798,Z2796,Z3931⟩⟩,⟨⟨⟨Z174,Z4041,Z174,Z174⟩,Z1193,(R u121 Z2093 121),(R (R Z3076 u28 28) u44 44)⟩,⟨⟨Z520,(R Z4111 u36 36),Z520,Z520⟩,Z1429,Z2373,Z3467⟩,⟨Z783,Z1592,Z2643,Z3811⟩,⟨Z979,(R u108 Z1861 108),Z2855,(R Z3950 u42 42)⟩⟩,⟨⟨⟨Z300,Z4058,Z300,Z300⟩,Z1235,(R Z2195 u44 44),(R u94 Z3204 94)⟩,⟨⟨Z562,Z4127,Z562,Z562⟩,(R u94 (R u85 Z1475 85) 94),Z2416,Z3564⟩,⟨Z813,(R u94 Z1646 94),Z2681,Z3867⟩,⟨Z1023,(R u101 (R Z1904 u69 69) 101),(R u57 Z2917 57),(R Z3969 u36 36)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
