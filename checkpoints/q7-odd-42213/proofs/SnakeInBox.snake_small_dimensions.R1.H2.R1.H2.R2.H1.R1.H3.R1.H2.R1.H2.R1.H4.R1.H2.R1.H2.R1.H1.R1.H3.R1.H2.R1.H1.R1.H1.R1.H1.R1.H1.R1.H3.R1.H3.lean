import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s798714 : Store4 := (node (node (node (node (node (lf 1204359) (lf 140202833862863) (lf 1204359) (lf 1204359)) (node (lf 51129505521685) (lf 207816154374202) (lf 51129505521685) (lf 51129505521685)) (node (lf 106114751783081) (lf 3490145) (lf 106114751783081) (lf 106114751783081)) (node (lf 11806492703664705601568) (lf 131956831289446) (lf 11806492703664705601568) (lf 11806492703664705601568))) (node (node (lf 95118293082253) (lf 9445746397716005126304) (lf 95118293082253) (lf 95118293082253)) (node (lf 53328528793617) (lf 8657969217) (lf 53328528793617) (lf 53328528793617)) (node (lf 1396149973036711958) (lf 3473785) (lf 1396149973036711958) (lf 1396149973036711958)) (lf 8560262142083443769480)) (node (node (lf 1237015) (lf 860201) (lf 1237015) (lf 1237015)) (node (lf 1368103) (lf 3375385) (lf 1368103) (lf 1368103)) (node (lf 4362575901) (lf 126454307012636) (lf 4362575901) (lf 4362575901)) (lf 132506252353743)) (node (node (lf 7969822190145161576596) (lf 132507192058031) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12684992653) (lf 3375433) (lf 12684992653) (lf 12684992653)) (node (lf 106115691405471) (lf 123157516910646) (lf 106115691405471) (lf 106115691405471)) (lf 14967087323))) (node (node (node (lf 13221568645) (lf 140202699514015) (lf 13221568645) (lf 13221568645)) (node (lf 8117288054694580748428) (lf 14093889002893577404478) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 132503030833321) (lf 3539301) (lf 132503030833321) (lf 132503030833321)) (lf 141300197728433)) (node (node (lf 918828891648401540) (lf 23891607588) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 88521357631641) (lf 17249067201) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115288719529) (lf 3277179) (lf 106115288719529) (lf 106115288719529)) (lf 14027432133)) (node (node (lf 100615582834835) (lf 132506789404873) (lf 100615582834835) (lf 100615582834835)) (node (lf 100616656707719) (lf 3522857) (lf 100616656707719) (lf 100616656707719)) (node (lf 12685107357) (lf 126454441230366) (lf 12685107357) (lf 12685107357)) (lf 123709085524113)) (node (node (lf 1269787) (lf 132507192107217) (lf 1269787) (lf 1269787)) (node (lf 7449485359) (lf 3391829) (lf 7449485359) (lf 7449485359)) (node (lf 140200686117047) (lf 1572928) (lf 140200686117047) (lf 140200686117047)) (lf 6510321693))) (node (node (node (lf 1188972293469110281) (lf 53332690051105) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 86441664369572614550798358) (lf 140754602934462) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4093943829) (lf 3285391) (lf 4093943829) (lf 4093943829)) (lf 9445602264933327044768)) (node (node (lf 113811198828687) (lf 196819964190758) (lf 113811198828687) (lf 113811198828687)) (node (lf 123708011454623) (lf 17248821441) (lf 123708011454623) (lf 123708011454623)) (node (lf 105565532897448) (lf 3359103) (lf 105565532897448) (lf 105565532897448)) (lf 15906480325)) (node (node (lf 711652314142883974) (lf 200118633340972) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8560118009301034123428) (lf 3506485) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12684992669) (lf 109962437656616) (lf 12684992669) (lf 12684992669)) (lf 2785300)) (node (node (lf 120407060603027) (lf 9445818464106941382832) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819243183) (lf 3359063) (lf 12819243183) (lf 12819243183)) (node (lf 140200551866551) (lf 1966192) (lf 140200551866551) (lf 140200551866551)) (lf 1008927827197264028))) (node (node (node (lf 110511187435657) (lf 123709890896033) (lf 110511187435657) (lf 110511187435657)) (node (lf 1318945) (lf 8658083953) (lf 1318945) (lf 1318945)) (node (lf 1499191) (lf 3375481) (lf 1499191) (lf 1499191)) (lf 1646665)) (node (node (lf 1220629) (lf 7047274569) (lf 1220629) (lf 1220629)) (node (lf 106113677861009) (lf 3547567) (lf 106113677861009) (lf 106113677861009)) (node (lf 104466222637210) (lf 126454038577176) (lf 104466222637210) (lf 104466222637210)) (lf 1712209)) (node (node (lf 101715094462613) (lf 1957999) (lf 101715094462613) (lf 101715094462613)) (node (lf 3288703013) (lf 3522871) (lf 3288703013) (lf 3288703013)) (node (lf 35738356211743) (lf 139649252048936) (lf 35738356211743) (lf 35738356211743)) (lf 2801686)) (node (node (lf 981886983952629915) (lf 25233981544) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 62126769446957) (lf 3178845) (lf 62126769446957) (lf 62126769446957)) (node (lf 140200551768223) (lf 139651399532616) (lf 140200551768223) (lf 140200551768223)) (lf 69825498701855)))) (node (node (node (node (lf 9798992004) (lf 123710025097375) (lf 9798992004) (lf 9798992004)) (node (lf 51131384569877) (lf 140753327849660) (lf 51131384569877) (lf 51131384569877)) (node (lf 132503030849705) (lf 3514795) (lf 132503030849705) (lf 132503030849705)) (node (lf 11806492703664705503264) (lf 139653412798566) (lf 11806492703664705503264) (lf 11806492703664705503264))) (node (node (lf 112710479126669) (lf 9445746397715736690848) (lf 112710479126669) (lf 112710479126669)) (node (lf 53330676293663) (lf 8657838145) (lf 53330676293663) (lf 53330676293663)) (node (lf 855785096552431766) (lf 3506553) (lf 855785096552431766) (lf 855785096552431766)) (lf 8560262142083443753096)) (node (node (lf 2080579607) (lf 7584161865) (lf 2080579607) (lf 2080579607)) (node (lf 30239724216359) (lf 3522841) (lf 30239724216359) (lf 30239724216359)) (node (lf 4094009373) (lf 100066161770526) (lf 4094009373) (lf 4094009373)) (lf 132505178579145)) (node (node (lf 7969822186296669536392) (lf 140203907735759) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 15906218125) (lf 3457353) (lf 15906218125) (lf 15906218125)) (node (lf 140200686117051) (lf 126456051843126) (lf 140200686117051) (lf 140200686117051)) (lf 14832853147))) (node (node (node (lf 13221666949) (lf 1843297) (lf 13221666949) (lf 13221666949)) (node (lf 8117414157133615939732) (lf 140203773386943) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 132504104607917) (lf 3359079) (lf 132504104607917) (lf 132504104607917)) (lf 9445602264933595545776)) (node (node (lf 1171471) (lf 23891640356) (lf 1171471) (lf 1171471)) (node (lf 106113677910173) (lf 141304358904001) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115288719513) (lf 3309947) (lf 106115288719513) (lf 106115288719513)) (lf 14832771277)) (node (node (lf 87421443301511) (lf 132506789404841) (lf 87421443301511) (lf 87421443301511)) (node (lf 127005875314855) (lf 3260715) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115557073053) (lf 131951999451166) (lf 106115557073053) (lf 106115557073053)) (lf 132506252353681)) (node (node (lf 87421711769747) (lf 9445818464107210014928) (lf 87421711769747) (lf 87421711769747)) (node (lf 3154436111) (lf 3473749) (lf 3154436111) (lf 3154436111)) (node (lf 106115691307167) (lf 1638472) (lf 106115691307167) (lf 106115691307167)) (lf 191321466445852))) (node (node (node (lf 110511187370119) (lf 12987084341976450596896) (lf 110511187370119) (lf 110511187370119)) (node (lf 88521357615255) (lf 1153061708313116862) (lf 88521357615255) (lf 88521357615255)) (node (lf 169328817618980) (lf 3482023) (lf 169328817618980) (lf 169328817618980)) (lf 9445602263833815416992)) (node (node (lf 82209907429036952849072140) (lf 130857454854310) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 106113677893785) (lf 141303419248833) (lf 106113677893785) (lf 106113677893785)) (node (lf 1531963) (lf 3383707) (lf 1531963) (lf 1531963)) (lf 15906611405)) (node (node (lf 819742003734659206) (lf 16175177933) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8560118009301034123400) (lf 3522869) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1564735) (lf 123156577386536) (lf 1564735) (lf 1564735)) (lf 22817767444)) (node (node (lf 120409073885339) (lf 9445818463007429755056) (lf 120409073885339) (lf 120409073885339)) (node (lf 16040468655) (lf 3408215) (lf 16040468655) (lf 16040468655)) (node (lf 140200551866527) (lf 2080894) (lf 140200551866527) (lf 140200551866527)) (lf 1826911))) (node (node (node (lf 110512261243017) (lf 9445746397716005191888) (lf 110512261243017) (lf 110512261243017)) (node (lf 35736342749209) (lf 8658083937) (lf 35736342749209) (lf 35736342749209)) (node (lf 34638307680279) (lf 3408249) (lf 34638307680279) (lf 34638307680279)) (lf 180326886932553)) (node (node (lf 1946361877) (lf 7047274537) (lf 1946361877) (lf 1946361877)) (node (lf 123708011454617) (lf 3383707) (lf 123708011454617) (lf 123708011454617)) (node (lf 1548349) (lf 131951596797976) (lf 1548349) (lf 1548349)) (lf 62127843385361)) (node (node (lf 119309428007061) (lf 69826572574823) (lf 119309428007061) (lf 119309428007061)) (node (lf 4094042157) (lf 3440961) (lf 4094042157) (lf 4094042157)) (node (lf 69823350956087) (lf 105565330604086) (lf 69823350956087) (lf 69823350956087)) (lf 22952001558)) (node (node (lf 981886983818403986) (lf 25233981544) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35737416572945) (lf 3277149) (lf 35737416572945) (lf 35737416572945)) (node (lf 7084410014100092207262) (lf 126458870415456) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 8523603999)))) (node (node (node (node (lf 9463472261) (lf 140202833862815) (lf 9463472261) (lf 9463472261)) (node (lf 121506572230805) (lf 70927023824991) (lf 121506572230805) (lf 121506572230805)) (node (lf 132504104607919) (lf 3391845) (lf 132504104607919) (lf 132504104607919)) (node (lf 11806492703664571285536) (lf 139654083887216) (lf 11806492703664571285536) (lf 11806492703664571285536))) (node (node (lf 95118293049477) (lf 9445746396616225063072) (lf 95118293049477) (lf 95118293049477)) (node (lf 35736342732817) (lf 17249067249) (lf 35736342732817) (lf 35736342732817)) (node (lf 104465954168998) (lf 3539321) (lf 104465954168998) (lf 104465954168998)) (lf 1794253)) (node (node (lf 3691192343) (lf 7584161833) (lf 3691192343) (lf 3691192343)) (node (lf 1324114368627277863) (lf 3522847) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 106115557187741) (lf 1294366) (lf 106115557187741) (lf 106115557187741)) (lf 132506252353741)) (node (node (lf 7969822190145161576584) (lf 140203907735727) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3288719399) (lf 3490121) (lf 3288719399) (lf 3288719399)) (node (lf 106115691372719) (lf 131953610063926) (lf 106115691372719) (lf 106115691372719)) (lf 14967070875))) (node (node (node (lf 1122313) (lf 53332690051153) (lf 1122313) (lf 1122313)) (node (lf 8117414157133615890572) (lf 140754603065566) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 132504104607913) (lf 3342701) (lf 132504104607913) (lf 132504104607913)) (lf 9445602264933595545760)) (node (node (lf 87420906365063) (lf 196819964199015) (lf 87420906365063) (lf 87420906365063)) (node (lf 106113677910169) (lf 17248952545) (lf 106113677910169) (lf 106113677910169)) (node (lf 101717107875993) (lf 3342715) (lf 101717107875993) (lf 101717107875993)) (lf 14027432077)) (node (node (lf 100615985504407) (lf 132506789159081) (lf 100615985504407) (lf 100615985504407)) (node (lf 1384489) (lf 3326251) (lf 1384489) (lf 1384489)) (node (lf 12953559213) (lf 139648580960286) (lf 12953559213) (lf 12953559213)) (lf 2785372)) (node (node (lf 102815008792731) (lf 9445818464107210014896) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228243471) (lf 3490133) (lf 4228243471) (lf 4228243471)) (node (lf 140200686117039) (lf 1835104) (lf 140200686117039) (lf 140200686117039)) (lf 15101305037))) (node (node (node (lf 92919001325701) (lf 123710025212121) (lf 92919001325701) (lf 92919001325701)) (node (lf 8191210140627843104918) (lf 140203706269886) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 169328817618964) (lf 3359091) (lf 169328817618964) (lf 169328817618964)) (lf 13423386756)) (node (node (lf 10403094675) (lf 1908841) (lf 10403094675) (lf 10403094675)) (node (lf 123705863938201) (lf 3350935) (lf 123705863938201) (lf 123705863938201)) (node (lf 12685107355) (lf 1179664) (lf 12685107355) (lf 12685107355)) (lf 14027448463)) (node (node (lf 1253401) (lf 16175177901) (lf 1253401) (lf 1253401)) (node (lf 163831125229612) (lf 3359031) (lf 163831125229612) (lf 163831125229612)) (node (lf 35738356244535) (lf 126455112319016) (lf 35738356244535) (lf 35738356244535)) (lf 2801758)) (node (node (lf 102815008776339) (lf 1007667) (lf 102815008776339) (lf 102815008776339)) (node (lf 16040583343) (lf 3473751) (lf 16040583343) (lf 16040583343)) (node (lf 140200551833775) (lf 123158724870216) (lf 140200551833775) (lf 140200551833775)) (lf 8523620447))) (node (node (node (lf 1155085) (lf 8302034753247350751392) (lf 1155085) (lf 1155085)) (node (lf 53328528793625) (lf 8658083905) (lf 53328528793625) (lf 53328528793625)) (node (lf 34638307581975) (lf 3424633) (lf 34638307581975) (lf 34638307581975)) (lf 180325276262408)) (node (node (lf 204821) (lf 925801) (lf 204821) (lf 204821)) (node (lf 335909) (lf 3260681) (lf 335909) (lf 335909)) (node (lf 4362575931) (lf 92369446043676) (lf 4362575931) (lf 4362575931)) (lf 62128917192721)) (node (node (lf 6789122479188201341064) (lf 1648386740367253550) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 7315267629) (lf 3522881) (lf 7315267629) (lf 7315267629)) (node (lf 34638307647519) (lf 1490998) (lf 34638307647519) (lf 34638307647519)) (lf 123709622395033)) (node (node (lf 981886983952621714) (lf 3080320) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 62126769446953) (lf 3293535) (lf 62126769446953) (lf 62126769446953)) (node (lf 1581121) (lf 131956428636256) (lf 1581121) (lf 1581121)) (lf 1576329145255452702)))) (node (node (node (node (lf 11074084997) (lf 140202699612319) (lf 11074084997) (lf 11074084997)) (node (lf 121508719730843) (lf 70927023595583) (lf 121508719730843) (lf 121508719730843)) (node (lf 106114751766697) (lf 3457381) (lf 106114751766697) (lf 106114751766697)) (lf 106115691421873)) (node (node (lf 112710479093893) (lf 23891640424) (lf 112710479093893) (lf 112710479093893)) (node (lf 53330676293661) (lf 17249067233) (lf 53330676293661) (lf 53330676293661)) (node (lf 104465954168982) (lf 3187075) (lf 104465954168982) (lf 104465954168982)) (lf 14631420108)) (node (node (lf 3691241495) (lf 7047028777) (lf 3691241495) (lf 3691241495)) (node (lf 100617059377319) (lf 3162407) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953559227) (lf 123155906297886) (lf 12953559227) (lf 12953559227)) (lf 132506252353737)) (node (node (lf 7969822190145161560200) (lf 62129722695729) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4228259887) (lf 3375445) (lf 4228259887) (lf 4228259887)) (node (lf 106115691372703) (lf 139650191573046) (lf 106115691372703) (lf 106115691372703)) (lf 1810525))) (node (node (node (lf 40134926016521) (lf 70925010329693) (lf 40134926016521) (lf 40134926016521)) (node (lf 1302559) (lf 140754603065534) (lf 1302559) (lf 1302559)) (node (lf 450611) (lf 3260783) (lf 450611) (lf 450611)) (lf 9445602264933595480224)) (node (node (lf 113810124955783) (lf 196819561537574) (lf 113810124955783) (lf 113810124955783)) (node (lf 123705863954585) (lf 17248952513) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115288604825) (lf 3416479) (lf 106115288604825) (lf 106115288604825)) (lf 14832738501)) (node (node (lf 100615582834823) (lf 1941613) (lf 100615582834823) (lf 100615582834823)) (node (lf 10920940892388331913224) (lf 3359023) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 12953559197) (lf 1376296) (lf 12953559197) (lf 12953559197)) (lf 22817767444)) (node (node (lf 120407194837147) (lf 8892402629997261095088) (lf 120407194837147) (lf 120407194837147)) (node (lf 91277957943850287122137102) (lf 3539285) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 140200686117023) (lf 1884262) (lf 140200686117023) (lf 140200686117023)) (lf 15101304989))) (node (node (node (lf 110511187370117) (lf 123709890961617) (lf 110511187370117) (lf 110511187370117)) (node (lf 8191210140627843072142) (lf 2105473) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 169328146415636) (lf 3391859) (lf 169328146415636) (lf 169328146415636)) (lf 13691822212)) (node (node (lf 10403111059) (lf 860263) (lf 10403111059) (lf 10403111059)) (node (lf 123708011454621) (lf 3416479) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819325083) (lf 1245208) (lf 12819325083) (lf 12819325083)) (lf 14966972615)) (node (node (lf 1261025489527685140) (lf 131957301805228) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12483674284) (lf 3408183) (lf 12483674284) (lf 12483674284)) (node (lf 35738356211759) (lf 131952670539816) (lf 35738356211759) (lf 35738356211759)) (lf 22952001558)) (node (node (lf 981871590655615122) (lf 24831279154) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1450033) (lf 3539287) (lf 1450033) (lf 1450033)) (node (lf 140200551833759) (lf 126457259802696) (lf 140200551833759) (lf 140200551833759)) (lf 6510338079))) (node (node (node (lf 86321394720901) (lf 9445746397716005191840) (lf 86321394720901) (lf 86321394720901)) (node (lf 35736342749201) (lf 8657969249) (lf 35736342749201) (lf 35736342749201)) (node (lf 1396149973036711974) (lf 3449251) (lf 1396149973036711974) (lf 1396149973036711974)) (lf 180326886875144)) (node (node (lf 237589) (lf 860233) (lf 237589) (lf 237589)) (node (lf 11544076420) (lf 3522833) (lf 11544076420) (lf 11544076420)) (node (lf 4362575917) (lf 1277980) (lf 4362575917) (lf 4362575917)) (lf 123709085573321)) (node (node (lf 7969714099905612644488) (lf 140203907735783) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 15906250925) (lf 3547567) (lf 15906250925) (lf 15906250925)) (node (lf 106115691405495) (lf 109963377180726) (lf 106115691405495) (lf 106115691405495)) (lf 15034163400)) (node (node (lf 1286173) (lf 3080296) (lf 1286173) (lf 1286173)) (node (lf 62126769446929) (lf 3318163) (lf 62126769446929) (lf 62126769446929)) (node (lf 11806492703664705601584) (lf 139653010145376) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 140202833862875)))))
set_option maxRecDepth 65536 in
private def p798714 : Prog := (q (q (q (q (q (q (q (q (w 0x58e0b1816d01ad 0xbc2182c32f0609 0xccc16a43878666 0x75c1c382c085ab) (w 0x11c08781208583 0xcc619983308713 0x35a1c5c04703b1 0xb9a0b0c16102d6)) (q (w 0x7440b5c2f10666 0x9da1c6c1d505e3 0x35a15dc2bb062a 0x97c147431582f2) (w 0x48a1c8c169071f 0x5dc093439382ee 0xe5e19782e8872b 0x35a180c3030601))) (q (q (w 0x3ac08f4399820e 0x43c08b40eb81da 0x35415a82cc81db 0xbb418182d0822f) (w 0xb3611e833a856b 0xc720b8c17101ad 0xc6a168c2db063e 0x9f416dc1d1072e)) (q (w 0x37e06f80d685db 0x88a185c3330615 0x69a18ec0af040a 0x8940db81e1035e) (w 0x42413941b78446 0x53c0c941e184aa 0xae417b431f8166 0x84a0edc2d903b6)))) (q (q (q (w 0x7d40ea42138602 0xe6e087811e8603 0x5260a4815101ad 0xade15b82e90399) (w 0x73e0f4803f039d 0xb0a172c30305c9 0x52c0b042c38572 0xba605581930322)) (q (w 0xb62164c2b90591 0xae416942d98572 0xb4e18982e28573 0xa52171c01f0119) (w 0x5641cd417382e6 0xe7602081d88607 0x35a026c04d0729 0xa420a2c1450296))) (q (q (w 0x42c0b0414b840a 0xc1a1cac18d0326 0x42c06b43078626 0x6340c9815f02ca) (w 0xe7e1c383188627 0xa3a1d0c15f01ad 0x5d40b843a381e6 0x5d616f82dc82e3)) (q (w 0x87a16ec171024d 0x51c06b43a583e6 0xe8e1d183a7829a 0x60a162c2df0589) (w 0xe12168c27d05a2 0xa421d4c29d0542 0x6241d143ab862a 0x35616580d48313))))) (q (q (q (q (w 0x9da077c2cf01dd 0xca41404277862e 0xb3e19682808597 0x3ba140c32b0501) (w 0xcbc13b40ef8666 0xafe16f82be84ef 0xc3a163c327058d 0xc4415e42df8622)) (q (w 0x35618880d4857b 0x62217ec2ff05f9 0x1240014187830e 0x11c0904049809e) (w 0xb6c13f404f82b2 0x68216dc03f0313 0x9b20d0c1c7049a 0x5ea17fc24b04be))) (q (q (w 0x3d6146829101ea 0xd7a0bdc23d06c9 0x8f41c0430f847e 0x70410d4311846e) (w 0x32c11943178402 0x5b40c8423384be 0x6420c3c3a7030e 0x61c0c6419182ca)) (q (w 0xc9e01c81d0830f 0x63a08fc275023d 0x96c116427582de 0x2461628090845b) (w 0x47c07380e90511 0x9d2073c0e701ca 0x37412840e98556 0x97c152828c81bb)))) (q (q (q (w 0x9460bb8290823f 0xc8212dc25f0519 0xe441b74275860e 0xa261b8836906e6) (w 0xb161ad82af06c9 0xc861b882af06d1 0x37606e81170619 0xc8a14ac25f0529)) (q (w 0x98c146430d85ca 0xcae0b782908653 0xcb615581630521 0xaac0858163051d) (w 0x42c08280d68557 0x42408180d6820b 0x92c12f826f02e6 0x4260cd836a8207))) (q (q (w 0x9f2085c24b0465 0x8ce1cb81738636 0x6fe10181bf0445 0x61a125c1f303a9) (w 0x4140c8418782d2 0x9be1898147074e 0xd5a155c25f0555 0x5e4148432f847a)) (q (w 0xd5e02081d68667 0x63414980f30289 0x2ae17480ab02de 0x762079c1c704e5) (w 0xe7c13e4145808a 0xbb21adc14505d3 0xac410f4381807a 0xe7e03783448723)))))) (q (q (q (q (q (w 0xccc1a243a3867e 0x764180804706e6 0xad615a81148667 0xa4a1d6c03f039e) (w 0xdc40b683af84ca 0x5b614d829f06e6 0x4ec0a783ad067d 0xdc412a832c8763)) (q (w 0xa6c14f828306e6 0x45413e813b052e 0xbbc1cb82b90636 0x2f41a743b383a2) (w 0x64c11583b5825e 0x95c18d8105060a 0x5b4141827d049e 0x7e4109425781ae))) (q (q (w 0x9f40de83730646 0x95c14b83210552 0x7c01283350142 0x53c04683450006) (w 0x2cc037807100e6 0xecc01c803f067e 0x78c0f281a5021e 0x4bc1a7401f82fa)) (q (w 0xaec18c827c8143 0xcfc1c5839e834b 0xbb418c803f070e 0x5bc0a541bd84fa) (w 0xe2c142834506e6 0xa5c1c382bb03aa 0x1c4029805c83f3 0xd3c19f812f00de)))) (q (q (q (w 0x91c0068039007e 0xb9c0cd819d03a2 0x8840dc81f905c2 0x7741b581bd052e) (w 0xdb405d810f0722 0xd740f281e3003e 0x14e1c38144803f 0x1c61c3831904fd)) (q (w 0x14e0e8805305cd 0x7e619b81bd807a 0x37200fc35d003e 0x444115822904ce) (w 0x60407280db027a 0x56405183030306 0x74419f806f068a 0xb641cb8305039e))) (q (q (w 0x9f4192831b02ea 0x35416540db8546 0x55c0ad815501b2 0x29c0c08113030a) (w 0x43c15c81750282 0x93c11f8226814f 0xdac121810881b3 0x74206ec1b90392)) (q (w 0x1bc19f81cd0102 0xe1c0ec8047068a 0x9f418d8319072e 0x2941d140e58542) (w 0x72c110409f813e 0xcd40728371055a 0x78c0f28099013e 0x6040ac83448133))))) (q (q (q (q (w 0x74419f811100de 0xe5c182822905b6 0x9ec192831b02ea 0x3d204fc2a1047a) (w 0xa7419f837300e6 0xc640e8827d007e 0x13c16b82d5072e 0x7940878369068a)) (q (w 0x8fc1b5404f86ba 0xb6c052c1dd00e7 0x1bc057833f043e 0xab40de8337009e) (w 0xda404c809f06e2 0x13e1ae81e503c6 0xdb2037c1c706d5 0xda41ae80db009e))) (q (q (w 0x1cc084401f803e 0x8c414a836e8133 0x27e1b9837104ba 0x27c07c813f0309) (w 0x9dc16582df01aa 0x8440f9811b023a 0xc2c0e681d503b2 0xc640ba8397070e)) (q (w 0x55413e83250636 0xa8c0a9815702b6 0x5e40188096813f 0x9401380d7034e) (w 0x1ac09d8003011a 0xcfc0c0806d0152 0x8441b981f30082 0x7540ec81e703d2)))) (q (q (q (w 0xe5c1c381cd0602 0xc9418d831902ea 0xa8c176827d0072 0x9041144025813e) (w 0xdc408f836e804f 0xc02018c2450476 0x7c012409f85d2 0xbda012c36906ba)) (q (w 0xe2c0fb80470122 0x941a281590146 0x961b4835d00d2 0xdb2034c2a305d1) (w 0x2bc03b4025804a 0xb641c44091816a 0xbdc0ec40a382b2 0x2bc1a280470146))) (q (q (w 0x3561c583448147 0xbb41c682970749 0x77400b805f0072 0xb94006819c81b7) (w 0x9f401c832300be 0x91c1a740e585da 0x560068015033e 0x3d612182ad06e1)) (q (w 0xdc415e81bb0021 0x82c0f582ad05f6 0x3d402a82db0023 0x44e153837281f3) (w 0x20409d82e3067d 0xdc407e82d102fe 0xcd4089815b055a 0x67c08480f9001e))))))) (q (q (q (q (q (q (w 0xc940ba836b01ea 0xda413e832305ca 0x7040d340f586ba 0x90c07ec371038a) (w 0x3d411081b90336 0xc8c1cb82e5039a 0xdac176827d0636 0x88206dc1f301b6)) (q (w 0x3d614b82a101fa 0x3d4176803901b5 0x76402081d503e6 0xd7401283690146) (w 0xbf414040db803e 0x55408d81fd04ee 0x20c040818102b6 0xc6c0ba8397039a))) (q (q (w 0x3d4176827d064a 0xcfc10581d503e6 0x76406d800300d6 0x9405180d5011e) (w 0x2061ae801f06d2 0x89418b81c5034d 0xa841b98371014a 0x9f413f8297053a)) (q (w 0x28c04083870632 0x941ae8369003e 0xdbc06c81028103 0x8e41b98371069e) (w 0xd1414e82a1048e 0xc6c1c5827d04fe 0xbac1cb8387060e 0x85c1b581cd05ce)))) (q (q (q (w 0x20e0f381dd042a 0xc6c047c23f04fd 0xa4a051c1cd072e 0x69c09b82630402) (w 0xdac0e3831d00f2 0xdc40f781ed0146 0xa5c14e82a106e6 0x5ac0e640d583ce)) (q (w 0x36e1a280d98716 0x5cc07ac1e7056d 0x94040808301aa 0x9600f835d06d2) (w 0x16c11181b5012d 0x69c0c6820300b2 0x4d409b81ed0562 0xd4042807700f6))) (q (q (w 0xed40c640358176 0xbbc15c80ed0562 0x2ec0f3803f03a6 0xcfc03d8135026e) (w 0x6fc06d405983de 0x9fc14b824706d6 0x2ec03080a104fa 0x774051836a8103)) (q (w 0xdc0f381a70102 0x7341cb831b03da 0xd601a805903ce 0x3ac0ae80c301dd) (w 0x43412c8117069e 0x9cc13582cf01ee 0x6cc0d581330286 0x7c41a28079075a))))) (q (q (q (q (w 0xb6405980ad067e 0xb9c08782bb05de 0x9fc11a829b052e 0xc6c13e829f06e2) (w 0xdb40f381cd072e 0x4141d380e880b3 0xd140f9807502da 0xdc402c80d903aa)) (q (w 0xa5c14d829f06e6 0xc6c173838704fa 0xd41b681cd072e 0xc4050407583ce) (w 0x75402081f300ba 0x68a03cc01703b2 0x4ec0d5839500b6 0x2c08a807703e2))) (q (q (w 0x5c03c8039010a 0xdcc1b880a306d6 0xa5c14d829f046a 0x43c02c827d04fe) (w 0xb9c1c382ef0572 0xdb40e683970636 0xd403a800303ce 0x2cc0568076806b)) (q (w 0x16e186827e80b3 0x5c1b58247002a 0x1d6001805900be 0xd2013c0bd004d) (w 0xd6012835d003e 0x7540f982b10441 0x2e418c838703be 0x67c0dc800f066a)))) (q (q (q (w 0xb940cc82470336 0xaa4195400f8646 0x7541b9834503e6 0x7741b683010716) (w 0xc641c3800f06d6 0x7cc15480aa801f 0x7541b9833f068a 0xdb418081e90716)) (q (w 0x1de18c838703ba 0x6e41b882b30441 0x340cf819d0486 0x2ec02081f300ba) (w 0xe1c0ef81d903aa 0xdac19182e50632 0xcfc086831e80f3 0x1dc03c408186e2))) (q (q (w 0xe5c0e681d10072 0x3c1a7812f0636 0x16400b8066801f 0x73c19f40178006) (w 0x1de05d80b306da 0xc00b801506d5 0xe0308067006e 0xd1401f806b067d)) (q (w 0xe741c581d100ea 0xe1c001812f069e 0x3c19182e50632 0xd7400f803500ee) (w 0xc9c012831b072e 0x20200ac31b072e 0x4bc14b81e9053e 0x91c0378370802f)))))) (q (q (q (q (q (w 0xc097834f048a 0x7cc0ea82f505a6 0xe05d8225043e 0xc0f980390719) (w 0xe05d80a5043e 0x1ae1c681f30765 0x58c1b782ab031d 0x53c1418255046e)) (q (w 0x1ac01f833f0166 0xa7c1b98371021e 0xa5c001836d0536 0x7c00a827f04fa) (w 0xe01a802506ba 0x7e200ac22f06dd 0x37a001c35d0006 0x7e0c6819301e2))) (q (q (w 0xe22012c1370521 0xd60ac804703b6 0x11e0f98205068a 0x4048804b012d) (w 0x1ae14b809e8097 0x1ac037c2a906e5 0xe4176406b86d2 0x25c016833480eb)) (q (w 0x6040c2815301fe 0x8418a809680f3 0xac04b4021805a 0x3fc168803302a6) (w 0x23400e8021066a 0x1b41b880790276 0xe419f82a50152 0x79c106821103d2)))) (q (q (q (w 0x1040f981cd03a2 0xe2c0ec81d5068a 0x5d415f8397070e 0xcdc192831b0632) (w 0x27c1b9835b04fa 0xd7414b800300d6 0x8603a805e803b 0xd3a015c10f0349)) (q (w 0xc140e68017004e 0x8dc1b74017872e 0x54c1d78370805b 0x2a40c080790292) (w 0x1040f98211067e 0x7640ea81e9068a 0xe5c1c381cd0716 0xc9418d831902ea))) (q (q (w 0x4ec04f827d06e6 0xda4007827c8067 0x43c1d640338066 0xda4035c14f067e) (w 0xce09d80330546 0xbcc0ea81f30659 0xdc41b9801704aa 0xa8c14f829b06d2)) (q (w 0x38c06b40798506 0x2a40368333011a 0x7a41a281f3067e 0xe1c0e6838b03aa) (w 0xe418d8319072e 0xa0c03c82ed04fa 0x43407440338066 0xda41b8834f00b2))))) (q (q (q (q (w 0x9fc151829f0062 0x21c03d405984fa 0x7cc1b98059026a 0xe1c18d81d50602) (w 0x7341a282e7072e 0xcc0f381e301b2 0x4bc0c640338002 0xc40b6834f074e)) (q (w 0x5bc17981d503e6 0xda41b98017015a 0x9f413f82a30536 0xda400b827c8063) (w 0xd141c582f300d2 0x4c1b540178062 0xcfc054802101ca 0xd14020820f041a))) (q (q (w 0xe2c0ec81d503d2 0xc641cb8387039a 0xc01980170636 0xd740fc801d06ba) (w 0x5e01d80528027 0x87c0dc81dd0131 0x2ec158801d8442 0x4dc017804a8043)) (q (w 0x78c0f6807b034e 0xb4c1c583450042 0xb9c17581f3070e 0xcdc00081d1071a) (w 0xcfc01f833f002e 0x73406a82328043 0xbe0f381e30106 0x1ca018c03f067d)))) (q (q (q (w 0xd140578221038e 0xc6c1b8838b04fe 0x7cc14b82a1070e 0xe3417682e7072e) (w 0xda4017803103a2 0xcfc00b83370042 0x4c1b6835d0006 0x9a40a88282802f)) (q (w 0xa34110807d0756 0xdcc1b88047004a 0x860f7829d0542 0xb940ea81f30039) (w 0x9f418c8323070e 0xc000804f0042 0xdb400b80b503de 0x61ae817d0026))) (q (q (w 0x31408880e702fd 0x9c11e822d0452 0x7ac17c82c70736 0xc141858331039a) (w 0x56c0ba82d9072e 0xdc4192831b0632 0xab413e82ed06e6 0xd740008297054e)) (q (w 0x5c03f801306da 0xe1c125821e8003 0x632001c319001e 0xd3a00ec01f026e) (w 0x74097827f0482 0xac40a782830006 0x7bc1ae800106d2 0x4c1b68017016a)))))))) (q (q (q (q (q (q (q (w 0xd72000c35d03f2 0x3d40074003837a 0x23c1b5400f8636 0x4c2007c00f03ba) (w 0x17411080f9019a 0x1040dc800d015e 0x67c01c834503e6 0xe2c0ea81d90212)) (q (w 0xe1c17281cd03a2 0xc6c18c8323072e 0x20c0ee836b04fe 0xc19b800f06d2) (w 0x7741b5823f06ba 0x892007c003066e 0x2bc1a24013855a 0x5e0a2838b066e))) (q (q (w 0xcda00ec24104fd 0xa741b9401f828a 0x961ce805e8043 0x6da017c31b04fd) (w 0x6c0d081a3002e 0x8d40e38027069e 0x5e00f823f06d6 0x9f414b823d06e2)) (q (w 0xe1c183831b04fe 0x74417382eb072e 0xc1c00b401f8072 0x22a00bc1d105d6) (w 0xcdc19f80b503de 0x9fa018c03d007e 0xe5c1c3831b002e 0x401881d105ce)))) (q (q (q (w 0x5e1ae800f003e 0x82018c2b503a1 0x53c10f8369008e 0xcdc19f80b503de) (w 0x4ec018803d007e 0xd74087800f002e 0x71c04c4017852e 0xcfc05a80130372)) (q (w 0x7340e881e7007e 0xc6c191839705ca 0x5c1c0827d066e 0x140124013801e) (w 0x92c10e40058052 0x5fa002c00501ba 0x11c07f837302b6 0x6b4011821d066a))) (q (q (w 0x22c070813b000a 0xfc19f80b50112 0xb940e681d103ce 0xcdc0ba8397070e) (w 0xc9418d83190646 0x4150827d0702 0xdc41ae800f003e 0x53c04540058026)) (q (w 0xd74007801f0002 0x3e0f7800506d2 0xe5c18d823d04fd 0x3a00bc03f03a2) (w 0xda400b833f016e 0x160098371000a 0xa7411280bb06d1 0xb413f400f852e))))) (q (q (q (q (w 0x62c0b1825505fe 0x741a7812f021a 0xe5c18d8003066e 0xda414b81e7039a) (w 0xdcc14f83710546 0x4e002836d0536 0xda4009813b00d5 0x141b6835d0546)) (q (w 0x7341cb831b04fa 0x1d4045401383ce 0x2a404a81790292 0x4c00183370002) (w 0xe2c1a2830106e6 0x7540f981d90082 0x5e002836d06ba 0xda40b780ad0129))) (q (q (w 0x7cc00b833f014e 0x7541b983450082 0xe1c180838b03b2 0xac13e83250632) (w 0xc19b835d0002 0xcda000c00506da 0xa5c009800300f2 0xec4002836d0002)) (q (w 0x41518369021e 0x61ae800506da 0xda41b980bb030d 0xa5c00082a10532) (w 0xa5c13780008007 0xa7c001836c800b 0x4e03881d88007 0xc1b840178082)))) (q (q (q (w 0x2ec0958005800a 0x32c00a401d8002 0x9c1c9834f0182 0xdcc0fb8041068a) (w 0xc2c18081d503b2 0xc6c18c8305070e 0x411e829f04f2 0xdcc0268344802b)) (q (w 0x7e00081f503ee 0xa5c151829b0511 0xe1c18c827d0002 0xd1200fc01f03aa) (w 0x7dc02080c10726 0x7540ec822f06e6 0x41c3830b0602 0x1dc0024021846e))) (q (q (w 0xc6413c82a306d2 0x7c11b802105ce 0x9d413e4005802a 0xda41a782a3004e) (w 0x4002812b025a 0x71c00d81a2802b 0x9041b8836b069e 0x541b6823d047e)) (q (w 0x3ec00e8368803f 0xb2418d80cf04f6 0x9c05e8309060a 0x6c00c834f066a) (w 0x6600a836d001a 0x67a00ec235003d 0x3400c836b00b6 0xc14017400d803a)))))) (q (q (q (q (q (w 0x66096834f004e 0x3400e800100ca 0x2d416d833e801b 0x7400a836d001a) (w 0x882006c01d002e 0x6e419f8011016a 0x4240f3803f03e6 0x74401381d5033e)) (q (w 0xc141c382e5039a 0xc6c18c8323072e 0x7741b5823f00aa 0x9fc00a836d001a) (w 0x340ee836b047e 0x18a006c01506da 0x742008c0090016 0x2d41cb833f007e))) (q (q (w 0x2c0ec806705e6 0x402080490012 0x141b681dd001a 0xcfc12082da802b) (w 0x18400d80b5069e 0x141b681dd00c6 0xa2c0934017802a 0x3c126826b06e6)) (q (w 0xa5c001821b06e2 0xc6c013834f04fa 0x7441758397060e 0x6c40d480170072) (w 0x540088197035e 0x4002836d03ba 0x2d402e4003801a 0x4c16d8041067e)))) (q (q (q (w 0x2c004836b047e 0xe0068003032a 0xe001800506d9 0xca2002c0010032) (w 0x90400240098402 0x4001812d069e 0xc1c083368007 0x2e0b8828e800b)) (q (w 0x142006c1010731 0x48a007c0c9006e 0xcda008c1f506ae 0xa941c740138006) (w 0x5e1ad8012802b 0xd6200cc2c100ad 0x7d41a6401b8482 0xa9c128401d83ee))) (q (q (w 0x94c0e1826a803f 0x34c00380d08043 0x43c0228120800f 0x960bb814a8047) (w 0xd2a00fc205003d 0xea41be8365004a 0x622012c2970542 0x32013c013007a)) (q (w 0xa60c9818d02be 0x51c1d3800d0321 0x24c00740298052 0xb7406b8139024a) (w 0xae01e833a801f 0x2016c0b10685 0x41c007402f8232 0x3e0b4818b0202))))) (q (q (q (q (w 0xc61038209034d 0xce0e3824d04e1 0xe82016c02d06c1 0x2fc068403782ca) (w 0x741bf4007800e 0xe604d8056803b 0x43412a80370315 0x3c01440378252)) (q (w 0x10c01c400f8252 0x10c04e80188053 0x9540b1401983ee 0xaac12f801504da) (w 0xa6c11981ce802b 0x71c12083528073 0xcba01dc23504e2 0x9041aa40458482))) (q (q (w 0x8d400a801a808f 0x9a00dc047008a 0x92400a4047808a 0x414130803a802b) (w 0x12612080268077 0x582025c03d0719 0xd0c0c781c703c2 0xb6086802d06c2)) (q (w 0xd9c1af801506c5 0x8c13b82d6802b 0xbb40878287050a 0x136025803d0047) (w 0xd1a016c02d06bd 0xa0c13981670432 0x4a401b83130316 0x1341a7810d005a)))) (q (q (q (w 0x7ec0248027046a 0xb61b8804b03ea 0xb6016823d004d 0x62a026c049069d) (w 0x13e08680150252 0x1461c2800f02f5 0x59c1bc80f30039 0x54027800f006e)) (q (w 0x8f40178051021a 0x9c11a8055046e 0x134009802d0096 0xd5401c803a801f) (w 0x8dc1a8833d008a 0xd8c1308032802b 0x1a00ec30f06c2 0x72003c129018e))) (q (q (w 0x7d401382370046 0x74011817a803b 0x540068007071a 0xe9c01e8027046a) (w 0x1240a78147029a 0x340038000802b 0x9c11a82370036 0x540a3814d074e)) (q (w 0x42003c013001e 0x59c09480cb070e 0x9f41a582c50632 0xdf40158019002e) (w 0x9c02a823d0622 0xabc0098047052e 0x1a006c0070562 0x9a003c00d00de))))))) (q (q (q (q (w 0x1e1b48007047e 0x92004c2a70011 0xfc1a0400d8546 0x460ff81a6801f) (w 0x96a009c29d0009 0xe1c1b982a50496 0xd1a00ac27d0632 0xd8401080350062)) (q (w 0x96c085837503e6 0x8d41bf823f04be 0x541518297004e 0x9aa00bc007009a) (w 0x2400881c504a6 0x5c1b9825f04b6 0x9c11a8015052e 0x5611b83828023))) (q (q (w 0xdea00bc12d05b9 0x9c00282a3046e 0xce2002c011000e 0x75c0208043002e) (w 0x7840b8829103e6 0x8dc1bb8349038e 0x1340138235047e 0x5e0138015054a)) (q (w 0x4400a801f0001 0xbc200cc005004e 0x94c1418149001e 0x9940ff81a703da) (w 0x7840b8800b0522 0x8fc11b8377038e 0x5c00482a5046a 0x9c0088015009a)))) (q (w 0x4c0008019000a 0x3413e4001800e 0xe5c161831b0052 0xb3408c81d105de) (w 0x160038001004e 0x4002802f02f5 0xf41664005804e 0xc0138001000a)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok798714 : (runProg 5 (evenMask 217) (s798714,get4 s798714 0) p798714).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h33 h42 h43 h44 h58 h59 h62 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u3 := (R u33 (R u1 Z11 1) 33)
  have u21 := Z1042
  have u85 := Z1043
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u39 := (R u37 (R u33 Z1878 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R u33 Z3989 33)
  have u81 := (R u33 Z3991 33)
  have u53 := (R u33 Z4091 33)
  have u117 := (R u33 Z4092 33)
  have u126 := (R (R u33 Z4099 33) u62 62)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have u26 := (R (R u33 Z4036 33) u90 90)
  have u50 := (R (R u33 Z4087 33) u114 114)
  have u60 := (R (R u33 Z4097 33) u124 124)
  have good : Claims4 f s798714 := ⟨⟨⟨⟨⟨(R u65 Z25 65),Z2416,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z684,(R (R (R Z3129 u45 45) u53 53) u62 62),Z684,Z684⟩,⟨Z1213,Z3762,Z1213,Z1213⟩,⟨(R Z1629 u28 28),Z4150,(R Z1629 u28 28),(R Z1629 u28 28)⟩⟩,⟨⟨Z287,Z2485,Z287,Z287⟩,⟨Z786,(R u60 Z3282 60),Z786,Z786⟩,⟨(R (R Z1364 u28 28) u59 59),Z3862,(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,Z1869⟩,⟨⟨Z512,(R u60 (R u50 Z2662 50) 60),Z512,Z512⟩,⟨Z936,Z3432,Z936,Z936⟩,⟨(R u26 Z1512 26),Z3954,(R u26 Z1512 26),(R u26 Z1512 26)⟩,Z2045⟩,⟨⟨Z614,Z2839,Z614,Z614⟩,⟨(R u85 Z1110 85),Z3652,(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨Z1582,Z4056,Z1582,Z1582⟩,(R u101 Z2304 101)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2428,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z719,(R Z3233 u59 59),Z719,Z719⟩,⟨Z1221,Z3783,Z1221,Z1221⟩,Z1647⟩,⟨⟨(R Z296 u69 69),(R (R u50 (R (R Z2565 u34 34) u49 49) 50) u58 58),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z804,(R u126 Z3294 126),Z804,Z804⟩,⟨Z1425,Z3870,Z1425,Z1425⟩,(R u101 Z1932 101)⟩,⟨⟨Z541,Z2679,Z541,Z541⟩,⟨Z970,Z3515,Z970,Z970⟩,⟨(R u126 Z1536 126),Z3974,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2055⟩,⟨⟨Z618,Z2888,Z618,Z618⟩,⟨(R u21 Z1133 21),Z3708,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1586,(R u33 Z4065 33),Z1586,Z1586⟩,(R u42 Z2342 42)⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z2439,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z747,(R (R Z3260 u123 123) u125 125),Z747,Z747⟩,⟨(R u26 Z1305 26),Z3823,(R u26 Z1305 26),(R u26 Z1305 26)⟩,Z1657⟩,⟨⟨Z346,(R (R (R Z2620 u35 35) u49 49) u59 59),Z346,Z346⟩,⟨Z813,(R u126 Z3306 126),Z813,Z813⟩,⟨(R (R Z1442 u90 90) u124 124),Z3880,(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,(R u101 Z1937 101)⟩,⟨⟨(R Z560 u107 107),(R (R (R Z2777 u38 38) u53 53) u62 62),(R Z560 u107 107),(R Z560 u107 107)⟩,⟨Z1037,Z3569,Z1037,Z1037⟩,⟨(R u126 Z1546 126),Z4022,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R (R u42 (R (R Z2141 u34 34) u41 41) 42) u44 44) u58 58)⟩,⟨⟨Z651,Z2910,Z651,Z651⟩,⟨(R u85 Z1157 85),Z3716,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1592,(R u33 Z4095 33),Z1592,Z1592⟩,(R Z2377 u106 106)⟩⟩,⟨⟨⟨Z185,Z2476,Z185,Z185⟩,⟨Z777,(R u60 Z3269 60),Z777,Z777⟩,⟨Z1341,Z3858,Z1341,Z1341⟩,Z1818⟩,⟨⟨Z459,(R u60 Z2655 60),Z459,Z459⟩,⟨Z820,Z3339,Z820,Z820⟩,⟨(R (R Z1496 u89 89) u125 125),Z3933,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,Z2011⟩,⟨⟨Z594,Z2806,Z594,Z594⟩,⟨(R u21 Z1077 21),Z3579,(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1559,Z4033,Z1559,Z1559⟩,(R (R (R u43 (R (R Z2194 u35 35) u41 41) 43) u44 44) u59 59)⟩,⟨⟨(R Z668 u69 69),(R u60 (R (R (R Z3073 u44 44) u58 58) u59 59) 60),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1197,Z3742,Z1197,Z1197⟩,⟨Z1599,Z4113,Z1599,Z1599⟩,Z2392⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z2417,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z690,(R u126 (R Z3208 u125 125) 126),Z690,Z690⟩,⟨Z1215,Z3763,Z1215,Z1215⟩,⟨(R Z1631 u28 28),Z4153,(R Z1631 u28 28),(R Z1631 u28 28)⟩⟩,⟨⟨Z288,Z2486,Z288,Z288⟩,⟨Z787,(R u60 Z3283 60),Z787,Z787⟩,⟨(R Z1388 u89 89),Z3863,(R Z1388 u89 89),(R Z1388 u89 89)⟩,Z1870⟩,⟨⟨(R u43 Z519 43),(R u60 Z2664 60),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z941,Z3439,Z941,Z941⟩,⟨(R u26 Z1517 26),Z3965,(R u26 Z1517 26),(R u26 Z1517 26)⟩,Z2049⟩,⟨⟨Z615,Z2840,Z615,Z615⟩,⟨(R u85 Z1112 85),Z3656,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1583,Z4058,Z1583,Z1583⟩,(R u101 Z2311 101)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2435,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z720,Z3257,Z720,Z720⟩,⟨Z1223,Z3784,Z1223,Z1223⟩,Z1654⟩,⟨⟨Z300,(R (R u50 (R (R Z2566 u34 34) u49 49) 50) u58 58),Z300,Z300⟩,⟨Z806,Z3299,Z806,Z806⟩,⟨Z1426,Z3871,Z1426,Z1426⟩,(R u101 Z1933 101)⟩,⟨⟨Z543,Z2680,Z543,Z543⟩,⟨Z971,Z3522,Z971,Z971⟩,⟨Z1540,Z3977,Z1540,Z1540⟩,Z2057⟩,⟨⟨Z645,Z2906,Z645,Z645⟩,⟨(R u21 Z1141 21),Z3712,(R u21 Z1141 21),(R u21 Z1141 21)⟩,⟨Z1587,(R u33 Z4079 33),Z1587,Z1587⟩,(R (R (R Z2353 u38 38) u45 45) u62 62)⟩⟩,⟨⟨⟨Z176,(R Z2460 u44 44),Z176,Z176⟩,⟨Z751,(R Z3261 u125 125),Z751,Z751⟩,⟨(R (R (R u26 Z1310 26) u28 28) u58 58),Z3830,(R (R (R u26 Z1310 26) u28 28) u58 58),(R (R (R u26 Z1310 26) u28 28) u58 58)⟩,Z1658⟩,⟨⟨Z377,(R (R Z2642 u113 113) u123 123),Z377,Z377⟩,⟨Z815,Z3310,Z815,Z815⟩,⟨Z1447,Z3881,Z1447,Z1447⟩,(R u101 Z1939 101)⟩,⟨⟨(R Z564 u107 107),(R u126 Z2793 126),(R Z564 u107 107),(R Z564 u107 107)⟩,⟨Z1040,Z3570,Z1040,Z1040⟩,⟨Z1553,Z4025,Z1553,Z1553⟩,(R (R u42 (R (R Z2142 u34 34) u41 41) 42) u58 58)⟩,⟨⟨Z654,Z2911,Z654,Z654⟩,⟨(R u85 Z1159 85),Z3718,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1595,(R u33 Z4101 33),Z1595,Z1595⟩,Z2382⟩⟩,⟨⟨⟨Z187,Z2482,Z187,Z187⟩,⟨Z783,(R u60 Z3270 60),Z783,Z783⟩,⟨Z1353,Z3859,Z1353,Z1353⟩,(R (R (R Z1839 u34 34) u35 35) u44 44)⟩,⟨⟨(R u42 Z472 42),(R u60 Z2656 60),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z822,Z3341,Z822,Z822⟩,⟨Z1500,Z3936,Z1500,Z1500⟩,Z2030⟩,⟨⟨Z607,Z2811,Z607,Z607⟩,⟨(R u21 Z1078 21),Z3616,(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1560,Z4050,Z1560,Z1560⟩,(R (R u43 (R (R Z2196 u35 35) u41 41) 43) u59 59)⟩,⟨⟨(R Z669 u69 69),(R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1199,Z3746,Z1199,Z1199⟩,⟨Z1600,Z4134,Z1600,Z1600⟩,(R u43 Z2401 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z2418,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z704,Z3214,Z704,Z704⟩,⟨Z1217,Z3776,Z1217,Z1217⟩,⟨(R Z1632 u28 28),Z4164,(R Z1632 u28 28),(R Z1632 u28 28)⟩⟩,⟨⟨Z290,Z2487,Z290,Z290⟩,⟨Z791,(R u126 Z3292 126),Z791,Z791⟩,⟨(R (R Z1389 u89 89) u123 123),Z3864,(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,(R u101 Z1891 101)⟩,⟨⟨(R u43 Z522 43),(R u60 Z2665 60),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z959 u3 3) u17 17),Z3467,(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,⟨Z1529,(R u33 Z3967 33),Z1529,Z1529⟩,Z2051⟩,⟨⟨Z616,Z2841,Z616,Z616⟩,⟨(R u21 Z1130 21),Z3658,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1584,Z4061,Z1584,Z1584⟩,(R u101 Z2317 101)⟩⟩,⟨⟨⟨Z141,Z2437,Z141,Z141⟩,⟨Z723,(R (R Z3258 u123 123) u125 125),Z723,Z723⟩,⟨Z1226,Z3817,Z1226,Z1226⟩,Z1655⟩,⟨⟨Z331,(R (R (R Z2615 u35 35) u49 49) u59 59),Z331,Z331⟩,⟨Z809,(R u126 Z3304 126),Z809,Z809⟩,⟨Z1428,Z3872,Z1428,Z1428⟩,(R u101 Z1935 101)⟩,⟨⟨Z544,Z2692,Z544,Z544⟩,⟨Z989,Z3525,Z989,Z989⟩,⟨(R u126 Z1541 126),Z3980,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R (R (R u42 (R (R Z2138 u34 34) u41 41) 42) u44 44) u58 58)⟩,⟨⟨Z647,Z2907,Z647,Z647⟩,⟨(R u21 Z1143 21),Z3713,(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨Z1588,(R u33 Z4085 33),Z1588,Z1588⟩,(R u126 Z2369 126)⟩⟩,⟨⟨⟨Z181,Z2462,Z181,Z181⟩,⟨Z773,(R (R Z3263 u123 123) u125 125),Z773,Z773⟩,⟨(R (R (R u26 Z1311 26) u28 28) u58 58),Z3833,(R (R (R u26 Z1311 26) u28 28) u58 58),(R (R (R u26 Z1311 26) u28 28) u58 58)⟩,(R (R (R Z1762 u97 97) u106 106) u114 114)⟩,⟨⟨(R u65 Z437 65),Z2647,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z816,Z3328,Z816,Z816⟩,⟨(R u85 Z1481 85),(R u33 Z3904 33),(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R u101 Z1988 101)⟩,⟨⟨Z565,(R u126 Z2794 126),Z565,Z565⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z3572,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1554,Z4027,Z1554,Z1554⟩,(R (R (R u43 (R (R Z2191 u35 35) u41 41) 43) u44 44) u59 59)⟩,⟨⟨Z656,(R u57 Z2925 57),Z656,Z656⟩,⟨(R u85 Z1170 85),Z3721,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1597,Z4105,Z1597,Z1597⟩,(R u43 Z2388 43)⟩⟩,⟨⟨⟨Z247,Z2483,Z247,Z247⟩,⟨Z784,(R u60 Z3271 60),Z784,Z784⟩,⟨Z1358,Z3860,Z1358,Z1358⟩,(R (R (R Z1840 u34 34) u35 35) u44 44)⟩,⟨⟨(R u42 (R u26 Z475 26) 42),(R u60 (R u50 Z2658 50) 60),(R u42 (R u26 Z475 26) 42),(R u42 (R u26 Z475 26) 42)⟩,⟨(R u50 (R u26 Z898 26) 50),Z3355,(R u50 (R u26 Z898 26) 50),(R u50 (R u26 Z898 26) 50)⟩,⟨(R u26 Z1501 26),Z3943,(R u26 Z1501 26),(R u26 Z1501 26)⟩,Z2031⟩,⟨⟨Z612,(R (R Z2830 u39 39) u53 53),Z612,Z612⟩,⟨(R u21 Z1080 21),Z3619,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1570,(R u33 Z4051 33),Z1570,Z1570⟩,Z2267⟩,⟨⟨(R Z670 u69 69),(R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1200,Z3755,Z1200,Z1200⟩,⟨Z1606,Z4137,Z1606,Z1606⟩,(R (R Z2406 u39 39) u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z2424,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z707,Z3221,Z707,Z707⟩,⟨Z1219,Z3780,Z1219,Z1219⟩,Z1634⟩,⟨⟨Z291,(R (R u50 (R (R Z2562 u34 34) u49 49) 50) u58 58),Z291,Z291⟩,⟨Z793,(R u126 Z3293 126),Z793,Z793⟩,⟨(R (R Z1390 u89 89) u123 123),Z3866,(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩,⟨⟨(R u43 Z531 43),(R u60 Z2667 60),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z967,Z3498,Z967,Z967⟩,⟨(R u126 Z1530 126),Z3972,(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2054⟩,⟨⟨Z617,Z2872,Z617,Z617⟩,⟨(R u21 Z1131 21),Z3707,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1585,Z4064,Z1585,Z1585⟩,Z2329⟩⟩,⟨⟨⟨Z160,Z2438,Z160,Z160⟩,⟨Z724,(R (R Z3259 u123 123) u125 125),Z724,Z724⟩,⟨(R u57 (R u26 Z1239 26) 57),Z3822,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,Z1656⟩,⟨⟨Z344,(R (R (R Z2618 u35 35) u49 49) u59 59),Z344,Z344⟩,⟨Z810,(R u126 Z3305 126),Z810,Z810⟩,⟨Z1437,Z3875,Z1437,Z1437⟩,(R u101 Z1936 101)⟩,⟨⟨Z546,Z2753,Z546,Z546⟩,⟨(R Z1015 u28 28),Z3536,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u126 Z1542 126),(R u33 Z4020 33),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58)⟩,⟨⟨Z648,Z2908,Z648,Z648⟩,⟨Z1154,Z3715,Z1154,Z1154⟩,⟨Z1589,(R u33 Z4089 33),Z1589,Z1589⟩,(R u126 Z2371 126)⟩⟩,⟨⟨⟨Z182,Z2472,Z182,Z182⟩,⟨Z775,Z3264,Z775,Z775⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z3835,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,(R (R (R Z1763 u97 97) u106 106) u114 114)⟩,⟨⟨(R u65 Z443 65),(R u60 (R u50 Z2649 50) 60),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z819,Z3331,Z819,Z819⟩,⟨(R u85 Z1487 85),(R u33 Z3926 33),(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u101 Z1995 101)⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R Z2802 u114 114) u117 117),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z3574,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1558,Z4030,Z1558,Z1558⟩,(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59)⟩,⟨⟨(R Z666 u69 69),(R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1182,Z3724,Z1182,Z1182⟩,⟨Z1598,Z4107,Z1598,Z1598⟩,(R u43 Z2389 43)⟩⟩,⟨⟨⟨Z284,Z2484,Z284,Z284⟩,⟨Z785,(R u60 Z3281 60),Z785,Z785⟩,⟨(R (R Z1363 u28 28) u59 59),Z3861,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,(R (R (R Z1842 u34 34) u35 35) u44 44)⟩,⟨⟨(R u42 (R u26 Z478 26) 42),(R u60 (R u50 Z2661 50) 60),(R u42 (R u26 Z478 26) 42),(R u42 (R u26 Z478 26) 42)⟩,⟨(R (R (R Z934 u81 81) u90 90) u114 114),Z3399,(R (R (R Z934 u81 81) u90 90) u114 114),(R (R (R Z934 u81 81) u90 90) u114 114)⟩,⟨(R u26 Z1511 26),(R u33 Z3947 33),(R u26 Z1511 26),(R u26 Z1511 26)⟩,Z2042⟩,⟨⟨Z613,Z2837,Z613,Z613⟩,⟨(R u85 Z1106 85),Z3620,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1580,Z4053,Z1580,Z1580⟩,(R (R (R Z2270 u106 106) u107 107) u124 124)⟩,⟨⟨Z671,(R u60 (R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59) 60),Z671,Z671⟩,⟨Z1202,Z3756,Z1202,Z1202⟩,⟨(R Z1628 u28 28),Z4140,(R Z1628 u28 28),(R Z1628 u28 28)⟩,Z2411⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p798714 ok798714)
