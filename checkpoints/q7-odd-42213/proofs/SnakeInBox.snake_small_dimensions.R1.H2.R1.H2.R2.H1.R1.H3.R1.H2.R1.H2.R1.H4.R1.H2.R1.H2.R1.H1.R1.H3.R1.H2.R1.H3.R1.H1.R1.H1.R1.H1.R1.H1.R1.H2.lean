import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1562890 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1245208) (lf 155655) (lf 155655)) (lf 123705863938193) (lf 14027432133) (lf 17114718383)) (node (lf 92919001391241) (lf 12684992677) (lf 51132995510293) (lf 1153060608667254972)) (node (lf 117108525670533) (lf 11437260579116744491030) (lf 14967087323) (lf 3227943)) (node (lf 7969822190145161560200) (lf 140200551768223) (lf 122609976598687) (lf 3490133))) (node (node (node (lf 11074117765) (lf 100066161770526) (lf 11074117765) (lf 11074117765)) (lf 98967590576260) (lf 5302181903) (lf 1153054011731837104)) (node (lf 9961593105863934074886) (lf 12819226791) (lf 103366625961301253300994070) (lf 141304359002353)) (node (lf 47832446984211) (lf 101717107875993) (lf 68725718556749) (lf 3211569)) (node (lf 51131384602653) (lf 112713432342661) (lf 141302345490653) (lf 3490145))) (node (node (node (lf 13355786375) (lf 109963242962996) (lf 13355786375) (lf 13355786375)) (lf 26940786663461) (lf 62128917192783) (lf 8389566517)) (node (lf 1543675923) (lf 132503030833321) (lf 48934106603545) (lf 3350935)) (node (lf 118208171532435) (lf 33539064504349) (lf 121510330736797) (lf 3277117)) (node (lf 86441664369572614550798358) (lf 14430101703) (lf 13134604257418583506980) (lf 3408241))) (node (node (node (lf 40134926016521) (lf 116561655005256) (lf 40134926016521) (lf 40134926016521)) (lf 163831125229612) (lf 132505178579145) (lf 8523833435)) (node (lf 46732801155093) (lf 11363716799950764785700) (lf 123709622493385) (lf 3375385)) (node (lf 10330320810210796666888) (lf 1135011022429847708) (lf 52232909938719) (lf 3424585)) (node (lf 18144022437905) (lf 936859236700815496) (lf 13429788193594314162220) (lf 3441021)))) (node (node (node (node (lf 1204359) (lf 123155503644696) (lf 1204359) (lf 1204359)) (lf 3020234789) (lf 14832738501) (lf 1974385)) (node (lf 6198790635083801870468) (lf 15906218125) (lf 102762974708232082422267924) (lf 14093884496544902529086)) (node (lf 7822230218758660702340) (lf 11437512784544503480342) (lf 1810525) (lf 3408169)) (node (lf 10404369013426501156891) (lf 1144019321196232862) (lf 8265145767599913156766) (lf 3424599))) (node (node (node (lf 13221798021) (lf 117658348077086) (lf 13221798021) (lf 13221798021)) (lf 1324083581899038726) (lf 14966989007) (lf 1007733)) (node (lf 96217938927759) (lf 16040452239) (lf 103367511432038389123694614) (lf 17249050865)) (node (lf 84022336846697872777953286) (lf 12416622745) (lf 139103322218715) (lf 3424565)) (node (lf 121508719730843) (lf 112163609419908) (lf 141302345474209) (lf 3391845))) (node (node (node (lf 13356032135) (lf 116560447045686) (lf 13356032135) (lf 13356032135)) (lf 10920940888539839889416) (lf 53331750395921) (lf 8523800663)) (node (lf 84672462880915) (lf 1080961229026328720) (lf 53332287332425) (lf 3514795)) (node (lf 118209782210711) (lf 68723570810925) (lf 9298167940976811278492) (lf 3277119)) (node (lf 122608365609119) (lf 1646665) (lf 7584161865) (lf 3539313))) (node (node (node (lf 84122371432583) (lf 139651399532616) (lf 84122371432583) (lf 84122371432583)) (lf 12483674284) (lf 132506252353737) (lf 68727731888189)) (node (lf 86321931657363) (lf 11363716799950764670996) (lf 119311307448473) (lf 3490073)) (node (lf 10330573015638421454856) (lf 69823216705567) (lf 105785658228184424664121374) (lf 3162443)) (node (lf 53328528777233) (lf 647245) (lf 1135039063399170220) (lf 3359103)))) (node (node (node (node (lf 1409359877) (lf 92369446043676) (lf 1409359877) (lf 1409359877)) (lf 3557072901) (lf 15906480269) (lf 62129722499121)) (node (lf 7379454317793767399556) (lf 7449485359) (lf 121510330671253) (lf 115457101795695841518534718)) (node (lf 47830433718291) (lf 101717107859607) (lf 68725718605909) (lf 3522857)) (node (lf 102815008792731) (lf 5167980613) (lf 53332689952801) (lf 3359067))) (node (node (node (lf 1543577607) (lf 1376296) (lf 1543577607) (lf 1543577607)) (lf 100616656707719) (lf 13893165199) (lf 974931)) (node (lf 1187857) (lf 62125695672361) (lf 122060287959238) (lf 3162371)) (node (lf 118207768879251) (lf 4094124083) (lf 139103053766813) (lf 3359031)) (node (lf 6936696433977169445004) (lf 47833655336967) (lf 8302034753247350751392) (lf 3539301))) (node (node (node (lf 40133852209159) (lf 139650191573046) (lf 40133852209159) (lf 40133852209159)) (lf 101716168335497) (lf 62128917192721) (lf 2097368)) (node (lf 46730922074131) (lf 3959857203) (lf 119311441764553) (lf 3227913)) (node (lf 7896026205551489900690) (lf 11658900734477227884572) (lf 53332690034719) (lf 3178821)) (node (lf 122608365592731) (lf 99135754527527676485877828) (lf 1941613) (lf 3506547))) (node (node (node (lf 110511187370119) (lf 123159664394326) (lf 110511187370119) (lf 110511187370119)) (lf 7315267629) (lf 8855378520966094717072) (lf 14020088513050138345532)) (node (lf 117108525670547) (lf 103366442524836) (lf 14564270233) (lf 3490077)) (node (lf 119307817394327) (lf 69823216607263) (lf 140202833862871) (lf 3293515)) (node (lf 88521357631641) (lf 1794255) (lf 69826572574767) (lf 3506559)))) (node (node (node (node (lf 10000343173) (lf 123155772080156) (lf 10000343173) (lf 10000343173)) (lf 99517145063557) (lf 7449747535) (lf 13577312604388730732592)) (node (lf 112710479126669) (lf 11879702695) (lf 120960574849172) (lf 140754603065534)) (node (lf 30238247673863) (lf 101167352037526) (lf 53332555767837) (lf 3260715)) (node (lf 1286173) (lf 5704884293) (lf 12986944728738600517664) (lf 3375457))) (node (node (node (lf 2617434119) (lf 123156577386536) (lf 2617434119) (lf 2617434119)) (lf 11745419399) (lf 8781650092566125265038) (lf 679987)) (node (lf 7674566190327676371080) (lf 97318524493969) (lf 122060220711062) (lf 3252619)) (node (lf 100615582834823) (lf 12685107355) (lf 139103322218701) (lf 3506487)) (node (lf 8117414157133615890572) (lf 13893181639) (lf 7315431461) (lf 3285391))) (node (node (node (lf 40133852209157) (lf 1835104) (lf 40133852209157) (lf 40133852209157)) (lf 828755251310133384) (lf 114912858284177) (lf 17181638840)) (node (lf 29139004497941) (lf 1482805) (lf 123709622509721) (lf 3522833)) (node (lf 18143619768341) (lf 103915996946589) (lf 69825498701903) (lf 3293511)) (node (lf 8191210140627843072142) (lf 99135754527527676485861384) (lf 68727060930637) (lf 3219847))) (node (node (node (lf 110510650499205) (lf 131956428636256) (lf 110510650499205) (lf 110510650499205)) (lf 11879686309) (lf 5704933395) (lf 140754468831452)) (node (lf 117108525703317) (lf 846777897163456660) (lf 6241869907) (lf 3211553)) (node (lf 6789122479188201341064) (lf 140200551866527) (lf 140202699612375) (lf 3375445)) (node (lf 123705863954585) (lf 6241787981) (lf 17114734831) (lf 109960827043856))))) (node (node (node (node (node (lf 141838207991812) (lf 109961363914776) (lf 141838207991812) (lf 141838207991812)) (lf 1008894837821505688) (lf 14832771277) (lf 16040714415)) (node (lf 110511187435657) (lf 11611185293) (lf 102762974726248130400632900) (lf 2089087)) (node (lf 117110136348821) (lf 11437512784544503578662) (lf 14832853147) (lf 3309863)) (node (lf 1269787) (lf 860289795624386718) (lf 140202699579551) (lf 3539285))) (node (node (node (lf 13221601413) (lf 1294366) (lf 13221601413) (lf 13221601413)) (lf 1368103) (lf 7449731087) (lf 1085498367919390896)) (node (lf 9961593105864873598982) (lf 11745419407) (lf 103367511432038939215151126) (lf 141304359002337)) (node (lf 30238650327047) (lf 12416639145) (lf 68725718556701) (lf 3244337)) (node (lf 85837127663781805736280084) (lf 117111478853765) (lf 141302345490641) (lf 3514795))) (node (node (node (lf 11208351879) (lf 123157382692916) (lf 11208351879) (lf 11208351879)) (lf 22542605918217) (lf 53331750395977) (lf 958549)) (node (lf 82814444134824463330082835) (lf 132503030833297) (lf 53332287348809) (lf 3416479)) (node (lf 118209782145171) (lf 68723570860085) (lf 139103053717661) (lf 3309885)) (node (lf 86441664369572614550765582) (lf 13893165191) (lf 1958087) (lf 3441009))) (node (node (node (lf 40134926082057) (lf 117661166649416) (lf 40134926082057) (lf 40134926082057)) (lf 1433773) (lf 114912724066449) (lf 8523833403)) (node (lf 29139004465157) (lf 11363716799950764785684) (lf 15101272277) (lf 3408153)) (node (lf 84628054144109948558278664) (lf 1564735) (lf 69825364418639) (lf 3457353)) (node (lf 53328528793625) (lf 972888033719779464) (lf 139104396091597) (lf 3473789)))) (node (node (node (node (lf 9798992004) (lf 131951596797976) (lf 9798992004) (lf 9798992004)) (lf 3557105701) (lf 13758931085) (lf 62129856946257)) (node (lf 7379382255801213173892) (lf 1433647) (lf 102762974726246480931749908) (lf 14093884496544902398014)) (node (lf 1237015) (lf 93696104730988573316399126) (lf 53332555817045) (lf 3424553)) (node (lf 10404369013426366930962) (lf 1144019320927797406) (lf 9371954918371161129118) (lf 3473751))) (node (node (node (lf 7231862348606289805445) (lf 123155906297886) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1324087980348203014) (lf 16040730831) (lf 958547)) (node (lf 113810124972175) (lf 8781505959783715618958) (lf 122610110881991) (lf 17249050849)) (node (lf 84023517438318590189256710) (lf 12416524441) (lf 123709890977949) (lf 3473717)) (node (lf 121506840682645) (lf 116561924366468) (lf 141302345441441) (lf 3424613))) (node (node (node (lf 7305658333200028598407) (lf 123157516910646) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10920940892388331929608) (lf 62128917192777) (lf 8523800631)) (node (lf 1220629) (lf 1080961229026295952) (lf 53332287332377) (lf 3547567)) (node (lf 118209782145159) (lf 68723570810909) (lf 1826911) (lf 3326271)) (node (lf 87421577519247) (lf 44535120453641) (lf 7584161833) (lf 3359091))) (node (node (node (lf 92918464454791) (lf 117661971955796) (lf 92918464454791) (lf 92918464454791)) (lf 1417261) (lf 123709085524113) (lf 14020088513050675347548)) (node (lf 99516071190675) (lf 103916265447589) (lf 14564368537) (lf 3522841)) (node (lf 10330573015638421438472) (lf 34638307647519) (lf 123710025195735) (lf 3195211)) (node (lf 53328528744465) (lf 181425459019852) (lf 138554371571884) (lf 3383707)))) (node (node (node (node (lf 4630585349) (lf 100066027552796) (lf 4630585349) (lf 4630585349)) (lf 10773132750418941878276) (lf 8707854109071898083468) (lf 13577312605488510992464)) (node (lf 9887797121271134789636) (lf 4228243495) (lf 120960776315076) (lf 141304358887647)) (node (lf 17044108140551) (lf 105015642742935) (lf 68725718605853) (lf 3162411)) (node (lf 120407194837147) (lf 5704851525) (lf 53332555735073) (lf 3277149))) (node (node (node (lf 2617319431) (lf 109962437656616) (lf 2617319431) (lf 2617319431)) (lf 12282306727) (lf 16040845519) (lf 974899)) (node (lf 82209907429036952849072136) (lf 62125695639569) (lf 122060287959190) (lf 3187075)) (node (lf 87421443301511) (lf 8254890043) (lf 123709890928845) (lf 3408183)) (node (lf 8117288054694580748428) (lf 1468216364308684806) (lf 9445746397715736690848) (lf 3178861))) (node (node (node (lf 40134925950983) (lf 1638472) (lf 40134925950983) (lf 40134925950983)) (lf 6789194545579406164104) (lf 101553901283135817486237712) (lf 2097336)) (node (lf 29139004465171) (lf 3557187603) (lf 14564384981) (lf 3244301)) (node (lf 7896026202252887867526) (lf 103916399665309) (lf 53332690001999) (lf 3162439)) (node (lf 7010483411371519295630) (lf 99135164195684672269221896) (lf 8389533805) (lf 3252619))) (node (node (node (lf 110512261111943) (lf 131955757547606) (lf 110512261111943) (lf 110512261111943)) (lf 4094009381) (lf 8855446076609906966672) (lf 114852565098911132447113276)) (node (lf 117110136283283) (lf 103366442524820) (lf 8265118743802991411352) (lf 3359007)) (node (lf 101715094462601) (lf 11732696719070832476190) (lf 123710025162911) (lf 3342667)) (node (lf 88521357631633) (lf 14631420108) (lf 69826438094895) (lf 3539327)))) (node (node (node (node (lf 11074084997) (lf 138548935098396) (lf 11074084997) (lf 11074084997)) (lf 99517413499013) (lf 5436465167) (lf 141303419363537)) (node (lf 112710479093893) (lf 12819243183) (lf 990910679573102740) (lf 140754602934462)) (node (lf 47830433718279) (lf 104465886920854) (lf 68725987057741) (lf 3309867)) (node (lf 51131384569883) (lf 5704818693) (lf 12986944728738600452128) (lf 3408225))) (node (node (node (lf 4765048839) (lf 131952670539816) (lf 4765048839) (lf 4765048839)) (lf 12282290311) (lf 1712209) (lf 13651140118578578735154)) (node (lf 7674638256168252850316) (lf 132503030849705) (lf 1777753) (lf 3260675)) (node (lf 118207768879239) (lf 12819325083) (lf 123709890863261) (lf 3522871)) (node (lf 1302559) (lf 14430052551) (lf 1603345246266916932) (lf 3309935))) (node (node (node (lf 40134925950981) (lf 1966192) (lf 40134925950981) (lf 40134925950981)) (lf 828759099802173576) (lf 123709085573265) (lf 8523849851)) (node (lf 46731190542357) (lf 33538661834789) (lf 14564384969) (lf 3391763)) (node (lf 13745439023113) (lf 139100905971885) (lf 53332689936415) (lf 3342663)) (node (lf 1318945) (lf 119311039013063) (lf 68727060930605) (lf 3375485))) (node (node (node (lf 92919001325701) (lf 139653010145376) (lf 92919001325701) (lf 92919001325701)) (lf 12685025453) (lf 6107619411) (lf 140754468831420)) (node (lf 99516071190661) (lf 1499191) (lf 6376087635) (lf 3326241)) (node (lf 7969714099905612644488) (lf 105015642808479) (lf 122610245099679) (lf 3391829)) (node (lf 123705863954577) (lf 7315529805) (lf 16175194319) (lf 116557896908816))))) (node (node (node (node (node (lf 1106053) (lf 116558433779736) (lf 1106053) (lf 1106053)) (lf 1351717) (lf 15906513101) (lf 140203773255855)) (node (lf 110512261177481) (lf 15906218149) (lf 102762089264516544363790356) (lf 69826438225983)) (node (lf 117110136283269) (lf 11437512784544503578646) (lf 14967070875) (lf 3326247)) (node (lf 17044376608787) (lf 1144019321196298414) (lf 140202699514015) (lf 3359063))) (node (node (node (lf 11074183301) (lf 109961766567966) (lf 11074183301) (lf 11074183301)) (lf 30239724216359) (lf 100949364644900102929432590) (lf 1153054011731607728)) (node (lf 87420906365063) (lf 16040452263) (lf 103367511405016791359471638) (lf 17249067249)) (node (lf 47832447049751) (lf 12416639129) (lf 105181121517887267174711324) (lf 3375413)) (node (lf 85837127663781805736230924) (lf 117111747289221) (lf 141302345490593) (lf 3539297))) (node (node (node (lf 11208417415) (lf 1490998) (lf 11208417415) (lf 11208417415)) (lf 26940786663433) (lf 62127843418185) (lf 958517)) (node (lf 10134659219) (lf 132503030800529) (lf 53332287348761) (lf 3449251)) (node (lf 100615985488007) (lf 68723570860061) (lf 139103053652125) (lf 3326269)) (node (lf 86441664369572064459407374) (lf 14430036103) (lf 1630375) (lf 3457393))) (node (node (node (lf 79791760533807327459983364) (lf 123158724870216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1532077) (lf 123709085556881) (lf 2072701)) (node (lf 46732801187861) (lf 11363716796102272647188) (lf 123709622493337) (lf 3424537)) (node (lf 10330573015638421454868) (lf 34638576148511) (lf 52232641437727) (lf 3490121)) (node (lf 18143888220177) (lf 972891882211819656) (lf 139104396091565) (lf 3506557)))) (node (node (node (node (lf 1089541) (lf 139648178307096) (lf 1089541) (lf 1089541)) (lf 2751766533) (lf 15906611405) (lf 62129856946225)) (node (lf 7379454317793297612932) (lf 3288719399) (lf 102762974726248130400518164) (lf 14093884496544365527102)) (node (lf 17044108140563) (lf 105015777091751) (lf 68725987057755) (lf 3457321)) (node (lf 10404369013426501148690) (lf 1613893) (lf 1843297) (lf 3490135))) (node (node (node (lf 1105927) (lf 131951999451166) (lf 1105927) (lf 1105927)) (lf 100617059377319) (lf 14966972615) (lf 958515)) (node (lf 113811198713999) (lf 1450033) (lf 119311441649815) (lf 17248952545)) (node (lf 87421443301523) (lf 833265998702641304) (lf 139103053766869) (lf 3506485)) (node (lf 121506572181645) (lf 1630279) (lf 141302345375905) (lf 3457381))) (node (node (node (lf 1122313) (lf 131953610063926) (lf 1122313) (lf 1122313)) (lf 10920940892388331913224) (lf 53331750363153) (lf 7986667575)) (node (lf 15944596496403) (lf 1080961228892078224) (lf 48933972287513) (lf 3383707)) (node (lf 6715326495144419672198) (lf 68723570745373) (lf 53332690034775) (lf 3350935)) (node (lf 105014032031895) (lf 57729259986953) (lf 7047028777) (lf 3391859))) (node (node (node (lf 110510650499207) (lf 123159530176596) (lf 110510650499207) (lf 110510650499207)) (lf 3288703013) (lf 132505178546321) (lf 14020088513050675347516)) (node (lf 117108257235091) (lf 103916265447573) (lf 15101272265) (lf 3277083)) (node (lf 101715094462613) (lf 69823216672815) (lf 123710025195679) (lf 3244363)) (node (lf 10625473221738958618640) (lf 1695949) (lf 1957999) (lf 3408255)))) (node (node (node (node (lf 2483200005) (lf 1277980) (lf 2483200005) (lf 2483200005)) (lf 99517413531813) (lf 1695823) (lf 13577312605488510992432)) (node (lf 86321394720901) (lf 7449468967) (lf 120960776315028) (lf 141304358887615)) (node (lf 30238650343447) (lf 104465954168998) (lf 53332555767885) (lf 3195179)) (node (lf 837756402579759250) (lf 46734143692805) (lf 12986944728738600517712) (lf 3211615))) (node (node (node (lf 4764803079) (lf 116559507521576) (lf 4764803079) (lf 4764803079)) (lf 11342766215) (lf 14966972559) (lf 1007699)) (node (lf 82209907429036952849055752) (lf 11215841098488869093392) (lf 118761685827734) (lf 3195139)) (node (lf 100615985504407) (lf 8254873627) (lf 139103322218709) (lf 3424567)) (node (lf 8117414157133615939732) (lf 1468220762757849094) (lf 9445746396616225063072) (lf 3211631))) (node (node (node (lf 40133315338245) (lf 1736788) (lf 40133315338245) (lf 40133315338245)) (lf 828759099802173604) (lf 123709085573321) (lf 17181638840)) (node (lf 46732801122323) (lf 3959873587) (lf 123709622509769) (lf 3244303)) (node (lf 7896026205551489900678) (lf 139100906021045) (lf 69825498701911) (lf 3211591)) (node (lf 8191075032088930599054) (lf 99135754527523827993837576) (lf 7584194637) (lf 3449251))) (node (node (node (lf 84122371432581) (lf 138552827412566) (lf 84122371432581) (lf 84122371432581)) (lf 7315234853) (lf 5839167571) (lf 14020088509751603462204)) (node (lf 86321931657349) (lf 101167217803412) (lf 1794139) (lf 3490079)) (node (lf 119307280507017) (lf 105015911309471) (lf 123710025097375) (lf 3359055)) (node (lf 123705863954589) (lf 1679437) (lf 1648379043718479918) (lf 92368640737296)))) (node (node (node (node (lf 13221568645) (lf 139648446742556) (lf 13221568645) (lf 13221568645)) (lf 98967590600869) (lf 6375989319) (lf 141303419363505)) (node (lf 112711552966797) (lf 11879702671) (lf 1761367) (lf 140203706269886)) (node (lf 47832447000599) (lf 101717107974313) (lf 53332555702301) (lf 3326251)) (node (lf 33537319477269) (lf 11953868503918762827780) (lf 12986944728738332016672) (lf 3440993))) (node (node (node (lf 10134560903) (lf 138549740404776) (lf 10134560903) (lf 10134560903)) (lf 819750800968704134) (lf 53331750412361) (lf 1024117)) (node (lf 7674638256168252850312) (lf 132503030849681) (lf 53332287348821) (lf 3293443)) (node (lf 118209782161559) (lf 104466222637210) (lf 139103322218653) (lf 3178813)) (node (lf 52231030448159) (lf 118210990497927) (lf 1603345246266916900) (lf 3342703))) (node (node (node (lf 22541666230281) (lf 2064508) (lf 22541666230281) (lf 22541666230281)) (lf 828759099802157192) (lf 132505178595473) (lf 8389615707)) (node (lf 29138736029701) (lf 33538661720085) (lf 119311441666201) (lf 3211543)) (node (lf 18143619768329) (lf 139100905971869) (lf 69825498701855) (lf 3375433)) (node (lf 18144022470681) (lf 119310502125705) (lf 8389501005) (lf 3391869))) (node (node (lf 110511187370117) (lf 11879686285) (lf 5839151123) (lf 140754468700348)) (node (lf 117108257235077) (lf 34638307680279) (lf 8255135771) (lf 3227941)) (node (lf 7969822190145161576596) (lf 140200551833775) (lf 140202699612319) (lf 3424597)) (node (lf 88521223381137) (lf 6241755205) (lf 16175194287) (lf 86871619387416))))) (node (node (node (node (node (lf 1204357) (lf 117657945423896) (lf 1204357) (lf 1204357)) (lf 29140078370853) (lf 14027432077) (lf 1144046262788145326)) (node (lf 110512261243017) (lf 15906349229) (lf 102762974726248130400632852) (lf 14093884496544902529118)) (node (lf 7822122132367603810436) (lf 11437512780695877238806) (lf 122060556427418) (lf 3375401)) (node (lf 10404224882845128286226) (lf 1144019321196298398) (lf 9371954918371161194702) (lf 3408215))) (node (node (node (lf 13221666949) (lf 116558836432926) (lf 13221666949) (lf 13221666949)) (lf 30239321546759) (lf 14027448519) (lf 1153054011597390000)) (node (lf 113809185431687) (lf 16040583343) (lf 103367511432038939215052822) (lf 17249067233)) (node (lf 47832446984199) (lf 12416622761) (lf 123709890978005) (lf 3391797)) (node (lf 121506572230805) (lf 116561924391109) (lf 141302345474257) (lf 3375461))) (node (node (node (lf 13355901063) (lf 109963377180726) (lf 13355901063) (lf 13355901063)) (lf 10920940892388331929636) (lf 62128917192781) (lf 7852433461)) (node (lf 10403111059) (lf 1080961229026328744) (lf 48934106505241) (lf 3482023)) (node (lf 118208171532423) (lf 33538661785629) (lf 8265136760400524181660) (lf 3211583)) (node (lf 105014166282391) (lf 963883583378350214) (lf 15973531814) (lf 3482023))) (node (node (node (lf 79791760605864921497911300) (lf 131954818023496) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1532079) (lf 132505178579089) (lf 68727732019261)) (node (lf 46732801122309) (lf 93091568025196665124454420) (lf 14564368585) (lf 3473689)) (node (lf 10330573011789929414664) (lf 69823216705591) (lf 69825364418591) (lf 3539273)) (node (lf 53328528777241) (lf 972891882211803272) (lf 131957301805228) (lf 3539325)))) (node (node (node (node (lf 872488965) (lf 86871887822876) (lf 872488965) (lf 872488965)) (lf 3557138469) (lf 14832738445) (lf 62129856716849)) (node (lf 7379454317793767399558) (lf 4228259887) (lf 121510599237781) (lf 14093884494345342271550)) (node (lf 30238247673875) (lf 105015777091735) (lf 53332555816989) (lf 3506473)) (node (lf 87421711769747) (lf 46734412161093) (lf 53332690051105) (lf 3539287))) (node (node (node (lf 1006706695) (lf 138549069316126) (lf 1006706695) (lf 1006706695)) (lf 11745435815) (lf 16040714439) (lf 1007735)) (node (lf 113810124955783) (lf 62125695688745) (lf 122609976533143) (lf 1157564759124345056)) (node (lf 100615582834835) (lf 4228358203) (lf 121510733455517) (lf 3522869)) (node (lf 121508719730829) (lf 47834058006599) (lf 9445746397716005191888) (lf 3506533))) (node (node (node (lf 22541666164743) (lf 138550679928886) (lf 22541666164743) (lf 22541666164743)) (lf 101716705222823) (lf 62127843385361) (lf 17248755897)) (node (lf 29138736029715) (lf 3691421747) (lf 53332287234073) (lf 3178761)) (node (lf 7895918115861830975622) (lf 11658617006051033448476) (lf 69825498701915) (lf 3547567)) (node (lf 122606218076311) (lf 44535120437257) (lf 62129453998121) (lf 3473779))) (node (node (node (lf 92919001325703) (lf 138552693194836) (lf 92919001325703) (lf 92919001325703)) (lf 4094042157) (lf 132506252353681) (lf 14020088513050675216444)) (node (lf 99516339626131) (lf 103915996881045) (lf 15101272217) (lf 3326235)) (node (lf 101715631349911) (lf 69823216672799) (lf 123710025162959) (lf 3260747)) (node (lf 10625756950164884652048) (lf 1794253) (lf 69826572574799) (lf 3441023)))) (node (node (node (node (lf 9463472261) (lf 109961632350236) (lf 9463472261) (lf 9463472261)) (lf 95119098552453) (lf 5436465223) (lf 13577312605488242360368)) (node (lf 95118293082253) (lf 7449600047) (lf 118761551593620) (lf 140754603065566)) (node (lf 47830836387863) (lf 104465954168982) (lf 68725987057749) (lf 3244331)) (node (lf 981886983952621714) (lf 4899512325) (lf 106389051217826615441096736) (lf 3318163))) (node (node (node (lf 2617368583) (lf 117659019165736) (lf 2617368583) (lf 2617368583)) (lf 12282355879) (lf 16040714383) (lf 1007667)) (node (lf 6493974569610265067656) (lf 11216124826914795126800) (lf 999917878962077846) (lf 3227907)) (node (lf 118208171548823) (lf 12819341499) (lf 123709890928797) (lf 3473719)) (node (lf 8117414157133615939724) (lf 118211393167559) (lf 7046996005) (lf 3244399))) (node (node (node (lf 22541666164741) (lf 1753174) (lf 22541666164741) (lf 22541666164741)) (lf 792726454291169416) (lf 132505178595529) (lf 1769656)) (node (lf 15944596496389) (lf 3691405331) (lf 15101272279) (lf 3293455)) (node (lf 1253401) (lf 139100906021021) (lf 53332690001951) (lf 3227975)) (node (lf 8191210140627843104910) (lf 99135754527527676485877768) (lf 7584194605) (lf 3187075))) (node (node (node (lf 92918464454789) (lf 139652339056726) (lf 92918464454789) (lf 92918464454789)) (lf 7315365933) (lf 6107603027) (lf 141304224522429)) (node (lf 99516339658901) (lf 103366241058964) (lf 6376104027) (lf 3522847)) (node (lf 101715094446217) (lf 140200551866551) (lf 140202833862815) (lf 3293521)) (node (lf 88521357598865) (lf 5436448837) (lf 1648386740299874350) (lf 1179664)))) (node (node (node (node (lf 10000375941) (lf 92369580261406) (lf 10000375941) (lf 10000375941)) (lf 94569275629700) (lf 7449731143) (lf 1153054011731837136)) (node (lf 918828892453707908) (lf 16040468655) (lf 103367511432038939215151174) (lf 17249067261)) (node (lf 47830836371475) (lf 12416639157) (lf 68725987057693) (lf 3178801)) (node (lf 51129505521685) (lf 117111747322053) (lf 12986944727638820388896) (lf 3473761))) (node (node (node (lf 11208302727) (lf 1474612) (lf 11208302727) (lf 11208302727)) (lf 1384489) (lf 62127843434569) (lf 8389566549)) (node (lf 7674638256168252833928) (lf 97318390276241) (lf 48934106603593) (lf 3326211)) (node (lf 100615985488019) (lf 1548349) (lf 139103053717709) (lf 3244349)) (node (lf 52231030431767) (lf 13490512007) (lf 1603345245998186532) (lf 3375473))) (node (node (node (lf 40133852274697) (lf 2080894) (lf 40133852274697) (lf 40133852274697)) (lf 385069) (lf 123709085556937) (lf 8389615675)) (node (lf 46730922074117) (lf 11363464594523139899412) (lf 14564384921) (lf 3277079)) (node (lf 18143619751945) (lf 139100905906333) (lf 69825364451415) (lf 3408201)) (node (lf 53328528793629) (lf 972891882211819716) (lf 8389500973) (lf 3416479))) (node (node (lf 110512261111941) (lf 15906250925) (lf 1744981) (lf 139104060407996)) (node (lf 99516339626117) (lf 34638307581975) (lf 104576584825608357357961242) (lf 3211559)) (node (lf 7969822190145161576584) (lf 140200551833759) (lf 140202699579599) (lf 3473749)) (node (lf 123705863938201) (lf 7315497029) (lf 17114718415) (lf 100065759117336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21f637287d50f39 0xd6417c487f8b32 0xbe210dc0ff0436 0x1a2a440c0ff0432) (w 0x192c1b788838cb6 0x221e23a84a2910b 0x222614082830361 0x222e33586350905)) (q (w 0x1b1436387e10efe 0x17242e087ab0f5a 0x1a2a363c5d30726 0x1ea2446c6310c6a) (w 0x22463e0888f8fbe 0x128625386310941 0x129e37086cd0f0a 0x155c262889382d2))) (q (q (w 0x191c07082e2912b 0x15fc2584897859e 0x226e3f587849133 0x227e250889d8eba) (w 0x1b84450c7eb0e61 0xb3c0b283051147 0x2212453c0e1114b 0x1f7c3ee48a98aba)) (q (w 0x19ac456c79b1157 0x146c458c599115f 0x13040b248b38bba 0xce40cb48b5823a) (w 0x1b8219cc1b30372 0x5a425188b79136 0xc1245cc05f098e 0x1ce445dc68b0c6e)))) (q (q (q (w 0x1e3436286c90fde 0x18e425148bd8f12 0xb3c18248bf8c66 0x1fa2461c1251183) (w 0x231e3ed88c58fd6 0x19242b3866f0d16 0x4cc00548c98cb6 0xe8c24b48cb825a)) (q (w 0x1f02467c105119b 0x36417148d19156 0x2356195883091a7 0x216246bc3270cad) (w 0x236e42e88d98d56 0x237642984e710a9 0x1e1446fc7eb0ef1 0x238e34f885c91c3))) (q (q (w 0x1f643b548e590be 0x23a63f5879891cf 0x23b62ce88eb8fd2 0x1f2e36687cb0c75) (w 0x23be351835b0cf9 0x1ca2478c69f0ca1 0x7e441148f38faa 0x1c9247ac17f10b2)) (q (w 0xdfc18b48f79142 0x23ee3ef877a91f3 0x23a43c248fd8f36 0x1e863d187a091ff) (w 0x63627e83350319 0xcd642f88f91089 0x200227ec3bb0969 0x1f543be48d591aa))))) (q (q (q (q (w 0x24062b984b291f3 0x127c481c6350d0d 0x241e1cf8492920b 0x12de2c183bd096d) (w 0x24260bf81f11029 0x126a094c6dd0251 0x11a42da46dd873e 0xba431682de9217)) (q (w 0xba63f587be85bf 0x1672378c6c90de1 0x1e5c3b8490d8f32 0x243e13083eb0e36) (w 0x2a488c2310631 0x108c482491381e6 0x18ac24644218842 0x1b0438e4423890a))) (q (q (w 0xd7433e448584c2 0x24162a184948e3b 0x2456297854107e5 0x245e1f1840107c9) (w 0x1c9a48cc27904d1 0x178c340491b8fbe 0x1e8c396491d8a8a 0x2486172891f8f02)) (q (w 0x1f1c3bf49238912 0x16fc24489258f5a 0x24a647e859e924f 0x171a495c3bd0969) (w 0xd74179492d8466 0x24c61bb8268925f 0xb9e17386390915 0x1e02245c9290919)))) (q (q (q (w 0x191c491448d8f46 0x24d634f86529267 0x20aa49bc3270ca5 0x1a0249cc1ff03e2) (w 0x1984345493b8ba2 0x24fe29883f2927b 0x9824a0c6390911 0xba43f4471b8e36)) (q (w 0x96a4a1c68905d3 0x14f438e4945846a 0x252620483f2928f 0x6924a5c88d0945) (w 0x4bc00541a58a3e 0x23cc3f0494d8272 0xd2c33782e311e7 0x253e32080d90a3e))) (q (q (w 0x19ba4a8c7d50fc1 0x147c337495391e6 0x1b762a086dc92ab 0x5ea4abc0ed0015) (w 0x7a42cd49598106 0x25762f5862292b7 0x1c9c4afc7df0e11 0x258e080800a92c3)) (q (w 0xd2c28f895305c1 0x31400549538c82 0x259e11f88d492cb 0x17d41f588e70f69) (w 0x25a6196865691cf 0x1fbc4b5c7d50f11 0x25be3ea876092db 0x25ce1eb89718f3a)))))) (q (q (q (q (q (w 0x1f5439a49758b3a 0x1a2c18187358fde 0x25e63e986b692ef 0x9a24bdc0030e2e) (w 0x1f54385497d86b6 0xd544be470b8f86 0xc4bc876c86ab 0x22bc2ca497987d6)) (q (w 0x25f6456866e915f 0xc1a474c8e90e61 0x127a366c6cd0e62 0x2606324897f8aaa) (w 0x260e3bd87df0ebd 0x26160c985310a0d 0x9a24c3c2cf0605 0x24fa4c4c35706be))) (q (q (w 0x23ac345493f8a8a 0x75419d83849317 0x22843ae41d583b2 0x1afe36086be870b) (w 0x1b0636187a90b75 0xbcc1ba828104d1 0x1e323d4c31705ea 0x263639c878d8f46)) (q (w 0x24ba4c7c0ef05e5 0x82c123499181de 0x24ba4cac5cb1327 0x394243499781fe) (w 0x25da4ccc6470a32 0x196c325855d06de 0x2676225859c9337 0x16fa456c8ad0b3d)))) (q (q (q (w 0x194a4cfc20b0b9a 0xe4c42949a192ce 0x269647e85989347 0x1df436287e10cd5) (w 0x193424f49a7890e 0x26ae2e9884c9353 0x167a4d4c4751351 0x11d424349ad8896)) (q (w 0x25f64be8598935f 0x26c6312827f0c3d 0x19424d9c8ff0b31 0x193446149b589a6) (w 0x187c4d885ea9187 0xa64127823c936f 0x26ee4c683069373 0x26f608e82cf0942))) (q (q (w 0x1d9244ac1171129 0x1c3e38787658f46 0x5ac375c6cb0dd5 0x2706228859c937f) (w 0x1f824e1c3930905 0x18d424349c591f2 0x1b243f087810cde 0x1b26394872d0d8a)) (q (w 0x1ade35c86b70005 0x1b2235cc33f112d 0x1df424346c98c7e 0xb8c3f086390d8a) (w 0x1b1631f86c90cde 0x192424388e112fd 0x257c3bd472988ea 0xe4c2e684230492))))) (q (q (q (q (w 0x1e0603188528efb 0x187a43fc87f02d5 0x10142f5495f8876 0xf524bfc6210c4a) (w 0x174c43349c78b9a 0x272e02e81689393 0x1ef24e6c063138d 0x1b2c38849cf890a)) (q (w 0x1cee365873a8e23 0xf5a4e8c22f04d1 0x274e031844b0b9e 0x275607082cf05c9) (w 0x982365c6cb0e5d 0xc7c17a472f92f6 0x275e4b8859e92f7 0xb8a4ecc6a510bd))) (q (q (w 0x276e31f86c98d92 0x269a38bc71704c1 0x277631f862f0c62 0x1f6c24386350cd5) (w 0xfaa4efc63f0ef2 0xd4c134476d8eda 0x278640a835386b2 0x1f7424186350cdd)) (q (w 0x1f123eec6c30ef6 0x278e3cf87c58f8e 0xf424f2c59f0c32 0x17242cf89e792e2) (w 0xf424f4c44b0726 0x141a4f5c3930b92 0x1b8a4f6c57d0326 0x5ac393c7270fbe)))) (q (q (q (w 0x27c6447875e93df 0x87617582810439 0xbca4f9c94105c9 0xa0417949f5804a) (w 0x191c07082e493ef 0x4541b788a693f3 0x1f1c3b149fb8c96 0x12224fec6e70ec7)) (q (w 0x78c4fd49ff9306 0x280604a81b893f7 0xc5a501c31f05e1 0x4541844a05863e) (w 0x18c4184a078c96 0x282e0f388149413 0x1b8a506c6370d15 0x14542414a0f91f6))) (q (q (w 0x1acc35880029423 0x1ace4fd882e8d63 0x121a503c36f140d 0x91a361c6c30ef6) (w 0x226c392477b8e12 0x1c363e3870c9427 0x79c2cc4a158dce 0x28664dd84a4942f)) (q (w 0x27e250dc10b0941 0x283c0b24a1d8d96 0x4640b44a1f890e 0x22560f188949443) (w 0x1b92511c19307e5 0x11d44c046e58faa 0xc243198300944b 0x1a1a184c3630603))))))) (q (q (q (q (q (q (w 0x139c1e34a278c6e 0x28ae02c816a9453 0x28b629f852d07e5 0x112c2e489e70b39) (w 0x28c6307859c945f 0x23924dec64d1379 0x139c32b4a338cca 0x28de3cc8598946b)) (q (w 0x5a251cc6390949 0x1a0c3574a3b80c6 0x28fe06e816a947b 0x290610585cd0491) (w 0x19ba521c18f0369 0x1672522c2e30c6e 0x5a2523c4a111fe 0x237432b4a4993fa))) (q (q (w 0x29363cd859c9497 0x3c4527c18f0191 0x2114119883094a3 0x19444da8a2894a7) (w 0x32c4df87a49453 0x1cb452249bf8b32 0x20fa522c6410fca 0x295e32b8a558652)) (q (w 0x29543294a5989d6 0x191c28c872894b7 0x206e28c881a8e53 0xc9452ec4df0cad) (w 0x298603a80b894bf 0x195a394c0e50e51 0x13c432b4a6389d6 0x1cc43f5870694cb)))) (q (q (q (w 0x299e35486248e63 0x266250cc64d1431 0x24a623a85191252 0x19041a580e50d91) (w 0x1f6438a82608d93 0x273e4e785f48e2b 0x273a534c5d30cd5 0x182c1a18419052e)) (q (w 0x1654343888304ee 0x1e643f7866b0cde 0x1e243f587d50fb6 0x19043248a250f0a) (w 0x298a3c2c5170cb6 0x15543c247898656 0x28961958a648f0b 0x29ae2ed83490cd9))) (q (q (w 0x2a536c8ff0b29 0x21c0c04a6f80f6 0x195a538c4f10656 0xca432b4a738656) (w 0xa06140836094eb 0x194253bc3250ca5 0x13bc3284a7989d6 0x23de47b82e294f7)) (q (w 0x216253ec4ed0ca1 0x135c3284a7f89ae 0x2a0e18f86529503 0xf52542c4ef14e9) (w 0xe4c266824b0e1e 0x2714241470f80c6 0x91a543c3930cea 0x148c3644a898e22))))) (q (q (q (q (w 0x2a2e27986568d93 0x29c2546c7eb0f4d 0x4d418b4a8f83e2 0x148c3624a91864a) (w 0x1eac2de4a938696 0x16f254ac7e10faa 0x172c10586410f4e 0x10143104a978ba6)) (q (w 0x134c32b44058c4a 0xf041dc84f29533 0x173c031824a9537 0x250e4a18614953b) (w 0x121a54fc0a90179 0x2a343f44aa18a46 0x2a8e1748616951b 0xe22552c6ad0ca5))) (q (q (w 0x53a553c26304ca 0xf62554c007000a 0x25443d549839306 0x2aae2e0866d12a3) (w 0x12c21b0c33706c1 0x27d45014aad8ade 0x2abe2b584b093eb 0x121a558c1430969)) (q (w 0x1fe2470c88711c2 0x12223fcc06300ba 0x2ad64d18ab38c86 0x195a19ac3351045) (w 0x45c19a4ab789da 0x27f40b143358216 0x12418c4ab987ae 0x81417c4abb808e)))) (q (q (q (w 0x2afe2178606957b 0xf52560c9f107a9 0x1f543e14ac3913a 0x60400d82f4958b) (w 0x159c4424ac781f6 0xd2c29182e69593 0x117c2da42e781ca 0x1f543d54acb8a72)) (q (w 0x1f5649285ba8f57 0x23223f4c8df0fd1 0x19b2464c34b0a46 0x174c55548df8ba6) (w 0xf3c2e049258726 0x17044a886729557 0x1dfc39582e6959b 0x2b3e277865485cf))) (q (q (w 0x5f23d6c7c70f59 0x19623e3c17f0032 0xcdc14046598d5a 0x1d82140c2f505e6) (w 0xf6430c8761958a 0xaaa562c061089e 0x8dc18a4ad18152 0xcf60c8833c95a7)) (q (w 0x16fa4b6c96d110d 0xa6c48c4ad5871a 0x159c4b68ac89233 0x18624b6c64d024a) (w 0xf62468c66b11a2 0x113c1ec4ad7871a 0x1afe35f800295b3 0xf62468c65b11a1)))))) (q (q (q (q (q (w 0x8ec18c4adb80c2 0x2b7e291881c95bb 0x24c2570c3370711 0xa9418a493186fa) (w 0x2b8e1be8699054b 0x2b9618b82a10631 0xbd2570c31715c2 0xcfc55e49f793ee)) (q (w 0x2b9e4988316957b 0x2b82574c5d10cfd 0x2bae1798ae50f52 0xd52576c0ab0871) (w 0x240a84ae395c6 0xdf4569415182aa 0x2bbe022831482ab 0x2492578c37b15a5))) (q (q (w 0x12fc44349258c7e 0x191c0728aa095e7 0x238623a88e095eb 0x125a464c6411191) (w 0xacc42d4af7803a 0x249632d892495f3 0x196237bc74f0ded 0xd8c34d4afb89de)) (q (w 0x1a6a57ec637060a 0x220a57fc26906f2 0xa0c10f4b018ace 0x51c25b42838042) (w 0x25160398944896f 0x27d24eac64713a9 0xc8c32b49f5863e 0x2c1626d86569607)))) (q (q (q (w 0x274a4cfc645133d 0x18fc55049d3899e 0xb9e31f82e69543 0x22f2580c6491601) (w 0x47419a48bd8c96 0x2a4e0728a92866b 0x24a2583c6451529 0x17244924929897a)) (q (w 0x22ce31e88b2924b 0x1082363c63d0d8d 0x13244f444218ac6 0x25de325897693d3) (w 0x1e12387c5cd0e1d 0x18fc4d34785897a 0x2b3631e8acc934f 0x2bf2562c2b31589))) (q (q (w 0x2b943d44afd8c5e 0x1af635e80028f53 0xa35ac6b50005 0x1b6c06140038d76) (w 0x1aee38982608187 0xfaa130c71904c1 0x1dac1f546db8ed2 0x1c663b783ea8e27)) (q (w 0xfaa3b4c77107d5 0x1dd421243eb8ee6 0x13fe3c884fe884b 0x18ea3b5c7cd0c75) (w 0x1f3c31d476f8fa2 0x1bce3f586f28c77 0x13fa212c7eb0849 0x1f7c06144ff8fd6))))) (q (q (q (q (w 0x1dae3ef876a8187 0x1bd2374c7a30dd1 0x1d3c36c46f58f46 0x1d3e3eb87528db3) (w 0x1b6a35dc7d70d75 0x1f6435a46db8fae 0x1c4e3ec87128d6b 0x1bf2368c7d30da1)) (q (w 0x1f4c38046fd8fa6 0x1d4e3e987568e03 0x982001c7b90005 0x1ee438c42618f72) (w 0x1b5e3cb86d68e33 0x1dda3abc7970eb1 0x1e5c35e47598f2e 0x1da63cb87688d7b))) (q (q (w 0x1bba3a5c74d0e95 0x1d3438246ef8e9a 0x1d163a687448e0b 0x1ca237dc74d0df5) (w 0x19242104729897a 0x1d362e78ac48843 0x17023b8c20b0b79 0x82c2df47738416)) (q (w 0x1dde1d1800a8eeb 0x1dd23c8c01b043d 0x19b23bac645111e 0x82c2e585d3152a) (w 0x18f446f47978c82 0x1fcc39d83048f47 0xa0614083148f73 0x179c3e6c2870cf9)))) (q (q (q (w 0x1f4614d82c88f9f 0x7043d1819b0cd5 0x1fcc3f686f71156 0x196c2b3836f1592) (w 0xffc48747d38ba6 0x1f5e2de85bf04e2 0x1a5c34d82a70705 0x11f41d886b68fb3)) (q (w 0x21a23efc4a30942 0x1f3c33c47eb8726 0x1f4e31e87d28f9f 0x186246fc8bd110d) (w 0x174228824d0e16 0x1eb42de4ac58566 0x172c170872b1613 0x18dc2e9820b0c8a))) (q (q (w 0x133c4d647978f2e 0xe763a8839c935b 0x1d4617c82830371 0x18f4585c88f0b79) (w 0x11e423b8978961b 0x2c4606d8422961f 0x122a589c44b07b1 0x108a58ac51901b6)) (q (w 0x2c660b58b17941e 0xf6258dc51901b6 0x111c4f249d793ae 0x8142df4b1d8baa) (w 0x190c21180cb05f2 0xb8a58fc8fb111e 0x250648d88fb1282 0x1b16362863713b5)))))))) (q (q (q (q (q (q (q (w 0x24f24edc10f0d6d 0x111c1f54b218a9e 0xbfc0b34b238882 0x19843434b258496) (w 0x2c9e2c8860f1646 0x2ca60dc828305ed 0x1a143b485d50c25 0x2c9c2ca85590a9e)) (q (w 0x2c9e1b384850e36 0x90434585590fad 0xc14180863705aa 0x2ca42848b271642) (w 0xabc11f80cb02b2 0x183c34747d78562 0x9141804b2b8b22 0x15442cc424582ce))) (q (q (w 0x5a417f824a8aa3 0x2cbe16a872e965b 0x2cc630b86850b39 0x83411380d10e5d) (w 0x9341258b250412 0x26162bd8984964b 0x3bc0c781410191 0x1c443758b2c9667)) (q (w 0x1e943e48b30965b 0x25e2596cb2d1663 0x121a59ac20d0baa 0x17bc59a4b378b1e) (w 0x2ce65878482966b 0x92c10685b9044e 0x1afa59dc643049a 0x5a406f80d10232)))) (q (q (q (w 0x3440b24b3d82d6 0x13c35f4b3f821e 0x2cfc59e8b4180ae 0x14542ac83ea967f) (w 0x2d0e591859f0b3a 0x16625a2c4cb167e 0x142c2a78b2111d6 0x17542f783ea968f)) (q (w 0x1e7c3e286190c2e 0x132c59f8b451646 0xb5408783049693 0x89c11284850d7e) (w 0x934125820d0412 0x2d3616b83049697 0x2d045a54b4f821e 0x2d0c3868b41969e))) (q (q (w 0x1b9c37288a10f3a 0x120a372cb490dc2 0x153c2cc4b498a16 0x142449d4b4b8a16) (w 0x142c2a84b518c32 0x34408681648aa3 0x121a5a9c6bf021b 0x1e6447d88c5111a)) (q (w 0xc125aac5990f36 0x228424386390c62 0x59437186e111f6 0x17b430b4b57822a) (w 0x2d6e31c830496b3 0x2c8a5a1cb4b1685 0x2d4e265855116a6 0x2d763fb81f31029))))) (q (q (q (q (w 0x1a3a5afc1050015 0x2d025b0c36f0aba 0x2d061f5873b0e22 0x150c5b1c1030929) (w 0x1036206867c96cb 0x241a5b3c3b71131 0x41424a4b698a7e 0x2db606686bc96d7)) (q (w 0x2cae2c98b271655 0xfac2f78ae90c25 0x121428485150a16 0x2ba65958367164e) (w 0x243a593c6370605 0x16542f786630a2a 0x2cae590868f0d16 0x2dbe031839307b1))) (q (q (w 0x2cba5b8c227060d 0xc0418280df044e 0x2fa122cb4f048a 0x25403c83f308b2) (w 0x2dce223859e965f 0x5a21b4c3690d15 0x276a5bac04f0226 0x52441149db8232)) (q (w 0x2de61dd84b096ef 0x28c45b04b7b89a2 0x4541824a318aba 0x2cac2c7842296fb) (w 0xabc3258ae90fae 0x76c32184cb0562 0x4541b782448faf 0x23143704ae98c96)))) (q (q (q (w 0x1cec46288ba96ff 0x1e8a45dc7a50f32 0x1cf41a74b818cb6 0xccc5c2c6bb1707) (w 0x2e262e98b0c970f 0x2e2e06f80d10d6d 0xc1c2438717044e 0x2e3631b86350cbe)) (q (w 0x2e34337832f1709 0x153c5a04245848a 0x185c2ca85ef0d0a 0x2d0636d8b828d0b) (w 0xcbc1b982610e91 0x19d45c3866a8e93 0x102c01183a89707 0x2e1e08181b90932))) (q (q (w 0x214c08184d10929 0x51c4954b8f902a 0xd1432f866e9257 0xa3c14886889723) (w 0x2e5606d88149727 0x2e5e36d87b30bc1 0x2e4a5ccc2050491 0x2c9e147828d164e)) (q (w 0x1c7a5c9c5f50d0d 0x2e6e15b871f8d76 0x12ca40ecb651039 0xdec5684b9d89a2) (w 0xa3c146830095a3 0xa3415b4245848a 0x16e435a82490e42 0x43c08c84230736)))))) (q (q (q (q (q (w 0x9c4122815d02b2 0x2e7e1478302848b 0x2e862ee83990d81 0xfde2ee83f70b75) (w 0x2e8e411858310bd 0x2e9602b80df02d5 0x1e4c06880cd0a49 0x14963b687190d6e)) (q (w 0xc1c08c810f0d69 0x2e6c15b82d50e42 0x1e4e5c788548e33 0x1a1a5d3c06307ad) (w 0x10662ac859d0832 0x2ea62ef826f0cd9 0x2e1a5d5c43d07ad 0xd745b281f309a2))) (q (q (w 0x28860278a2083e7 0x7ca00ac0150491 0x15c12641f38a86 0x134427e4b87841a) (w 0x2d7e5af8854975b 0x2ebe0b58a150499 0x17d25d8c5f90b8d 0x45418347b78f6e)) (q (w 0x2ed65b383f29767 0x2ede24b84090a91 0xd6e1ad85e50cf5 0x134429785411769) (w 0x17ec1e08438976b 0x2ee62c080ab08ba 0x15445ba810d12f1 0xd9c1a74bbb974a)))) (q (q (q (w 0x25c64b883d8977b 0x17444af4bbf8b3a 0x52c25a495f8bda 0x1a6a5e1c3bd1783) (w 0x2f16350835b1262 0x120a4b9c9730b3d 0x18bc3464bc788ee 0x1d8c1ec468d8d1e)) (q (w 0x9b42de468f8dce 0x2f2631e827104db 0x2c9c15b4bcb911e 0x1d7439d8bcb118a) (w 0xade32587670ebe 0x17d2593c39707a9 0x28434886d70f76 0xc1401b82250c6e))) (q (q (w 0x228446281c3140e 0x4540b486e10de6 0x16ea050c64b06de 0x228c503469192a2) (w 0xf9236bc11502d2 0x1cd445446f38776 0x91459d47bb940e 0x23ec31e8ba10d82)) (q (w 0x10241d442459156 0x3cc4a8c495092e 0xa9c57f4a07800e 0xd6e1ad869b0d2e) (w 0x1adc59f88a3169d 0x2a6259dc76d07d6 0x1a944da4b3f863e 0x2f363528a829797))))) (q (q (q (q (w 0x265c1ae821f05e1 0xbc44fa821e932f 0x17f42e34bcf863e 0x2f4e32b84ad17a3) (w 0x280a5eac5d10d81 0x9225ebc205067e 0x32c102816b142a 0x12c4023814c97b3)) (q (w 0x2f6e2698a070966 0x2dd40868ba50d6d 0x125c1c683d497bb 0x2c37381050ec6) (w 0x42c0a383ad02d2 0x134c50384b30962 0x1c345cc897a97bf 0x5a400586e701fe))) (q (q (w 0x42c0a581430446 0x2e6618f8317062a 0x15745f0c65b12f9 0x27dc19f893110be) (w 0x145c58c80cb05e6 0x2f14553899697c7 0x190c4118be310ba 0x2f625e2cb1b102a)) (q (w 0xc643d482f10446 0x2f141bd814913c2 0x268c58d88151732 0x173459f831f10aa) (w 0x1e04429823f108a 0x2b845538bce978b 0x2cfc42a4ae1940a 0x2f8c4cb885c97b3)))) (q (q (q (w 0x20543218823154e 0x14240db49979636 0x9a4065809d1632 0x7443d483f313c2) (w 0x16041bd83750392 0x2e644cb81490af6 0x268c2e68b1b102a 0x8fc18f8bd9179a)) (q (w 0x252424b409d90a6 0x27442241c9892a 0x1a5a04ec781178a 0x265e35289498bf2) (w 0x2e660b488a30601 0x153e2ac854f0ed9 0x21542e68bdf17b5 0xbec3c0815710a6))) (q (q (w 0x36c5aa4bc5813a 0x11dc5a44bcd8a32 0x2f663ad83b49693 0x10f422180df1675) (w 0x192c5a389d71632 0x17ec1e085c69677 0x1de40c384fe97c7 0x120c37683eb0a9e)) (q (w 0x2c3c00186bf0d6e 0x177c38c824a830f 0x1b9c36088a10e1a 0x61c51086e30dc2) (w 0x10f422180d101be 0x196c4eb8b19089a 0x2c6c2e686430a2e 0xdb41b386d70c96))))))) (q (q (q (q (q (q (w 0x113428489d6830f 0x1aa45dc87f70cfa 0xd744c2891d07e6 0x18240c3885d0d52) (w 0x208c58d88150b9a 0x1aa438e41878dae 0x142428b885d09ff 0x2e6408c86d79676)) (q (w 0x17344cb885f030e 0x16fa0c3cb1b102a 0xed43aa87150412 0x1d8c5b783d5087a) (w 0x5a437186e7111e 0x1734321836705fe 0x217c36b8227044a 0x20540c38227132e))) (q (q (w 0x214c4d185cd1636 0x61e04e8781178a 0x124c24b8509137d 0xeb44e342ff89a6) (w 0x51c37384b50ec6 0x134c24a46d782d6 0x26fe5e5885e8e33 0x72406586d716bd)) (q (w 0x284411857b0b02 0xe345df844d087a 0x214c2e6854b05fe 0x26fc42a84d3140e) (w 0x2743c0860910aa 0x2f5430f46d7830e 0x1d8c1ec843b0bf2 0x4540b486e30dce)))) (q (q (q (w 0x190c42f8ba30d4a 0xd7448e461f8b9a 0x288459c491d8d52 0x1e6c06f86eb11f6) (w 0x145c2cc8b190f4a 0x16041f9891d10ba 0x110c05088230af6 0x18245df844d087a)) (q (w 0x28658d88150a96 0x26fe2bd858107e5 0x190c2e680a10c3d 0x61c36b88531346) (w 0x214a04ec781013a 0x27604e80a1899e 0x20b20c3c69f0cf5 0x1b9c3b189d317be))) (q (q (w 0x12cc1d6810b02d2 0x2f6a30fc4d30962 0x5a236bc157167e 0x2f7c36b49c7942a) (w 0x2b944f082f28daf 0x5a40b5810b0196 0x2dbc58d87670dd6 0xc7c36b88551346)) (q (w 0x214c42285cd0896 0x1b5e04e878110b6 0xbfe17f838d177d 0x173442d88550896) (w 0x2efa510c78110a6 0x288442d89a30896 0x152c3c088530b9a 0x1a6a36bc09d0dae))))) (q (q (q (q (w 0x2f540c34a218d3e 0x2f6c0dd861e9673 0x1c720ddc5cd02ae 0x142428b885d11ca) (w 0x1d8c3cf89d71686 0x1bac59e844b07b2 0x2c6c1ec88150ece 0x216c42a89a30896)) (q (w 0x17343c082fb0376 0x6ee04e86d710a6 0x216a30fc5090b31 0x152c17f409d813a) (w 0xe4c5df42ff8896 0x27422582ff10aa 0x214c2e681bb0a96 0x10bc34e409d8f02))) (q (q (w 0x276050809c8377 0x41a050c4490b3d 0x21f42ce41ab8356 0x5a2217c16b05ff) (w 0xf1425a444985fe 0x2e23c0c1470daf 0x25400e80ab084e 0x26fc1d483f30962)) (q (w 0x125c38c84090a5e 0x91258dc4d30206 0x1d7c39d86eb0e22 0x16442ac83d90ece) (w 0x133c2e681eb03ce 0x916325851700c6 0x27324b8c9710b29 0xeb4390870f056e)))) (q (q (q (w 0x2c3c2588713044e 0x108c24180df08ee 0x2c9215bc6430b9a 0xd9c1b685df1736) (w 0x23143f0868b0cd6 0x1de447c86eb0e22 0x10f422182b70f06 0x2114325824512e2)) (q (w 0x7ac16c831f0c9e 0x190c03184cf0b9a 0x217c32d85170c12 0xade354885d0d4a) (w 0x52457289e1163d 0x9141ec88450ebe 0x208c0f382d90b22 0x18c26785cd03c6))) (q (q (w 0x8143be470f8a2e 0x278411180cb05e2 0x52457283190f52 0x177c1378acc8e43) (w 0xdb45928b9b0412 0x1c243f6868b06ce 0x9be325865b0dc6 0x9bc58f833f0fb9)) (q (w 0x79c3878721108a 0x17340f1882303d6 0x145c3218063099e 0x1d145de89768e1f) (w 0x11dc58783eb044e 0x120c2ef80df0c72 0x1f74360843d0846 0x25c41fa88fb0efb)))))) (q (q (q (q (q (w 0x21142a589bf04de 0x196c387831f056e 0x1a9442e885f0a2e 0x79c16c86090d52) (w 0x17340f1882303d6 0xade3218063099e 0x1c3e32185d30d81 0xc7c42287d70d09)) (q (w 0x120c58f85d50c62 0x23ec39d86430d82 0x1c3c42e835d111e 0x2cd42df46859416) (w 0x11e401686870b76 0x122400586310c6a 0x142c59480cb01fe 0xd7434285090b1e))) (q (q (w 0x1f0c387885d11ca 0x23ec44788c50f3e 0x1d7c3ae876312de 0x216c22583d90ece) (w 0x21544d18643056e 0x133c0318b331636 0x214c41187f70b9a 0x78c0ed823f1416)) (q (w 0x1fda15bc09d03d6 0x76c50588231636 0x265a360c1eb03c6 0x78c3eec85f1746) (w 0x23ec5d0877c92ef 0x196c122826f12e2 0x17340f581e70a2e 0x18c26786430726)))) (q (q (q (w 0x24745dc83f2848b 0xb64122885d130a 0x1fdc0f188231416 0x2172122c60903d6) (w 0x278428485170cfa 0xc7c0a48ae50e42 0x916122897684df 0x1a12390c6431671)) (q (w 0x1c8442f87d716a2 0x1e7c3e1885d06ba 0x23ec447870f118a 0x1d743b1896f0e76) (w 0x112c5b787670ebe 0x9bc422824510b6 0x17341c984cf00c6 0x282c429882310aa))) (q (q (w 0xadc36081e303ce 0xedc1f9409d813a 0xbdc14181b0848b 0x114c3ac871a84df) (w 0xb542ee85df0836 0xc140e1866b0b36 0x1cec37b88ab0f42 0x8943f987ed0fe2)) (q (w 0x18f432d87bb110a 0x192c1b781150aba 0x142428b8792856f 0x182442e83c9056e) (w 0xc7c35489d9108a 0x2e3a20dc09d1046 0x114e1e48815176a 0x1634229881d0d5d))))) (q (q (q (q (w 0x2d9440a445389b6 0x163422986830d5e 0x1bac5ee445389b6 0x1a165c187170fce) (w 0x1104371879b1775 0x82458e89e51712 0x172c28b84cb0562 0xdac34246c18ba6)) (q (w 0x2d4c2cf468586ca 0x1f9437587a116ea 0x2c8a390c4cb0fce 0xabc1a789e50e8a) (w 0x19ac5c1865d0666 0x2d5c06f87210cea 0x172c2e986c10d0a 0x215442d84cb0a2e))) (q (q (w 0x1a7c422885d0c7a 0x28c45bf8b448667 0xdbc265864b168e 0x1cec3758ae88d0b) (w 0xabc15886850f4a 0x172c37246858996 0x1b96265864b168e 0xdbc42a885b0d0a)) (q (w 0xccc342c85f108a 0xc7c16c841b08a6 0xada199c09d1046 0x211442e82b78a3e) (w 0x106e30486a913b2 0xeec5bd86930b8d 0x152c5bd44538446 0x125c03689128e43)))) (q (q (q (w 0x13d41f9839f07ce 0x1d16467843b1646 0x90431b862f1765 0x1cec4558b0d0cd6) (w 0x1d142cd87a50f36 0x172c15884850e42 0xdac1b285d30c7a 0x18644f1859a8483)) (q (w 0x824586877a8eb3 0x1c843ac8745090a 0x172c1b2836b0482 0x1b41f142418ba6) (w 0x125c0798b5f077a 0x1ccc44785bb071a 0x174c22982410602 0x216c2e5851f0c7a))) (q (q (w 0x211408a87f710ba 0x106c23f869f16ce 0x9061e484db063e 0x179a229c64b1175) (w 0x171c33f860704c6 0x12d41f2804508b2 0xbb400583bd00da 0x2da4467871901e6)) (q (w 0x9e405d42ed89b6 0x124417b8283043e 0x10ec25883df086a 0x19dc2cd83f3048a) (w 0x114c17685090a5a 0x1fdc42f855d06de 0x1abc5b48845022a 0x8fc467841b0482))))))))) (q (q (q (q (q (q (q (q (w 0x208c18f84db0792 0x55c2c681990406 0x22ac5c6866a8483 0xdac45086e311f6) (w 0x2d5c4ee89df02ca 0x174c36084cb01b6 0x215442d851f0c7a 0x1a7c422811510ba)) (q (w 0x190c5e642ed8d4a 0xdbc15b886f0996 0x1aa44ec855d108a 0x90417686850c12) (w 0x2741e488230666 0xe841f34241863e 0x50400542b788c6 0xcce32e866a85db))) (q (q (w 0x91220dc6a510b5 0x2e7425a8505073e 0x3cc0a080c9092e 0x10d603683e4848b) (w 0xedc342c45907c9 0x3fc594854507e6 0xf8a1dbc35d00f2 0x1b4360c9170756)) (q (w 0x1d1618f88448e43 0x2a176c2ed0969 0x24ac26d8245119e 0x1e41f2424589b6) (w 0x278417b475988da 0x2e41f380a90052 0x11b403c80ff012a 0x1dee3fb881516ba)))) (q (q (q (w 0x12c21dbc985076d 0xeda3bec3f30af6 0xede3fb881516ba 0xf9215bc079056d) (w 0x1fda3c9c06d08da 0x141de86c100da 0x23f421147bb89b6 0xf9422c877c8f87)) (q (w 0x136c1768079056e 0x9143dd87f70776 0x222120c09d0482 0x245c23942ed807a) (w 0x12d4176877d87ca 0x55c3528b670776 0x233c058823f0b1a 0x115c2c542ed89b6))) (q (q (w 0xeec25883e50a02 0x22400580f30e32 0x1eee26d88cf0b1a 0x1f5e1f2861b0b8d) (w 0xef425a803d008a 0x136c11f81570f76 0xf92176c2ed0162 0x12c43bec77d0852)) (q (w 0x233c04483bb0f77 0x12d401e87ba903b 0x55c176881d077a 0x2c426d823f0b1a) (w 0x1eee04486c085db 0x20761f2801d07bd 0x1eec003814d0969 0x244e1d583de9177))))) (q (q (q (q (w 0x14360803d0969 0x8fc0ab83bb1176 0x27417680b109b6 0x12c2176c241063e) (w 0x1eec40e8461137e 0x24ac058823f02ae 0x2792230c4db0776 0x145c26582b30b96)) (q (w 0x217442a885b0ba6 0x55c3dd881d0876 0x1a7c05884db047e 0x12de26d84b70776) (w 0x172c2288b2d0dc9 0x217c42a885b0996 0x118425b8af900ba 0x90417682450e8a))) (q (q (w 0x3cc24b4241813a 0x166447e8486848b 0x136c120865685db 0x10340c34241813a) (w 0x136c1208650881b 0x23ac3434241813a 0x1a1a25bc59908c3 0x136c5bc46e58cb6)) (q (w 0x1e4c00547458b06 0x1c8400547598eb2 0x1d6435781f3076e 0x1aba0f9cb330fee) (w 0xef4005877b076e 0x2ccc26d865103e6 0x163450588230e8a 0x7ac0f181e7047e)))) (q (q (q (w 0x1a6204ec09d0482 0xb0c15e826906f2 0xc7c5718bce83e7 0xede1a982f28483) (w 0x27442b43bd8206 0x19ec1428a02813b 0xc7c34f8ae30482 0x1c8625d86568483)) (q (w 0x19420f9c1f30c49 0x1a9432847458d5e 0x1dee27386508eb3 0x181a3ddc1151051) (w 0x145c36348298856 0x23ae06d8aa09177 0xf641e880510769 0x17741cc888a9257))) (q (q (w 0x222e45588fb0c7a 0x1ae03580770015 0xc522adc55b0b39 0x15e42584971845a) (w 0xe6c06f84228af3 0x276629383f292ef 0x12bc1e34a318a66 0x65a257c047085a)) (q (w 0x11342ce4197818e 0x5c04f4aa183d6 0x1952566c0bb017a 0x99c1c54ae38d56) (w 0x4943e94387870e 0x103c0d6809e8717 0x2e405e827d003e 0x174c32d8942803f)))))) (q (q (q (q (q (w 0x6b62778ae2813f 0x27dc17a8029043d 0x103e277865684fb 0x136626c81371201) (w 0x1f4e2cc88ff0945 0x12d247fc0750301 0x4cc0bf4901827a 0x6024a1c06903ee)) (q (w 0x87a571c17d007a 0x22b433a4ae98746 0xbd44fb821e915b 0x23462e988d0843f) (w 0x1a62536ca6d0945 0x190c4e14b1b9262 0x2c7635486529387 0x220a58fc6a50ca5))) (q (q (w 0xa9c1524b258c92 0x2bbe5778a04854b 0x2c42596c14515b9 0x262c2cc4b118726) (w 0x2cd62f786869317 0x2ce6088811b0d7d 0x2cee3b683eb0fbe 0x17bc1d784210849)) (q (w 0x1db2210c8c51136 0xf7a109c2130dfa 0x184a212c4db0776 0x192447042e985d2) (w 0x2cfe26984b28dfb 0xf5a56cc05f15b1 0x66c0e04b438eba 0x2d163ea84888337)))) (q (q (q (w 0x108a588c4cd1621 0x1f4a5a3c4c90726 0x2d46286854d08f6 0x13ee27b84fb090d) (w 0x12525a9c11d0949 0x5925abc493004e 0xdbc0e04b17962e 0x22a42ae87f30dee)) (q (w 0x2d9e06c816496bf 0x2dd606d85190845 0xb8a5bcc4f10ca1 0xe8c24d4b7f923e) (w 0xeec1f14b8d8202 0x2e762a1867e971f 0x1a62489c81d1225 0x1ec25d0c3810c02))) (q (q (w 0x5c0bd4a899512 0x251a5d1c0f50372 0xca43294bb38d56 0x2eee36587b0976b) (w 0x2ef6259842d0969 0x2df24acc1f712b1 0x150c38c4b7d859e 0x2f2e39d88c2978b)) (q (w 0x2060fb808102f1 0x125a5bac4cb16e9 0x12525eac4950812 0xf0444c4bb7976e) (w 0x2f761dd891697b7 0x19425efc6a70ca1 0xdbc5be4be58d5a 0x12c402384b296fb))))) (q (q (q (q (w 0x1ce25f4c4d317cf 0x1aa449b4beb8dea 0x2fbe26d865097db 0x12d25f8c4d717c9) (w 0x22443094bf3808a 0x17b42e348918b76 0x5a25fbc68d17eb 0xb143124bf980be)) (q (w 0x13462688b6897f7 0x12525fec0f91209 0x2fac1824bff8a06 0xb3c3b541c18382) (w 0x300622f85b097d7 0x16c22f4c2890bd1 0x2dfc2444c038aea 0x301e04c81b6980b))) (q (q (w 0x1a32604c6ab0ca1 0x1aa432848ed91da 0x30362ab85989817 0xc62607c23504b1) (w 0x8cc12c4c118466 0x240602089009827 0x298a60ac3ef0b15 0x21c0bf4c17864a)) (q (w 0x306e18e82f29833 0x235260ec07f04b1 0x22d260fc845023a 0x22fc18348b581c2) (w 0xd4c1bc833c9843 0xb0c15e837984d2 0x309614f86069847 0x26242fe82bb0c41)))) (q (q (q (w 0xaec12d46818d02 0xdb44874c27845e 0x138c3284c2986ce 0x205438e883e9857) (w 0x22c2616c0db01c2 0x30be31f85170cb6 0x2bb2618c35d1029 0x40c17a4aed88b2)) (q (w 0x262433f4c33863e 0x35407386be986b 0x30e607980c8986f 0x30ee22a845f07e5) (w 0x47432688bf0609 0x9a261ec89b1142 0x19f433c8287066e 0x9400c8252987f))) (q (q (w 0x196c1a589549883 0x310e1a4866e92ab 0x1dc10b82bf04ad 0x241e2998906988b) (w 0xd2417082750ce9 0xeca623c8ab1236 0x1e345794c49882e 0x193446181250e72)) (q (w 0x312e119831495e7 0x25ca620c27b1881 0x52c48849738896 0x31361c985be9223) (w 0x313e10c801904b1 0x128a628c54b0945 0x1740b549039206 0x31563558a7c98a7))))))) (q (q (q (q (q (q (w 0x12e262bc5f90d31 0x13c453a4c598b86 0x31761948a5c98b7 0x1a1a62fc6a70ca5) (w 0x26ba630c65b0aaa 0x8bc5e849af8a2e 0x30360f18c0c97a3 0x24ea631c6a714f9)) (q (w 0xa242f3493b867e 0x319e0f6859c98cb 0x194a5b9c51516e5 0xc940d64c698646) (w 0x31b63558c2a98d7 0x260254fc2b9153d 0x106620c84170c6a 0x1b12637c3c51781))) (q (q (w 0x4c427e46c58a2e 0x31ce26e84fc98e3 0x17a263ac40b0751 0xc7c57745e98822) (w 0x31de3508c5695df 0x31c2270c4e1120d 0x136c5ee490789ba 0x31c61948a6297bb)) (q (w 0x1dca5b0c64b16c1 0x18f45d447738c8a 0x222e290888a9753 0x2d4a550c4cf1541) (w 0x19044aa4b538c9a 0x22ee26488ba92ab 0x2dba4a0c6471281 0x19143b84b6f8b9a)))) (q (q (q (w 0x2c560f38b148ee3 0xfda63cc63d0b75 0x158c21043f78c7a 0x30863268c208843) (w 0x2f32481c6491205 0xc7c5704bcd83ce 0x23c002809095c3 0xb2c13182cc811f)) (q (w 0xb2e34f840c8123 0x2dba166c64918c1 0x132c58a440d899a 0x108621f8420962b) (w 0x1b025b7c4cb1799 0x12d25e6c3e3004e 0x240d54c61818a 0x14541f541ab800a))) (q (q (w 0x35c5b64c7b8a16 0x2db62a1871c81af 0x1dba5bbcb771089 0x23142518b2505fa) (w 0x120c3bc848d1136 0x12fc31f864b0726 0x84417242fd88ea 0x260e4c1848298fb)) (q (w 0xb0e2f282c30c4d 0xcfc243891f05bd 0x247e33c867b0a12 0x155c42f835b1045) (w 0x23821adc54b0aaa 0x1934400811d0c86 0x1c7440a4c7f908a 0xd6c63f85090a32))))) (q (q (q (q (w 0x12ec27884ed10b2 0x237426d88571506 0x14f440a4c818792 0xf844d887909907) (w 0x1e4622b8a9b0bf6 0x31fa298c5310e39 0x2004265831f06b6 0x21542848b1d0652)) (q (w 0x13fc29e88590a86 0x20c4065809d0d52 0x2c741948801064e 0x31fe27f853d10b2) (w 0xc9c642c09d1061 0x216458e83291002 0x1942643c4ff0a7a 0x214c1c686a90f22))) (q (q (w 0xbdc32189c30906 0x474443878711f6 0x321c1ad84750c9a 0x2114193835d18fe) (w 0xca440084cb063e 0x150c42a8509163a 0xfcc27f853d10b2 0x13fe3548531123a)) (q (w 0xbca298c31f0ca9 0x19f229ec67d091e 0x17f42fd8355145a 0x226c61082230b8e) (w 0x5a41d686e11142 0x13fc50580631126 0x31b442c84c506b6 0x21144da8857023a)))) (q (q (q (w 0x30821adc6a91506 0x214a32ac8a11136 0x2004418835b0ef6 0xd6e35489370d52) (w 0x1b8c3c8c8fb1569 0x2476429806302ce 0x47426086511902 0x215406d884508ea)) (q (w 0x200427f881506b6 0x1aa45418bed1062 0x13fe04e885886b7 0x20c41ad885717e2) (w 0x1aa45da880117da 0x122461b8c7a86b7 0x16fa5dac6471386 0x2fb632282e51776))) (q (q (w 0x22de0b288b7110d 0x1a1c35e85f10e35 0xb9431b82d305a2 0x25322dcc5d70b72) (w 0x4740b34c2181f6 0x320608884a298ff 0x321e037823104b1 0x15a638987950ad1)) (q (w 0x18ac1c885d50b75 0x48416b83068f2b 0x23fe07d88fe9913 0x322e09880eb02f9) (w 0x1a72646c6010b8d 0x1a7c34b4c8f8c02 0xa3414a86169923 0x18d43188b34852b)))))) (q (q (q (q (q (w 0x2cd644787708c63 0xc1418180390255 0x15cc0a084b28257 0x2a8e551868c9927) (w 0x16f41ff85d7121d 0xeec55743ff8b7e 0x45c2b084a2955f 0x32563ad83b28ac3)) (q (w 0x325e2af8563121d 0x32662ce83f90b31 0x882319c6331419 0x1aa46344a0d954e) (w 0x1af438182289937 0x29761958a5c993b 0x2eb41dd83110b8d 0x21c12e4c9f960a))) (q (q (w 0x1b3e35886ce84bb 0x136c5814ca180ce 0x2a8e2258aa29947 0x22da652c44b0c2d) (w 0xf42653c64d023a 0xb92654c43d075e 0x6c12a4cab8416 0x1334419401b84b6)) (q (w 0x18f45434cad906a 0xa2414381b8950f 0x27464e885c6850f 0x221a560cac10b75) (w 0x1ad40944caf8982 0x32c618e82f08253 0x32ce2a9854d0ed9 0xc5a590c6491641)))) (q (q (q (w 0x24c434e4cb58646 0x3f4274849a996f 0x82c45d4cb98746 0x193408e83049977) (w 0x1041e34cbd859e 0x1db43a983b28083 0x196c2aa82fc8ea7 0x32fe375816685fb)) (q (w 0x16f2660c5db121d 0x47432a4a899512 0x331608e84a09987 0x325256bc06315ad) (w 0xeb450d4c958d7e 0x4842514a1b8636 0x3326022823c998f 0x1c525adcb5b16a5))) (q (q (w 0x16f2665c6ff04e6 0xf92666c27304ee 0x1afc3ad4ccf8106 0x137626e8cce99a3) (w 0x19aa032c6cf00c9 0x12e2367c65d0a22 0x18c1264ccf8292 0x1260248bf299a7)) (q (w 0x2d125f9c7a70b75 0x3356070839308ea 0x12dc3d286371439 0x1c0a66bc4cb0b32) (w 0x112c4864cd98d7a 0x336e2aa8594921b 0xf4266ec44b0986 0x243a66fc5bb13e2))))) (q (q (q (q (w 0x1ee2670c5d70baa 0x338e45e87b9917e 0x19ac672c9c51385 0x33a609b84b299cf) (w 0x33ae105864505c1 0x592662c5551989 0xb441704ced821e 0x3841c9894099df)) (q (w 0xe4c2888bc69283 0x1aee35d87b2978f 0xf623d9c13f14a1 0x89c35b4a5180c6) (w 0x13dc3354cf18e2e 0x14345914cf38cba 0x19b267ac5990b3a 0x1c5a67bc65f0686))) (q (q (w 0x19e13980670da2 0x167a368c51f142d 0x1c5437f4a178a2a 0x28267dc22919f3) (w 0xc36f40a18a36 0x88412b412b8256 0x33f607386b68dbf 0x33fe027811b02cd)) (q (w 0x1afa668ccd11891 0x2f1c1d94d01824e 0x340e35f875b07d6 0x924126828d0455) (w 0x14ac29d83f29a0b 0x17602e824c9a0f 0x922684cb3918f5 0x97c1b94d0b8076)))) (q (q (q (w 0x1af43a38743069e 0x9843a0425f8d6a 0xebc1f5426186a2 0xe541d789788e83) (w 0x560088014872b 0x184a3a1c6ff1a09 0xda220bc417083e 0x19841f543698cc6)) (q (w 0x12e052804a8e8f 0x3436331832f0d15 0x343e15882af0e2d 0x344629085110ed9) (w 0x33ba641cc8310b1 0x1c141154cef8686 0x19aa689c3af07d6 0xd46854d158c6e))) (q (q (w 0xe401882489a17 0x1f2a018cd0b094a 0x4845a642db85b6 0x4a60608128969b) (w 0x184c2fb82af0c31 0x243c1b285688bef 0xdb464b43659852 0x104414385e68ad3)) (q (w 0x117c2f342878cfe 0x23bc2d7867908d2 0x17f456846a38d46 0x6e2477c237057a) (w 0x18dc1704287850e 0x2024070884295a3 0x325e1d884a49087 0x342e22c83b907c1)))))))) (q (q (q (q (q (q (q (w 0x325a647c381191d 0xab45ac4d17824e 0xf8400d85c70876 0xb1412d4b598466) (w 0x346e2e985c09a33 0xd644f0893112e1 0x262415c80b69a3b 0x2540d981b90396)) (q (w 0x72e1a48364816f 0x9a268fc1f11045 0x6e40da80970322 0x7d44114d219312) (w 0x34960ff88149a47 0x349e1bd837504d1 0x1674694c4510fed 0xfca695c1db03fa))) (q (q (w 0x32c22bec57d0b0a 0xf41294cb1842a 0x34b6149822884a7 0x2052697cc89169a) (w 0x34ce42e8d31925e 0x34d6037813302f1 0x25c2382c7050451 0x1afa4b8c3531a4e)) (q (w 0x122269bc0d101be 0x9d41704d398726 0x354073872e9a77 0x34f620b8c948e5f) (w 0x5f21fcc3f907a1 0x27dc4b84d3f89de 0x1aac634497185e6 0x34fe0ff8d3e9a83)))) (q (q (q (w 0x2a0a4f1c9e30c2d 0x12745454d438d56 0x25c64b888229a8b 0x5146a3c13f0015) (w 0x203c06d87fc9a93 0x203c6a487a8901f 0x8644b88859150a 0x32c2aa856712f6)) (q (w 0x1e343f8868a8f53 0x42c18a888706c6 0x2174575822d0cb6 0x1924341892f06a6) (w 0x8644a6480f85e6 0x2e544004d4992f6 0x1ea44078aeb1a92 0x2e123d4c6830196))) (q (q (w 0xcbc14b8d4984ee 0x220c372866f0cd6 0x20fa6a5c65b0a2e 0x347442f47a98f52) (w 0x25344004d1d8332 0x217c40a8ae701b6 0xbcc4fb82191a3a 0x1ea441f80cb12f6)) (q (w 0x349c1a98cb08f53 0x94c0a74cb186f6 0x8b418a8cb10536 0xeac685422d86a6) (w 0x13cc3e88c2507da 0x195c12d85c70d56 0x3bc177822c84a7 0xbbe0a2800a845b))))) (q (q (q (q (w 0x1abc4938ab70fd5 0x194c12d85c70c3a 0x326c12986528fd7 0x2aec01e89310fd6) (w 0xbbc0a78aef0462 0x8b45018205042a 0x3bc23a849d08fe 0xf741e3422d81fe)) (q (w 0x96c2e386ab1536 0x310469342538cae 0x27d45548c4b0626 0x94c3294107820e) (w 0xcdc1aa8919054a 0x127423f83150502 0x25ec10c894d05e6 0x246412d42538466))) (q (q (w 0x2bbc118803d066e 0x94e4bd82f304a6 0x25c468e8567101d 0x1fc45fb428185e6) (w 0x208c2b38caf0f1a 0x8c40a2804706c6 0x42c400800b15de 0x3bc07b822d0c92)) (q (w 0x8c4005422d81fe 0x3bc07f822d0632 0x41a116c7a90502 0x11fc1298c21018a) (w 0x41e1168c11093a 0x96a116c2bb0035 0x13c460c42318082 0x1c84083883e84a7)))) (q (q (q (w 0xa063558652820f 0x41e1918643020d 0x1fc4337819d1a95 0x1f4c3c3878d1156) (w 0x155428b88e1110e 0x2d4a0cec65b08ea 0x221a177c3ad0f0e 0x4740b243139136)) (q (w 0x4942b388de8f53 0xc2c3828c7a8fd7 0x1a3431985ef0be2 0x10841d78b428e0b) (w 0x2466672866e901f 0xbd24b8c1071089 0x4b45274b4381ee 0x24e44158d350016))) (q (q (w 0xbf249cc21901ee 0x25b449c82fd8a2e 0x25c45428b4310a6 0x1dfc3d685be9273) (w 0xe4c42c85171386 0x2a545344c1988ea 0x19d419f82f2952b 0x27242de87ad0fc6)) (q (w 0x21a44328b1f0a2e 0x24e45a182051832 0x2162434ca8501ee 0x1f5249cc85305fa) (w 0x148c43c89c30ba6 0xe4c43d8819163e 0x2c0378c0e90f7 0x1be17a80eb01f6)))))) (q (q (q (q (q (w 0x1b1c42d8b1f10bd 0x21ec28b806f040a 0x21a449c885308ea 0x21a642e8971150a) (w 0x32ca43dc2fd10a5 0x190c43449398d6e 0x179c0c34869944a 0x6b442c41878596)) (q (w 0x2d0e47e89c2835b 0x337260cc5191861 0x3064610c9c311fa 0x2394179847510b6) (w 0x194c58e8665035a 0x249a0d6c86910a6 0x190c23a88698726 0x8140d680cb10a6))) (q (q (w 0x2192037ca2500de 0x289425f84bd150a 0x34dc400406f80de 0x23e468b83eb0912) (w 0x1484288889b0842 0x1e8c48c87db0fc2 0x190c32484750cb6 0x214c42d88db0726)) (q (w 0x16ea0d6c2f9067e 0xe4c32182f98ba6 0x1dfc3d6885b11b6 0x194c23a83930912) (w 0x6b406588530c86 0x16340378107108a 0x21420d6c653154a 0x190c5a2485198be)))) (q (q (q (w 0x2d1662f885e9233 0x174c66f41ad835a 0x6b45454c198896 0x6b6037849d08fe) (w 0x122469b811b192d 0x226c210848d07d6 0x148428887a70f5e 0x213436386490b82)) (q (w 0x213c3ff88511356 0x1ffe1c9864308ea 0x108468b8d3707d5 0x1e9c29085111136) (w 0x11d442d8d1b0d8e 0x200432683930c86 0x1eb468d885a909b 0x11d442684890efe))) (q (q (w 0x2d141c9864300de 0x213446d8652909b 0x81403781070ffe 0x32520d6c58d035a) (w 0x6b442947ff8076 0x213665f878e835b 0x12745458aa50359 0x2a2a0d6c06f08fe)) (q (w 0x1bc24e847f0502 0xa0655b81ad835a 0x303a037c06f1001 0xeac1f0484f80e6) (w 0xa7c612882907da 0x8d44a283bf0b8e 0x1a7c49b485180e6 0x192431f819c9357))))) (q (q (q (q (w 0x211408e885910ba 0x6760378281020e 0x81458682ef1919 0xedc17a85d3045e) (w 0x217c58f881510b6 0x2a2e0f187d285df 0x36c065847505dd 0x67442f42ef90ba)) (q (w 0xe641cd8212968b 0x19d466685bb0b7a 0x2d1458f885b0ba6 0x1dfc24687ad0fca) (w 0x238424385530a9a 0x8fc23a863f0a2e 0x25c4177811d0c9a 0x1bc0ce828110b2))) (q (q (w 0x2364329419d90ba 0x32c06d8d308427 0x263c428800a8503 0x30c41ad88151102) (w 0xbbe4d5847f0a32 0x23ec23a8643090d 0x4741778caf0f0e 0x19242aa8281108a)) (q (w 0x6744d5821310be 0x1be0d6810700de 0x217a083c5d91981 0x1c84037419d8aaa) (w 0x1f54241406f907e 0x84e2e9863f035b 0x32a2140c5571515 0x1ba3eac4210eba)))) (q (q (q (w 0x181434e406f864e 0x345c1d88ac28c0b 0x2b0c5a948518c9a 0x1a3e34781689103) (w 0x288464882a7187d 0x1be037883e92e3 0x6b2545c5010a8d 0xd43a941ad8726)) (q (w 0x59c65784a50ac6 0x2b0e23a86e30f0e 0x129420b83b11a05 0x223c44d848d0f82) (w 0x35407387a70f5e 0x2a1c29089190b76 0x174c32384750726 0x3540738d3c950f))) (q (q (w 0xc1c17184a50076 0x1cec365889b0f8a 0x1e8c3f387db0fc6 0xb3c2e9864708ea) (w 0x303e0288166968b 0x1de2620c04d02cd 0x191c244892705b6 0x25e61d8897885b7)) (q (w 0x59a207c32b081d 0x349c65a4c978dc6 0x32d61918c109963 0x221c183841d0ffd) (w 0x27aa3ffc475094a 0x1c9c0b24cbf8ebe 0x2aee55d800a9983 0xec442880331431))))))) (q (q (q (q (q (q (w 0x32a444e888690a3 0x30dc35b8c7b1966 0x227628a80d501ce 0x422666c40f10b1) (w 0x4260628153000a 0xda41b885ef121d 0x1fc45358b010d0e 0x1e3429085111156)) (q (w 0x159c65788e10f0e 0x2c0632d80e10c8e 0x1764614873b1979 0x174c48c4cdf8abe) (w 0x33961e484751346 0x1cec2108c291979 0x1e0c3bc85210a22 0x2a1c55a89a70692))) (q (q (w 0x192407084750ba6 0x3392543c3c90cb6 0x2004356885b01c2 0x30ec2d84ce580de) (w 0x73e0da81cf0326 0x269c3c1856319bd 0x73c284848711c2 0x339455b8852839f)) (q (w 0x42c5434563999a 0xd240e74cdf80de 0x337c4298b45067e 0x2c0454988151a46) (w 0x42442286490cb6 0x193c42d885f02a2 0x38435386ad0646 0x127423f856311aa)))) (q (q (q (w 0x191c16c823f08ea 0x21640858ccd00de 0x14443b58ac28213 0x11d42e989a70a42) (w 0x47416780e10c8e 0x47454341cf8cb6 0x192465a8845039e 0x1ab442d880110be)) (q (w 0x42442c806f0d4e 0x84a084c8db199a 0xa4c3a445638726 0x2c0665e83071527) (w 0x16441a482950e91 0x32f445a8897060e 0x29c44d184828b23 0x32c3c381db11f6))) (q (q (w 0x11d447088870fa6 0x1d262aa85170c8e 0x42c11f88d51821 0x205468f8252968b) (w 0x25b417e86c910a6 0x42c5a28845059e 0x8fc46a88010e92 0x188a364c85f00de)) (q (w 0x32c42f6843b0582 0x211441182cd0b2a 0x47408b88c50f36 0x1de447d85d10216) (w 0x38424389a711c2 0x217c32d85550d92 0x1bc32384750d5e 0x42442e85170b1a))))) (q (q (q (q (w 0x1b2623a85628583 0x145c352856310b5 0x2894429456388ea 0x34a449445638ac6) (w 0x5fc48481db03ee 0x7de42984f1010e 0x217408485631001 0xe345ac45638582)) (q (w 0x1b24429807f0426 0x216c0a2813f0016 0x121c3bf87c50d4a 0x11d4084885d0a2e) (w 0x1642109c06f0c8e 0x84a2c8c845059e 0x12941d685910646 0x216c341810b195e))) (q (q (w 0x1bac39d82c10d4a 0x1de444d87830d96 0x3034411877f0f8a 0x38424388fb0f36) (w 0x145c037864708ea 0x32d42b1810910ba 0x4742c88cae8427 0x1e6c6068213108a)) (q (w 0x1bac365889b0f8a 0x1de43bf88fb0e76 0x158c07084870f06 0xb0434186a510b6) (w 0x191c23a885d0a2e 0x7b2109c10900de 0x1e6c589859d00aa 0x12243bf88fb0ec6)))) (q (q (q (w 0xe5437d8c370d7e 0x146428a850b18f6 0xebc225864708ea 0x7ac228859e80ab) (w 0x14640f389a483db 0x174c54a42c19332 0x253403d8c13040a 0x3842e989dc80f7)) (q (w 0x216c608807b1002 0x217c42286a50646 0x145c472862f0c8e 0x84c324864d11ca) (w 0x234203dc06f0212 0xf9c29182ad0876 0x94013881504ba 0x4b4538800b01ea))) (q (q (w 0x216c04381f90266 0xeb45e640278cb2 0x25ac69284a914e2 0x159c1b787ef1192) (w 0x42c01388231592 0x21c323847508fe 0x2322013c8450c92 0x5fc47a8d2506de)) (q (w 0x217c5818845004e 0x200442986a7010e 0x236c11f88d510b2 0x12ec26084bd097e) (w 0x3012013c06f00f6 0x23f42ca407b8c8e 0x6f45e54087890e 0x121c4708a1f0f06)))))) (q (q (q (q (q (w 0x45c070864708ea 0x4b60138c688213 0x32ba099c32b15f5 0xd0c1a48cbd0ad2) (w 0x1de403d873b1136 0x11d455a89a30f06 0x47416780e10c92 0x1de2109c3c90a42)) (q (w 0xb3c10984870f96 0x19243238475108a 0x4cc40080e10cb6 0x242a109c12d00de) (w 0x142437e425d89da 0x4742d985b50a96 0x214c42284ed08d2 0x191c40080e10426))) (q (q (w 0x4b4099802700de 0x1e34657421390be 0xdbc46185670e72 0x20044228823023a) (w 0xcae096885f0c92 0x1ea1cac1331001 0xb3c07084750726 0x9c2bb894880f7)) (q (w 0xc8c58f44a98426 0xb6a109c2130ac7 0x19a41e484751346 0x193408480e100f6) (w 0x97442942db80de 0x1934084850905b6 0xe5410988451046 0x84e013806f0952)))) (q (q (q (w 0x1bac45a812d1089 0x7d440a8af50f06 0x84c0ed806f08ea 0x4cc037832b072a) (w 0x22d439388968267 0x148c08e8a1e84bb 0x31a40fa8815108a 0x3840ed864708ea)) (q (w 0xb8c2a588be8657 0x142448d889b0b5e 0x59450f86e30dc2 0x211c08b84ed08d2) (w 0x38432384751042 0xdac2b281cb04ba 0x329c16d85210a22 0x211450f864d114e))) (q (q (w 0xcac41181170ac6 0x76c099839501c2 0x1bc32384750426 0x1b0a099c58d004e) (w 0x21720e5c7330a12 0x2b3c40041338266 0x97601386528427 0x9c11f88d50425)) (q (w 0x193454381ce8427 0xe4c48c41cf823a 0x214a16dc0e108ea 0x73c42f82db18c6) (w 0x84c422885b0ba6 0x2174037812d0266 0x9e01389a08267 0xc1c0e7c3491525))))) (q (q (q (q (w 0x155439d8a45197a 0x121c4708783091a 0x9c070811d0212 0x216432682cf0a2e) (w 0x191c23a812d108a 0x9e42e813300de 0x32ca084c33f0f45 0x13044b3412d8e02)) (q (w 0x2fd2013c02704ba 0x27fc5894133875a 0x121c1cd8d088427 0xf4212ec4750912) (w 0xb6e44e83d9006a 0x66a195c33f0371 0x349c18d419b8342 0x9861398260872b))) (q (q (w 0x9ce28c81e7143d 0x2392234c8d9004d 0x11a401386650aaa 0x158e1d883d08953) (w 0x112c66e848105b5 0x20546958a7110a6 0x1d8c3cc880110b6 0x1aa4443878b1136)) (q (w 0x19242548469004e 0xb6e03780e50196 0x12060858cb51089 0x289455a456585b6) (w 0x221c3c388fb1002 0x159432484a908ea 0x12060138a330902 0x2ad22b2c10b1969)))) (q (q (q (w 0x15a623a80f514e2 0xdc377818b0389 0xc2c3828c7b0002 0x2d841b783690bde) (w 0x94c55a40378a16 0x15a401b88231196 0x205469582db0dfa 0x266446a880110b6)) (q (w 0x1bdc47d87990fe2 0x1e1c44d878d0e76 0x8fc23a88870f1e 0x11a401386a90c8e) (w 0x1204167864d0952 0x1b0c399403780de 0x31ec1c989828317 0x5e4429804d101e))) (q (q (w 0x1fdc68f8a8f08a2 0x39461b8081102a 0x11a432384750196 0x2354093810b00de) (w 0x1aa442d8801047e 0x120401b81251046 0x15466e4081804e 0x23ec44d879b1352)) (q (w 0x11d41e48ab50ef2 0x216c411808103ee 0x49c09088d51002 0x8fc01b810b024a) (w 0x11a401386a900de 0x199447284810952 0x1e443c34037804e 0x195c5818c1f110e)))))))))) (q (q (q (w 0x127423f83c909e6 0x3840ab823f08ea 0x159444340558c92 0x2da040c6491136) (w 0x4fc609800b004a 0x2de0428c11028a 0x7ac0f187f71046 0xb0440a859d03b6)) (q (w 0xc8c355805510a6 0x1de424385090f32 0xdc07088450102 0x11a4037864708ea) (w 0x9c33288e50952 0x2aa41ba833c8243 0xae4110898904d2 0x3044609825b057e))) (q (q (w 0x1fdc02683e10b8a 0x10ec2c9845102c6 0x55c16c849d0242 0x15442982c1102a) (w 0xe3437083230d56 0x2043bc84870912 0x2394354885b108a 0x38401384a90cca)) (w 0x1bc3238475006e 0x206422856508d2 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289377796),(10,10920940888539839766533),(13,828759099802173573),(15,66800826099900788803485832),(19,1135000021809946709),(24,56830500705233119050761780671291883527),(27,77679719378159583900639256),(32,963883583378350217),(36,118761685573767),(37,59847953106111429574983815),(42,37221811923665844555874595257906012185),(46,89464347790445215033270289),(50,21761550277852453192908804),(51,11964289332665014287965972328332967940),(53,92918531629193),(55,761165517469425716),(61,217903744187078834859257798681),(64,77679719378159583900639286),(67,2352999702804366491168061698736148),(71,900812294652559497),(72,131953274978448),(78,815204864639705113),(79,314474553264290115619553525808),(80,106390084249003342296252433),(91,42041297994518280980770837414456565905),(97,126033542186047456325828627),(107,1823973793681547270),(131,37783101318059662709833774),(132,1711471770639220849),(134,84628054382804577703632915),(148,16321605477540953281576964),(149,421969742839342269307199717212789095317508),(150,1328615222764298316),(153,11140980807),(168,963870386419859607),(170,140200082071727),(195,1148557009308057772),(197,93998262534042068884013076),(198,1270082716897075218),(203,981886983952621719),(205,708130115659372115451963482134),(206,139644487065687),(210,703187724824897537175839735820),(213,8154415732221512163463),(214,287234733948674965645835255881),(221,1148539964663324862),(224,2393557084698662332589892580884502),(228,981903480318443668),(229,94002136458383938946744340),(231,38085775287639561577226270),(234,628940642055360348704992313486),(246,106389641527147773028409361),(249,77380661380312225092460689),(265,157909795706366694730610019336590123499528),(269,828761848849604741),(270,103916265341093),(271,828761848513986692),(278,8892159402078050238597),(280,529900603873446858035872211110),(288,1148557005482795176),(290,972894630655205523),(302,56494542820559915391692590791757324308),(303,20936618876463671189268982585958121476),(304,4575067281746162917404),(310,13134604257418583351341),(311,56826191999934962934694036),(313,2352999700990719480276698087473172),(318,887310293809823892),(320,2393564521407059343750799619727382),(321,11275640973),(323,76473413518675958738165908),(330,13577312602188096593959),(338,131403989049519),(347,972890232943943813),(352,240188780625134525140777017369),(353,9445872508950126370961),(357,140204712763580),(358,14093884498193632993367),(367,1387141674136010772),(371,128150748948012475185659933),(372,14130714927699797540944),(374,2352999702804366491168061698342932),(375,626458415190055117787897765973),(380,13134644794213880627268),(382,38388006895679902000422967),(383,10367507070271575687200),(384,1396149973036613654),(388,1396220891536605206),(393,124825944730198607066210326),(405,8117288054694178029629),(409,14020088509751603462235),(410,828731606507397143),(412,544759509646406076895413289100),(414,855787295844065437),(425,103915996954781),(426,139100905971886),(429,16980517045),(432,1135012122142802076),(434,1947346557761733558664032065798188),(436,14093884494344268242975),(444,9408654724793481027741),(450,2695479),(451,139650796011678),(453,314474553079705551050744520733),(458,824253300950163606),(462,14315051745353585434628),(475,828761848916713620),(478,959367887847800989),(501,224306412503116),(507,1603350193800618061),(508,812120101274010197505650245700),(511,7220825055145100611396455136346148),(514,1153054011731583152),(518,12101446962307156746265),(519,15100879001),(523,13577312604388730724423),(524,520009949623907065356184682592640187359264),(525,17249067120),(528,124826276857160326758129737),(529,12544200349672429617172),(530,118211460276420),(535,240188780625111979652970348552),(538,7969930299079226695815),(548,240188780625111979652970364936),(553,13023973324872827199510),(560,13023973340269748535390),(564,9482387619404782952533),(578,224854020571180),(581,2352999702199755993894608833871892),(582,3514709),(592,12617996333166656798742),(595,10367493556174091501590),(596,9482387619404715843669),(599,122608969900183),(603,2576168112700718175857000131002400),(616,1139528917520589001),(620,123709487833241),(622,7933036810931807658129),(624,123709353992393),(637,102762974739760578751537172),(638,118761685852310),(639,1008905828105003033),(658,2515249074903823188992562502352900),(664,140751985369269),(670,77380587485235793960042677),(679,1783495277937418316),(680,106389051204313617334009887),(685,106389051190798420002734111),(688,846786653540582525608260788249),(689,812120101089538254818194784263),(690,12282306583),(700,1148538315999994054),(702,140202699489439),(732,34896786078918931749890660249404024953458143576068),(756,138554573168781),(763,7464832944337904382841231724101673),(770,1148539964663251119),(783,12987503176741796118560),(792,14093884491595489370191),(793,1720444882952634419),(797,15643388478539210309682),(810,124825059259460919339827222),(832,77380587593334831548014749),(834,7969925795479599325320),(838,1720444884026638398),(839,2109588500407897874208609993408520),(840,1715935236951179332),(849,631425892895669318741204213941),(856,213856219611140),(857,41873886802416477218356263193124708377),(858,216055242866692),(859,218254266122244),(860,11364045576467592421401),(861,200664764760108),(862,222652312633348),(863,224851335888900),(864,7969948313477736104068),(866,37782510927670961842331668),(867,37783101241497370002792484),(869,3547445),(870,15237542059880044871702),(871,14020088509751603454037),(872,106390084249006641569308697),(875,118761685434503),(876,3547409),(877,213861052039244),(878,7969952819276588228756),(879,54408155911284314405404804),(882,14093884498194169970782),(884,3514649),(885,3547417),(887,3350811),(888,3514653),(889,972895730972303496),(890,3514655),(893,3350817),(894,2576153250166027710283027342082068),(896,3252519),(901,3023145),(902,3481897),(903,15385147569556574347332),(904,3547433),(905,216060075294796),(906,216057927548972),(907,217707194990636),(908,120960709206164),(909,222105241501740),(910,1153060607593193629),(911,167679415926828),(912,1507417),(915,2531609),(916,38386973832974677473402909),(919,25691813727839492241530886),(920,2548009),(922,3137847),(925,3547447),(928,15052948535947314143303),(929,970634455147555602333710745606),(930,1144052859925168344),(931,1837538475210555468),(933,3350847),(934,34156139297190099395354641),(935,3187015),(936,544750443588306271554210341012),(937,3320765255824928464902),(939,3318087),(940,17114734808),(944,3023177),(945,3481929),(946,3514697),(948,222657145061452),(949,15385134061507276587058),(950,217709342736460),(951,15790962431128886722610),(952,1603340847951552553),(953,13134568226420125245481),(954,1878058223781978153),(955,959377234770149510),(957,17181614281),(958,594278926931101696093542547592),(960,118761685508231),(962,38388006895679902000398389),(964,14295572633),(966,3514711),(969,8892303531561723240583),(970,13134590744419268927561),(971,563012079855247401),(976,3514721),(977,1711436586065731644),(980,84628054391824421409202196),(981,3449189),(982,3481957),(985,959367336615452819),(987,1783487032539594798),(988,7769009664852241035361846418661398),(989,7895918079571503816727),(993,13023815695588877959188),(994,3481969),(995,7969822190145161576581),(997,15237560108917600174130),(998,1153060608734363821),(999,1153060608935690444),(1000,1080968925809049744),(1001,2393564522011669832017055712542742),(1002,2576145825548291014478687577382980),(1003,77682376213771486198284424),(1004,9445881505702544326814),(1006,132505580584990),(1007,8052963399303364421297108674592772),(1012,3137877),(1013,314472436537184038258899083295),(1020,900799093062967305),(1023,3813849398691616526197192047366397492711276548),(1031,2576145825547958968577912887386120),(1037,9297861642867715055701),(1038,972891882211819653),(1044,1144046262788169902),(1057,8264952076524132671509),(1062,12654862765077332918280),(1063,905324691513966727),(1064,17281749012675380203235976648467857415),(1076,287233524432528012161222737940),(1085,60450977016729466535845943),(1086,2892057),(1087,240188780772721961039665725448),(1088,17281749012675380203244990994883747848),(1089,14093884498194169839678),(1090,14093884498192558907423),(1091,103367511432038939215175702),(1092,6383316631413488566420),(1093,1878069769996509261),(1094,1720444882952806462),(1095,3416421),(1096,35063018228440244043776068),(1097,232759326963731751916120752136),(1098,3579060201952221798408),(1099,11363577188362450542617),(1100,1148536666665377990),(1101,3383639),(1103,12138380987250208456726),(1104,3383607),(1105,2547993),(1106,2393542229418190921537392270819348),(1107,2393542236369772647757286555721750),(1108,14093884498192760234015),(1109,3416445),(1110,2535588435190149223542019976560672),(1111,2535603292888878138225496202870864),(1112,2535603292888878138225496202870816),(1113,37783433305411993647816736),(1114,84628017489329076144701465),(1115,2393557092557860909331686183059476),(1116,2393557092255444932944096265420817),(1117,4612194978517299568676),(1118,12655038443398636167190),(1120,11437512784544503603222),(1122,3383679),(1123,3137917),(1125,87421443301508),(1126,972894630990479493),(1127,972894630990749829),(1129,93091568025196665124397081),(1130,12415467544),(1131,14496997545),(1132,17249050720),(1133,17247993952),(1134,14563311688),(1135,2576158201926037273346836579934230),(1136,2393611563733162676467502080507924),(1137,17249067132),(1138,17248010364),(1139,4132570621552836050990),(1140,2892087),(1141,102763306749625409193877529),(1142,314470019017617729175188652064),(1143,1085468127255584913),(1144,17114833112),(1145,3121461),(1147,11474397264393022095380),(1148,3449173),(1149,3416405),(1151,65288783476248604302254213),(1152,7969961814377993674887),(1153,945889557857576023181557948438),(1154,1139529467276009620),(1155,118210990121107),(1158,124523528821368310161023008),(1159,3320765255823988736044),(1160,968375087236718727),(1161,7969948317326429987014),(1162,121510330744989),(1163,972890232944377992),(1165,3416373),(1166,495202615218499442043227652116),(1167,42540427899089792444017206606740881428),(1168,12581201904967103053844),(1169,2352977417163207235219136799080468),(1170,38388006967736395721310244),(1171,287233524432528012160887193620),(1173,54504960150230468946205226830360248345),(1174,130855172759721),(1175,1139511872942481556),(1176,140200551833772),(1177,217903139613466041255649902612),(1178,17114833080),(1179,17181352105),(1180,29319956398883712532529156),(1181,1153060607592603709),(1182,14093884494344268505150),(1183,139103053660317),(1184,126033763704628168872075289),(1185,7969822189595405721735),(1186,905324691983769735),(1187,1153060607928737949),(1188,140754603090142),(1189,7748727257969557929808502066757654),(1190,100615582834820),(1191,37783433305389451108917273),(1192,972894630923370628),(1193,37783433305389451108974621),(1194,14020097521897922011165),(1195,959350843269759108),(1196,65289410566464070132859025),(1197,106389051217826614903808017),(1198,76171219038336240225484972),(1199,1153054003207970897),(1200,2531625),(1201,959353042293112966),(1202,83023128215684),(1204,972877587151126680),(1205,3449175),(1206,38388006855147505353941023),(1207,3449161),(1208,1153061709319749852),(1209,2292169806060655839924442538180616),(1210,2109610787560398836092710112460808),(1211,12544200349672429264901),(1212,222855504085979456873701720068),(1213,100617461989524),(1214,2535603292888472296343975930331168),(1215,9445868005352512290988),(1216,103367843486943064869191750),(1218,1139531116677685405),(1219,11437512784544503603238),(1220,139100905914525),(1221,2576168112700238546999185020272672),(1222,2810167),(1223,846777897163399315),(1224,1139511872942481555),(1225,10920940895137580785702),(1226,10920981427534227120166),(1227,17114734814),(1228,102762273731957281459183645),(1229,38388006895662307465281567),(1230,106389641527148872540430368),(1231,1603321604082147369),(1232,17181253656),(1233,13422469189),(1235,309521886043754414385807376404),(1237,140204712566953),(1238,106389641527147772021833753),(1239,841837009926003066741935742996),(1240,1153054011731607725),(1241,12654903335411828588576),(1242,17181630677),(1243,9445868005352512553164),(1244,833265998501306502),(1245,12654997889560707645462),(1246,232759326963731764562383650841),(1247,122609976574111),(1248,106389641527148872540094481),(1249,12544200349672429731913),(1250,3121493),(1251,10957762314144546209800),(1252,1080973870121197640),(1253,84628054184646193696653329),(1254,99135164164157825475747865),(1255,4132570614954423861292),(1256,1071965575448985769),(1257,99136086609449551411879961),(1258,11363577185613537116185),(1259,2109610786955935926285395390889992),(1260,1013431426489106636),(1261,1787959290313760772),(1263,124523971592764575579807764),(1264,103915996954652),(1265,13023910283276955811888),(1266,2292179711696774792755625400336416),(1267,106691540900119108827791428),(1268,34155733486841473700249632),(1269,99136086568923752506662982),(1270,1148538865956675741),(1271,11400484171913575432200),(1272,2924873),(1273,6896781871367863517015977524232212),(1274,103366375415941),(1275,101167217877140),(1276,11363577184513824161817),(1277,314466089676622037763198541849),(1278,2695449),(1280,66497856775238581375606917),(1281,103366375415972),(1282,104465887043734),(1283,972894630923640979),(1284,92363875885065),(1285,85768416796697),(1286,9371806275940400742532),(1287,2793753),(1288,841834289141892124979080306756),(1289,2810165),(1290,2433305),(1291,106389051190801168849281056),(1292,217903744076384856869003640854),(1293,846811137941312933839655075927),(1294,15975263202941212065817),(1295,2352987321590326626475598363672596),(1296,140204712902846),(1297,927853684095951003),(1298,13490266265),(1299,14093884494345342271539),(1300,1153038616421261446),(1301,84628054328761381772492805),(1302,139103053717710),(1303,279803768798005839646165598240),(1304,123709890928846),(1306,14295834808),(1307,15200554017583746711584),(1308,103367511405016790554009622),(1309,84628054328766330044620822),(1310,1157563658807279743),(1311,84628054238689389224984581),(1312,10920801283548662513672),(1313,66497856775239681491239059),(1314,15790975927630359339028),(1315,240188780625143531241661005846),(1316,12138353934861957513224),(1317,12348719176),(1318,15348127970173154623520),(1319,716158662482231443),(1320,812120101089506725772176728089),(1321,11207622696),(1322,12416393268),(1323,14496768052),(1324,14295441460),(1325,17181122612),(1326,14429790361),(1327,14429905049),(1328,62870046267194771252543621),(1329,14295695513),(1330,13490389145),(1331,1139543212849496240),(1332,14020088513050675388508),(1333,114852565098911132782338093),(1334,2393564522011669832017055712935958),(1335,761192459464155270),(1337,14496899225),(1338,14496997529),(1339,17181368473),(1340,17181614233),(1341,17181712537),(1342,17181712585),(1343,14564384864),(1344,17181712599),(1345,17181368501),(1346,15100977305),(1348,35062833733944919607001124),(1349,8265145769249046364316),(1350,3137893),(1352,104465886863513),(1353,4648863266889389105182),(1355,1855551773537116201),(1356,14430150840),(1357,8265118742703144231064),(1358,89464679944432381115809817),(1359,62870599741582824055120008),(1360,12986944728737324933137),(1361,2576145827361938038853907807453232),(1362,16175079608),(1363,139650795937950),(1364,963857191877664901),(1365,881448370804924718791872774153),(1366,1013428677844263110),(1367,1013430327178879177),(1368,972895730301067411),(1369,12544182333624451366932),(1370,12544686738432185745428),(1371,15101141176),(1372,17281748995341499459303909360840900616),(1373,896317493198602372),(1374,828761847171096613),(1375,1144046262788087982),(1376,287234733948656942999981817864),(1377,4638727884344704022774450757773096176442327060),(1378,279807093712985176152765308945),(1379,7969822201690503454853),(1381,77380587521266241387438240),(1382,515044718053547161499015979150),(1384,11363748355934951743524),(1385,104465954169007),(1386,1603389777024712740),(1387,812148209205144608904839503897),(1388,812122821762932697843544301585),(1389,812120101089506725772176728081),(1390,101167351906439),(1391,9371648620263943938133),(1392,9371770247693338919062),(1393,7969822190145161560199),(1394,101167352111254),(1395,1148519072331563158),(1396,7859218307238809895077),(1397,9371774752393350267028),(1398,71939277553794800009076881),(1399,104465887043719),(1400,101167352111263),(1401,232759024658503399257558917151),(1402,102763306749625409194074141),(1403,972894627433619589),(1404,131944684003345),(1406,93701196901639459355156502),(1407,9445881505701738938527),(1408,3456787027693052398431958172136849869298147350),(1409,14497013929),(1410,14430052536),(1411,1715930838635814948),(1412,1914093620555481124),(1413,1878064823536517156),(1414,1878069771338842148),(1415,3136320334185749331972),(1416,12544200348022356549657),(1417,812122821762973238486863740936),(1418,35062427820024499074736153),(1419,227807566732794247322431307796),(1420,227807566732794247322431291400),(1421,1153061708312797356),(1422,16980517048),(1423,17114734776),(1424,14093884482799195054142),(1425,1837530776884428881),(1426,14093884498192559169598),(1427,99135754527523827993346053),(1428,66497856869820221669744788),(1429,34897276695313299362712926609300767365469093347372),(1430,101167351980167),(1431,539803519761609985081052635269),(1432,71780887918211005427820056093351346208),(1433,968373436358566035),(1434,1878060425221152809),(1435,6896306496650638555758106291478548),(1436,1842020078028251140),(1437,465525885967551004076928298734546093023236),(1438,1012719580189823882089638076424),(1439,122060220833942),(1440,222852783929030785421197803548),(1441,13023815695588878073929),(1443,12544222869869589766164),(1444,102762974748767778006278212),(1445,106390158035981287140532256),(1446,11437512798288868728851),(1447,11437512784544503373843),(1448,309520676712101926535528972310),(1449,103366404595866019574505497),(1450,21103847432788343848839105142306635796),(1451,120960776315013),(1453,56830784658962734433899197080849817622),(1454,88521356574736),(1455,314474552489265612859512143894),(1456,14093884489946423025695),(1457,990910679572979869),(1458,1139529467276206237),(1459,84628054238689389493559318),(1460,1139529467276402889),(1461,990910679572979845),(1462,1153060607123431581),(1463,314471832406347149468475039769),(1464,93696104699460626541625351),(1465,106389641527145573804253216),(1466,12544222866020157857817),(1467,118207633866782),(1468,17181515929),(1469,122060220833993),(1470,93696437024583479422345241),(1471,12581201908815595192340),(1472,1711437685778686012),(1473,7707625169460289786072603707146268),(1474,2250764014361342476316),(1475,10920940892388331823109),(1476,1878069771674386468),(1477,1787975782988161030),(1478,8117540287063193264261),(1479,972895730502500488),(1480,14020088509750529450013),(1481,7748786679091591310113872567451694),(1482,85767611424789),(1483,37480832969667857997201452),(1484,217896187293743957622208512008),(1485,4132331908230449299472),(1486,1139540462392541341),(1487,93696104699460627078701094),(1488,140754602549407),(1489,544758906216522944908151144581),(1490,84628054382809525573066757),(1491,812120101089506725772310945817),(1492,1711436586065207341),(1493,812120101421584151194838286344),(1494,118211795820694),(1495,2109588490735310581555671108583432),(1496,140203907399846),(1497,139103321890973),(1498,56494157432493618423954011193537372166),(1499,76170591758970140203647124),(1500,1085485721589112977),(1501,2924853),(1502,118761685901462),(1503,2109610787560398836092709978243080),(1504,972895730301067399),(1505,972895730502393991),(1506,1139528917520195732),(1507,102763306875729497698246729),(1508,1603350193800355885),(1510,7969948313477736210568),(1511,846777347407708328),(1512,132504440135849),(1513,8892299018614703702167),(1514,118761551667348),(1515,100617461145637),(1516,1837515932202229766),(1517,140202229817551),(1518,118211258949768),(1519,17114603736),(1520,2576175539736011349473519827648544),(1521,132505581248678),(1522,16175079640),(1523,122060287959175),(1524,122060220833927),(1525,126035018231867609801220149),(1526,3837229041246661804052),(1527,17181630665),(1528,16175079639),(1529,1855546825399664708),(1531,14094204276308305494078),(1532,84628054328761381772509201),(1533,9445818464105330450577),(1534,1139529467276009625),(1535,986407079945396372),(1536,68010268698602297154412704),(1537,68010194893607205894095007),(1539,66498484090639526938230929),(1540,16980386008),(1541,16980517080),(1542,106389051208817217095589913),(1543,84628054328757533280468999),(1544,101167352062102),(1545,828762948092854408),(1546,9371954918370355814558),(1547,14295687321),(1548,2535588436701564774995336045838404),(1549,846777347407683732),(1550,7416419872882549883013),(1551,833265992460468247),(1552,2576145823432486362712349828857929),(1553,77077913146324987896111249),(1554,1144046262788145329),(1555,1085468677011480712),(1556,38386715538020300621275180),(1557,17181712597),(1558,9445872497396998676501),(1559,314474552895283167754157989920),(1560,139100905971740),(1561,959367338091905181),(1562,1139540462862188701),(1563,1842018980395655174),(1564,959366236768223379),(1565,123709689569481),(1566,124825059259460919809728537),(1567,1153060607593275566),(1568,10330793722806488186900),(1569,114852565098911131373051949),(1570,779215655408902277),(1571,126035128903311656718057517),(1572,1468218013576126470),(1573,104465954169001),(1574,13134604255218285223972),(1575,6789217063577542893701),(1576,103371385356380809277882390),(1577,84628054184646193696636945),(1578,16980385993),(1579,140754603090110),(1580,131406539448470),(1581,13490364569),(1582,14429888665),(1583,17114603704),(1584,972895730300788883),(1586,131957301805197),(1587,58491873388690930713961586014365614096),(1588,17181368489),(1589,139103321907353),(1590,16980386005),(1591,118761685704839),(1592,14295670937),(1593,118210990121110),(1594,109964384379012),(1595,140204713058494),(1596,1603350194069241924),(1597,1837521980522930254),(1598,11363716796102272516101),(1599,84628054391824420939399176),(1600,846786653651262990050518048787),(1601,139103052759068),(1602,815243898041057305),(1603,6789226070776663449735),(1604,11437512798288398827539),(1605,65289927187903518518485139),(1606,140201021530278),(1607,140202632143007),(1608,140204713033950),(1609,1013428677843869843),(1610,2878016373705731522564),(1611,15348087399838927454216),(1612,12986944728738331992096),(1613,139104395649193),(1614,1697280620208058318852),(1615,1071974923109998775),(1616,21762140573662811898560516),(1617,118210990366889),(1618,111225344864159682557190192),(1619,232759326963799318555384815636),(1620,812120101421584155593287475268),(1621,11363716796102272688148),(1622,7822320299543273734169),(1623,103367511432038389324652566),(1625,1783478785128718412),(1626,12282306710),(1627,1148548761762848940),(1628,990909029500002437),(1629,37783101264013718066733097),(1630,11437373172956055117849),(1631,125732454600445594350198854),(1632,11400484171913575448596),(1633,124825059259460919339827225),(1634,846789373845037587407613386777),(1635,846786653651262990050518294547),(1636,819750800968704151),(1637,1328595429071634469),(1639,999917328065290399),(1640,2988696838147988832260),(1641,89464347903039054343864345),(1642,2353026940507397740114492508250137),(1643,172883050740079812130976086825461421965337),(1644,162179173105668),(1645,106390158035981836896362576),(1646,106390158108042179981795401),(1648,4169455102501000265774),(1649,7768477350635348321843639795245078),(1651,2535603292888878115704199061323849),(1652,999917878961758361),(1653,1387141674136125481),(1654,84628054247696588479823891),(1655,11363757363134139375652),(1656,143617668984422448746939432964),(1657,14020088509751603486811),(1658,1010265462141191370202963181600),(1659,14020088509751603191861),(1660,162181857787948),(1661,2140029502325107515398),(1662,14647097629632178044934),(1663,84628054391816724358004743),(1664,15089828495700107870212),(1666,732949363141852782238491541510),(1667,123709890871453),(1669,932355636938809480),(1670,14093884494344268259387),(1671,1783487578738401321),(1672,1783494178157273166),(1673,1825632288867770111421064421892102),(1674,14020088509751603462195),(1675,846786653429897554816993255431),(1676,8892159398779313856648),(1677,107599010154200110098579492),(1679,88521223381022),(1680,626464157218668824716580651153),(1681,123705863938078),(1682,123705863905308),(1683,105015642783903),(1686,1324092927747874822),(1687,767611684758500890484087611398),(1689,828761847171612700),(1691,1842018978516606982),(1692,102762974708232082422308884),(1693,93091568245876895357747245),(1695,8301863581822666064020),(1696,139103321907369),(1697,139103321907381),(1698,8265096218106393722967),(1699,824246153117745284),(1700,4021664959535279095836)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1562890,get4 s1562890 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1562890 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1224009803300cd 0xc1c0b3889713aa 0x1cec37586cb11f6 0x1e3c3c3836706da) (w 0x329c44388df03d6 0x15404082cf023a 0xdc07088e50c92 0x11d435584690952)) (q (w 0x19940378647047e 0x262433e4013804e 0x2ed201bcbd1004f 0x1e2c47d87630ac6) (w 0x1561c984750f0e 0x19e2c285ff1921 0x1ae2040c0131341 0x14243c7867d0d96))) (q (q (w 0x191c23a88e10946 0x62a090c64d01c2 0xd8c4538cbd0b1e 0x11d4090854b0d36) (w 0x58e32680e10c8e 0x58c42f85550241 0x31a43298c1f108a 0x4c3294179847e)) (q (w 0xdb466582288317 0x32f418389d506ce 0x21443c1873b0d96 0x38423a8393156a) (w 0x214c03d82cf0c9a 0x2040bc885914fa 0x211411f8c1f0026 0x1ee037818b0646)))) (q (q (q (w 0xa9c65e81cb187d 0x152c34b869b06c6 0x307c03d885f0242 0x3840c58323108a) (w 0x1bc00986470102 0x128a037c475047e 0xe4c491407b9376 0xb3c040c6470416)) (q (w 0x28620c5c47502f3 0x1e1a0e2c2270762 0xe4c32488870eea 0x9dc68683508397) (w 0x23143d682e10ee6 0x1e0c3bc877f0d96 0x191c33285091386 0x7de1c9820b059e))) (q (q (w 0x1cb4654848d1769 0xcfc3ba82e10ebe 0x1ac439e81f70cfa 0x82c1c981cb024e) (w 0xb3c324864708ea 0x2de4429806f1062 0x155407280d501ce 0x10cc21b81d48397)) (q (w 0x29ec42c41f78c06 0x62c42941cb8396 0x1bc41881cb16f2 0x2d0c2ca41cb9002) (w 0x31ec3cd8cdc8453 0xec45da8c3711f6 0x112c3ea80551302 0x2b6a129c39308ea))))) (q (q (q (q (w 0x29dc42242db889a 0x72e0e5830b9002 0x16141bacaf31045 0x1a6434b83630a96) (w 0x214c19288450bfe 0x39440a893f16f2 0x1a64219869a88d3 0x19f423489348903)) (q (w 0x152c579884488d3 0x1a5c58d882306c6 0x26243008ba10d32 0x2de4429846906be) (w 0x2112234c0e5102a 0x24d423a832502f2 0x217c2348b7910a6 0x1bc0e588011062))) (q (q (w 0x72e23a8c2082f3 0x5e60bc8a5b1001 0x7dc215881d1195 0xa1a234c3b90b8e) (w 0x24844cc4287927e 0x2a254c64701ca 0x5ec038807d149e 0x11a4111807b0216)) (q (w 0xdbc3f5407d908a 0x1f414344698c92 0xa1e1df800a80fb 0x5dc07a80e9179a) (w 0x1fdc57c824c82ef 0x42c0bd8959009a 0x1cac44d870d0946 0x1f419f82e10e4a)))) (q (q (q (w 0x12a440a8d1f02ee 0x1aa423a847f0416 0x1554037883111c6 0x193c323864911b2) (w 0x21142348823059e 0x19944728801064a 0x62a03ec17910a6 0xc94422807d04a6)) (q (w 0x20c440086a910b6 0x5e447288d900de 0x2994400407d8cca 0x319a03ec07d02ef) (w 0x1afc251879b023e 0x31ec02a88fb0df6 0x1464030805300b6 0x72c10987d5156a))) (q (q (w 0x155423a89a304a6 0x214c22586470c92 0x1aa442d883f00fa 0x239446c806f1062) (w 0x1fda02ac66502f2 0x76c0fe8bbf00c2 0x30c440a80f70ea2 0x268c0e585090a32)) (q (w 0x214c22585551062 0x2364354885b14ca 0x154194866511ca 0x1560bc806f1002) (w 0x482030c1eb1395 0x3de2aa807d823a 0x47e08b81e3116d 0x48637e85090cf9)))))) (q (q (q (q (q (w 0x9343b886110b29 0x23ec38887ad0f36 0x121c0ae87830efe 0x82c070864719ae) (w 0x62e0f58c5282f3 0x84e0f589c110fa 0x123456183990911 0x2044ea872d1236)) (q (w 0x191c32484750416 0x206167811d01c2 0x343a129c84d110d 0xca6682824d0e02) (w 0x12a6323820b10d1 0x1ba42468b371169 0x1f410589d50e5a 0x1f6070864708ea))) (q (q (w 0x158e3bf87ad0ee1 0x58a08fc557023d 0x1cec1844163823a 0x1bf428580808613) (w 0x47407086470aaa 0x204472807c8103 0x1bc02a88310cca 0x14242b1848680fb)) (q (w 0x11d448f867d0ba2 0x20610580e10c8e 0x262411b837b0635 0x221c4cc810b102a) (w 0x1c94396889b091a 0x82c040833f05be 0x1f4422883108ea 0x192408f88230aaa)))) (q (q (q (w 0x20602a80e100de 0x1fc424485b90ee1 0x13c36588fb111e 0x1e3c3c3878d00ae) (w 0x191c23a84a304a6 0x1cfa2b4c64901c2 0xb441cd83510d6e 0x27e4244877104ee)) (q (w 0x1b2c47d888f05be 0x38432387f30fda 0x183412642d18416 0x1e0c2b1815d0e22) (w 0x191c24382ed02f2 0x1f220bcc20b01c2 0x1a1c3098637143a 0x158c12e85ef0882))) (q (q (w 0x82c32480e10c8e 0x161a176c5550ad2 0x12340c9825d082a 0x2a439681d903a6) (w 0xcfc4c482df06f6 0x142417685d10cfe 0x46c08882d102f2 0x127410585690216)) (q (w 0x21142c686470cca 0x1fdc40a868300fa 0x1aa442d821316ba 0x11d42aa82c11062) (w 0x1bc324811f1046 0x206040805501c2 0xd7c0bcc6011635 0x2054284867d1312))))) (q (q (q (q (w 0x17442b18999090e 0x217c323820b123e 0x1f4422808111ca 0x384418866508ea) (w 0x1dc203ec06f00aa 0x214a040c2df1276 0x20c423a84a914fa 0x2364037805501c2)) (q (w 0x214a03ec07d10b2 0x116c03185b309da 0x79437587f702ce 0x287c1f9878303b6) (w 0x14e46418529090e 0x74e42c88d90a12 0x1b4005818f04dd 0x10ec1dc83e100f2))) (q (q (w 0x214c41181db071a 0xa043e984830b2a 0x11d4284893f0396 0x36c61888150196) (w 0x1e1c47d835b10b6 0x1554443889b0f32 0x205438e81cb8c92 0x1bac03087f701b6)) (q (w 0x1542aa88870f1e 0x1f441f806f1062 0x251c42c41d98c92 0x20fc02a80db102a) (w 0x190c0ec425d80fa 0x30c409041d984ba 0x97623a855504e6 0x216423a8a7d1239)))) (q (q (q (w 0x1540ec864304ba 0x1f441f806f1062 0x474541884483b3 0x1f441f805503b2) (w 0x994033838283b3 0x1bc120818704c6 0x30c403e883f06b6 0x24fc240807d107e)) (q (w 0x15461680db102a 0x2d4a033c1d910be 0x21143268b4d192a 0x59c1bf806300ae) (w 0x1bac44d882319fe 0x1de40f183630e76 0x287c20a84810f06 0x1c74284893f090e))) (q (q (w 0x190c23a8273102a 0x1bc418805500ce 0x76442f807d107e 0x74c2a588e080cf) (w 0x22da0e9c4750a12 0x1a8c565854b03b6 0x13b432681d30f9e 0x11d4120891d108a)) (q (w 0x205406d835b1062 0x19c3218859128e 0x1f441f806f00aa 0xcd2033c1d910be) (w 0x19c08e8845063e 0x1f441f805503b2 0x13c220852480cf 0x1f4c2ce8b731696))))))) (q (q (q (q (q (q (w 0x1bac06f847502d2 0x221c44d87990f1e 0x2ca20e9c5550c92 0x30c440a80cb0396) (w 0xc7c69941cb81b6 0x76c0e541d9908a 0x4740e981eb0fee 0x239406580db03b2)) (q (w 0x1994418835b10b6 0x6da0e5c64311b2 0xfcc0c9867f18ca 0x2caa0dbc45908c6) (w 0x17bc2f888451852 0x186430b8a030bae 0x2f405c82ad0506 0x3bc00580a5036e))) (q (q (w 0xd6c42d8b2901fe 0x142428a850b0b26 0x1fdc08f882311c2 0x1341ad885b0426) (w 0x1e2c3e28a0b03b6 0x1e343f8889b0f32 0x94c0318853110e 0x22dc0f38c311062)) (q (w 0x1554324806f0396 0x236402a866511ca 0x190c03e883f00ce 0x8ec4c8800a80df) (w 0x27d43218b6f102a 0x2b9418c836306aa 0x474422831f140a 0x20fc02a806f0216)))) (q (q (q (w 0x1994472855500fa 0x76202ac06711b2 0x2faa033c0cb01b6 0x17ec2e3406f8c8e) (w 0x13c42e6885280fb 0x154329865111aa 0x172c41840bd9002 0x72e42d8055036f)) (q (w 0x172442941d38d52 0x216c02a81d3144a 0x2f640080bd0d52 0x38432385550241) (w 0x76649f867c8243 0xc3414c833d04d1 0x17ec2e38a671362 0x194c0ec8a9b08ae))) (q (q (w 0x33442cb41d98ca2 0x23ec375879b174a 0x14644cc87290f06 0x4440ec8a0b102a) (w 0x155423a81210236 0x11fc32884f30792 0x47c411858d093a 0xcb4418864901c2)) (q (w 0x4860ab865305b2 0xb0c4c482370729 0x42c3fb881508da 0x1234251818b1332) (w 0x1c94396889b0dd2 0x216c090833f05be 0x155423a820b0b96 0x127423f865109e6))))) (q (q (q (q (w 0x38408f88230b1a 0xb6419688310c92 0x2f40ab80550ca6 0x31a407b88448243) (w 0x122207bc0bd0242 0x1b2c47d89d50b6e 0x474443878f0f0e 0x486070864708ea)) (q (w 0x7ac28480b70fed 0x42c45b86fd03b6 0x4844228cb50646 0x155402a85c910a6) (w 0x47c411885b0c8e 0x2054354864901c2 0x74c23a85550582 0x72a05bc0bd01ee))) (q (q (w 0x21454f40f786b6 0x282c21d87f7076e 0x16540f680cb03b6 0x190c17786fd0fa6) (w 0x1e641ad885b08ea 0x155432488871136 0x195c2798121864e 0x11a441180f7064e)) (q (w 0x163424e847f023a 0x2f405b883f02ae 0x3044085812081ef 0x208c27985cb1062) (w 0x19c18f811f0cae 0x127423f80f7108a 0x55c2c680550cca 0xd6c42d8649017a)))) (q (q (q (w 0x24c2033c0b7107e 0x216c48f8c770bca 0x31a441885cb0416 0x11d40708163108a) (w 0x216a05bc64300aa 0x20fc1ad8937036e 0x239442f8055016e 0x19e33280bd00ce)) (q (w 0x226c0b383cd16a5 0x2de3c187790dd6 0x2ad205ec72702cd 0x211460f80e1016e) (w 0x20c449b8c69107e 0x214c32984750b9a 0x216427684ef1002 0x15403388d90ca2))) (q (q (w 0x49c113807a80ab 0x17c42f783fe80cf 0x165205bc3690d1a 0x179c33f40f78f36) (w 0x48639382de823f 0x2ec203ec3b900f9 0x58e4d8830d07b6 0x6de2f2827b0c41)) (q (w 0x4ca0e5c63305c9 0x88c52041d38446 0x94e11185c683b3 0xb1a12ec30d0b8d) (w 0x9ce05f80b9053a 0x5fa141cd27062d 0xc214cc325026a 0x5a214ec7090f0e)))))) (q (q (q (q (q (w 0x2e844c442c1809e 0x13bc5ef42d18cfa 0xb8610382e085db 0x712177c0f51401) (w 0x135455741c5824e 0xcd61908c86861b 0x322219ec5c90f29 0x21468543518c9a)) (q (w 0xda63208c42810b 0x15821bdc4c51819 0x191463e43cd88f6 0xf862618ca887b7) (w 0x29aa1ffc4c51989 0x190c5e3445b8c82 0x120631e8d1a88d3 0x345a254c63d14d1))) (q (q (w 0x190462344d58c9a 0x14e626689408a53 0x249a0fbc5ff03ed 0x469745618c86) (w 0x15de21f880e8ad3 0xa0203dc64d00f5 0x19340334281898a 0x161e1d88d1280cf)) (q (w 0x2cea12fc32f04bd 0x40c1794591898e 0x19342b4459386ba 0xa0608b82808ad3) (w 0x31fa2d7c64d0ffd 0xe4c55945b380c6 0x195a2dbc8fb0b6b 0x13cc58145b9863e)))) (q (q (q (w 0x21945bc88088c07 0x130425e88d918aa 0x12fc4298055097e 0x1c41f2405580aa) (w 0x16142ff8aec80e3 0x231448d81ca8c2f 0x72e10587090e0e 0x188626084bd1011)) (q (w 0x18162c283810c09 0x6ca32ccaf11551 0x23a42cf45058a0a 0x1ac61aa82f28d47) (w 0x19ea35cc5e30d01 0x17e449885e5036e 0x300a0dbc6a118ee 0xd8c34645e588aa))) (q (q (w 0x42c2e385ed0636 0x23144c084a3075a 0x274218dc5551136 0x99c2fe8c270082) (w 0x8cc49883148cf7 0x150c47780268d43 0x246c44780808d87 0x330417240818416)) (q (w 0x592169c2d30222 0x13e424f44a7894e 0x127e3ab87691892 0x127c27c811b0945) (w 0x3154436449f8ed2 0x1b264f1859c89f3 0x13d41dc839f07e5 0x10ec59183e507ce))))) (q (q (q (q (w 0x13c02b86bf0d92 0xb9227acbaf009a 0x1e6436588c5144e 0x198c38d46c98f4a) (w 0x1e1c3f6849f0d0e 0x32642208611166a 0xac4364859d0b32 0x19241e484f5055e)) (q (w 0x191416985cb0aaa 0x2cc224fc4c50416 0x2a2438881cb0c16 0x1af4381822b132a) (w 0x172c5d7804f00ae 0x13e2f8820b0c8a 0x18343078b351499 0x1314169849f009e))) (q (q (w 0x19142e5855509ce 0x3c4482404f8416 0x514036804a8397 0x2c025c23b077e) (w 0x150c41181cb16ae 0x139c0278a0b03c6 0x23942aa82130fee 0x1314354885b0cca)) (q (w 0x20fc02a88550ef6 0x15442a8a35065a 0x2043d2861e809f 0x217c37186eb0aaa) (w 0x173435481b702d6 0x214c42d884500c6 0x1aa43614081898a 0x211450588230fee)))) (q (q (q (w 0x6de0f581e310b6 0x20602a88550102 0x274c2ce854d0b0d 0x1d8c3d285d51482) (w 0x1bac1578b350e1a 0x5ac5d786e30dce 0x1734031844b0416 0x3362109c4c510a6)) (q (w 0x2c4c6828111072e 0x1c243af8cff02ce 0x8ae03184c50dc6 0xb7c2e8833f1739) (w 0x82c115891b166a 0x21544298a0b0b9a 0x20fc040821300aa 0x30ac42c404f809e))) (q (q (w 0x20633288db10aa 0x592027c055009e 0x155c08b859d10fa 0x200402788308427) (w 0x18c225842e809f 0x10be012849a8457 0x6e224fc7cd0cf1 0x215227ac0950202)) (q (w 0x239463445d580aa 0x1bac3d285990aaa 0x150c505856502ca 0x159626286650a12) (w 0x95400d82850441 0x208c2258212850b 0x182e262885b11ba 0x349c30581e31045)))))))) (q (q (q (q (q (q (q (w 0x19fc18a828504fe 0x15464d83231606 0x13c2ea85650466 0xa1614d826884ff) (w 0x95413d8315066e 0x8142b2c2330646 0x13c13f833f05be 0x1554446831a84ff)) (q (w 0xc5447283630c92 0x231426282330646 0x199413f872518d2 0x9fe41f8859009e) (w 0x226c46285ed1205 0x16741d687990b8e 0x2a305c555148e 0x51409f8d27188a))) (q (q (w 0x78c0f588230fee 0x112c08583150c16 0x216c46e8cb511ca 0x199464d8b0318d2) (w 0x182e262823300aa 0x1b7a13fc27f1089 0x171a306cc2504c6 0x31b44244611878e)) (q (w 0x13c02a827f1a82 0x17b450d85c6809f 0x18d4446868706c6 0x231444d85550636) (w 0x349c10b8c1284ff 0x51409f800b061e 0xd041a3871a861f 0xd061cb85be8637)))) (q (q (q (w 0xcf43b643478422 0x187e25187df08f6 0x19e644d85550842 0xc52361c4010751) (w 0x2314251888d06c6 0x13c40046c99136 0x1b7e23e8c9c809f 0xffc32a81d31205)) (q (w 0x64460385e683a7 0xafc15c8269186a 0x1bde0788a428323 0x15437dcc6d10a9) (w 0xb140c882568e0b 0x1bdc005823504ae 0xb9419f820509ea 0x1b7a0c8c54305c6))) (q (q (w 0x30f432a84a306da 0x95e08e864d1136 0x1c940c8c6450321 0x282c0f1882304ae) (w 0x8fc42c87f70aaa 0x76c0b3804d059e 0x17c42a811d02ca 0x1540b3805100b2)) (q (w 0x4cc48146df823a 0x88c42c855507fe 0x228444d88c5060e 0x193438286df0dc2) (w 0x4ce02782cf023a 0x78c2a182d11045 0x267442d42d19416 0xd8c34d8c770a96))))) (q (q (q (q (w 0x1bac45087a5197a 0x217c16881650dc2 0x1c1442a88e510b2 0x15408e86650266) (w 0x23140e94133809e 0x74e2aa811d1136 0x78c3fb81911045 0x1340ed8a0b03d6)) (q (w 0x1b84392816702ca 0x216432888e503a6 0x4cc42a86fb11ba 0xb3c02a811d0cca) (w 0x236c3284133809e 0x131425d81918cca 0x32aa099c83f0266 0x1b8c48d82d18c8a))) (q (q (w 0x20c452582cf0b66 0x13c17d832d0e42 0x200441f813300aa 0x4ce2a18026809f) (w 0x9a34dcd231029 0x8cc13f46df846e 0xe3424c46f78c92 0xf5c1c889788df7)) (q (w 0x107c3db470587b2 0x192425089030fbe 0x1441d888928e1b 0xd7e1af83948e3b) (w 0x3252390c20b1a09 0x111456b4729806a 0x1f7c23d876d0932 0x1ad43a144458946)))) (q (q (q (w 0xb0608d82c08e7f 0x22323a1c11b0e39 0x1c3448184a3052e 0xec1ff470d8c92) (w 0x47444d865504ae 0x1bdc40c42578aaa 0x15404046559026 0x20437b88448103)) (q (w 0x8142b28b9c8103 0x17242dd85bf0ba2 0x219424c838d0c8a 0x206443c8323146a) (w 0x182a2b2cc6d1096 0x1ddc24d460b8646 0x182c42247498396 0x32c04087a70aca))) (q (q (w 0x28da040c04f01b2 0x282c32a85658aaa 0x182e28485431032 0x109c1d480051451) (w 0xaec2f18a670932 0x1a0401b85fd0bc7 0x31a42738813004e 0x182c0408c0b0d52)) (q (w 0x13c06c80cb18da 0x212a040c05510aa 0x131458186510d56 0x2162040c0810976) (w 0x172c433460b98da 0x27c430f46558b9a 0x216c4298543088a 0x32c4188655102a)))))) (q (q (q (q (q (w 0x107c32480dd01b2 0x155425088c51206 0x241440a47519136 0x364065875109ce) (w 0x173c37d8bbe8ea3 0x216c42985430896 0x3640658831102a 0x1d440ac815b0aaa)) (q (w 0x20542a187488ee3 0x1dc4273827f0476 0x1d2606c86490196 0x1c823b8c4e70929) (w 0x274c1d886b50dfe 0x1d7438380630b9e 0x1c8446e84948e43 0x205442d88310a86))) (q (q (w 0x37406c80cb00aa 0x13c4228749019e 0x2052390c60b0102 0x192413f82370266) (w 0x1fc45c9474981b2 0x1e343da86610516 0x128435a8525004e 0xf2c38e843d1022)) (q (w 0x364324866500c6 0x18242aa80cf01ba 0xaf431243cb8a12 0x205c3fc80270bfa) (w 0x142421d83cb1066 0x16642ce8c9902d2 0xe5215ec55501b2 0x1fd440f86df0586)))) (q (q (q (w 0x173468242c39022 0x2a841618cd90416 0x19f436f835e8587 0x56c1618817104a) (w 0x10ec08581170236 0x16642ce82bd0a12 0x1b843838799036e 0x1aa4273832d0e92)) (q (w 0x1c843048c0b163a 0x37406c860b0aaa 0x2154040804f019e 0x241440c408180aa) (w 0x46e25d84c518da 0x131c08d84f910c1 0x154040811b898a 0x20602780d90196))) (q (q (w 0x187a0dbc6491295 0x19241ff82bd875e 0xf4a161c555023a 0xc1c64e83b10df6) (w 0xa2c161878f0e76 0x78c3fb88231a42 0x14240ed815f1416 0x32c2258cdd0b3a)) (q (w 0x1e9c3ae811d0c92 0x8fc12b87991542 0x33c06e885b0aaa 0x150c3b84257859e) (w 0x95c161c81510a6 0x93212bc0d90196 0x22f41b3820b1a1e 0x15dc1d884450d6e))))) (q (q (q (q (w 0x1d7403185cf13a6 0x1d4441885430e0e 0x1924065881510b6 0x155406780dd01b2) (w 0x1c3212bc257023a 0xb0a1afc89b118a 0x364065860b04ae 0xda12bc081009e)) (q (w 0x302c27386810bc6 0x1aa42a180270bfa 0x205201bc32d004f 0x95c58e832d004e) (w 0xbec02780d90196 0x46c02a88550102 0x13c065805501b2 0x20621583f2804f))) (q (q (w 0x4ca013c027107d 0x5e4099411b9742 0x1ca2099c543093e 0x5e625184a50aa6) (w 0x2c72013c02710bd 0x36440a4037806e 0x4ce34f813304af 0x46e34f811b04ad)) (q (w 0x95e1f683ef0b11 0x1f6412b80370f9d 0x20542a1867d06ae 0x9c34f81330236) (w 0x364065849d18da 0x20fc013c5d5009e 0x8c00e80b8806f 0x331a027c3a9003b)))) (q (q (q (w 0xdc400411b88fa 0xdb41128986806f 0xc840978c108267 0xd5e55387d08587) (w 0x2021cac0a50171 0x49c5b840818802 0x34c07186bc824f 0xcfc67540d38636)) (q (w 0x38e07183da8637 0xe0a1e5c11d00c1 0x2252132c26304ca 0x4840b5438380c6) (w 0x29241eb412181b2 0xf5e09380d287a7 0xd062e6820d0681 0x2d6a1ffc8f71979))) (q (q (w 0x171c450889b075a 0x2e640b482230dc2 0x1252215c11d0c9a 0x1ee40db444589d2) (w 0x4961b78125117a 0x1ea2038c4e900e1 0x30c441f41b783ce 0xb1e13d82c689d3)) (q (w 0x67e0d0819f05bd 0x16e02d83971625 0x34020d0c0571671 0xfac33c82df8236) (w 0x108402d851d0a1e 0x17d202dc89b19ba 0x2c8a27cc687052e 0x143e2ce85990a1e))))))) (q (q (q (q (q (q (w 0x2bfc2ff8a2d093d 0x2d9a24fcc8f0d2e 0x1d5c381451d823a 0x162602c8b268a4b) (w 0x28aa23ec47d1901 0x1bfc38186b501ae 0x176159805c8bc7 0x12822fac4590175)) (q (w 0x34c67542bd857a 0x67c2ce40d385a2 0x67e2aa844b19ba 0x1d8c3d687a100b5) (w 0x1734392872b0e5a 0xf5a02dc5550c92 0xb443d2873b0266 0xb3c02d819f19d6))) (q (q (w 0xdc2758bfc80b7 0x29e401b419f96da 0x2de49e80b687af 0x182e2c9864f16c9) (w 0xd1c30f810b062d 0x1e64447889b0842 0x1554324859d0f36 0x1896322844b0986)) (q (w 0x18940ef8a911045 0x5f2312c845064a 0xa644a1807512ae 0x7a441187f7026a) (w 0xc9427581db03be 0xb4401881288533 0x187c31980b7111a 0x226c4628421068e)))) (q (q (q (w 0x1e6438886cb111e 0xa642ce87a50f36 0x1924422862506c6 0x55c22584c30aaa) (w 0x192402d86450416 0x2052018c20b0986 0x13ac42d803117fa 0x19944728c71107e)) (q (w 0xc642988310caa 0x4741b18a051089 0x164433c8b210216 0xe5c447889b118a) (w 0x2efc3cd87990722 0x282c031859d0aee 0xc401b88010c16 0x155432a84c30896))) (q (q (w 0x20c4429885b0c92 0x1e62018c66511ca 0x8dc2ce810b0d92 0xd54324855515ca) (w 0x14c4120853d10be 0x127c411405b863e 0x19e42a5855710be 0x1b84447889b0c3e)) (q (w 0x5a41cb83af0dc6 0x193408e868f07a6 0x79c031805b108a 0x200432a84c30896) (w 0x20c4429885b102a 0x29e4018819f006e 0xd6c1eb40318062 0xc442c405b8d52))))) (q (q (q (q (w 0x492018cc6d00b6 0xd9c345405b8ace 0xe4c38740b78cc6 0x1582094c5c9024b) (w 0x17341c98bed0c72 0x135c5ef419f8416 0x327c349877a846f 0x135c604429996f6)) (q (w 0x6f40df8164868f 0x132c0708164837b 0x147c1a5897c837f 0x894678435583ce) (w 0x15b429385b087af 0x174c2e58614893f 0xf5c4ed83068a7b 0x158616780cf01ba))) (q (q (w 0x34e2305c64b16f9 0x185625f8475091a 0x18fc0728b7f15e9 0x18962e585c08c3f) (w 0x1fda319c1fb0fed 0x21820f0c82303c2 0x932330c7fb00be 0x82c0318a41051a)) (q (w 0x6c045825a8cc7 0x48e09186b68cf3 0x19d2316c62d1a29 0x1a32338c6710c52) (w 0x27b2340c5590bde 0x50c00546878a5e 0x440b2414b8296 0xd24170401182d2)))) (q (q (q (w 0x197c32e810685c3 0x1b261918c12820f 0x29ba1ffc2cf07fd 0xc841198259066a) (w 0x11d450f42598586 0xc860ab86210a46 0xfe219ac09d106d 0x14ec60043f987fa)) (q (w 0x354073812a8c43 0x35467e412b859e 0x1bee1d784a08dbf 0x3de28b812901ed) (w 0x3da386c71f0569 0x1f0c2ca40f78896 0x1c76070819e8e1f 0x2c2a199c50d0665))) (q (q (w 0x2d4a38fc2110c8a 0x133438e47219426 0x1ca629b849a8e3b 0x17442f4832b0cd9) (w 0x17a626b84b08657 0x3da3a4c69f1369 0x18d425440f78992 0x1d5e04b81b08ea3)) (q (w 0x1dfa3c8c5370925 0x124a3cac4871612 0x83c56847a989ce 0x1ede322845b0692) (w 0x11d42d98a0f0b69 0x18fc67347b9897e 0x112c0948cbe8f87 0x1f364478c788253)))))) (q (q (q (q (q (w 0x2f9a272c4e50e51 0x15ac5f3456f8ade 0x18bc31a84a48e53 0x18d431481ac8c5f) (w 0x1ad2314c66b035b 0x1b41ca47cf819e 0x11d439088968fa3 0x22ac33847218982)) (q (w 0x1f661dc89128fab 0x46a30fc34b0c3d 0xb4a08dc569025a 0x3132096c0cf0416) (w 0x1aba169c643111e 0x147c47245698d62 0x195a3f5c7a50b3e 0x271c12647f589c6))) (q (q (w 0x1ffe28d859e8ff7 0x10ba224c0630891 0x10f4523442f8052 0x13140db480f8aa6) (w 0x11f41b58c9c836f 0x193461e8cc30022 0x18c4e38a408023 0x11f61e08aac86d7)) (q (w 0x1d4a409c34307ad 0x15ac2594817883a 0x15ae2678a3a8967 0x139240cc52f0929) (w 0x3cc24a44e581f2 0x208629b8494903f 0x1522098c1310969 0x2f822a4c3ed07e2)))) (q (q (q (w 0x13bc52b48258aaa 0x221446384a8908f 0x6b43e148498cb6 0x213625f874c9097) (w 0x171a428c0e91a7d 0x114c2cd48618bfe 0x4dc0a4832c8b37 0x18fc25e86fc90d3)) (q (w 0x41c33746fd8aaa 0xf5a083c28b0cea 0x32c0b0428b85aa 0xd9c1b68b848ceb) (w 0x1924671888290f3 0x173c158861890fb 0x155408e887c9127 0x16402886b6913b))) (q (q (w 0x22de26f8ce8916b 0x256a45ec4d30961 0x17cc35d445188a2 0x33822f0cb970bc2) (w 0x9d42f086810be2 0x167213ac5bb0b7e 0x30522dfc55d03c6 0x26c20945e187da)) (q (w 0xe3c508409b8742 0xe8627c868a871f 0x1652034c0690729 0x2122209c559087a) (w 0x50c18c44f98ace 0x145c23a82808287 0x156607e8af68503 0x159e5f48965167d))))) (q (q (q (q (w 0x2ea2f9c1eb17f1 0x159c38c40a5814a 0x16c2345c4d316ae 0x10f42ad46bb8402) (w 0x212615386068ab7 0x22fe1d1814b1759 0xbe6447839305f1 0x10623e7c0dd0f9d)) (q (w 0x1674462889b0c92 0x9ec14244198aaa 0x313c4bd427b866e 0x86610c8233063a) (w 0x2572142c4630fa1 0x2f4433d83ed084e 0x28d454c83bd0576 0x18f4199431d864e))) (q (q (w 0xf1c21681ba8667 0x122431c8bec8377 0x18e607f802a885b 0x19ee4fb8ae715d5) (w 0x1f4607780ff0015 0x20164028055100d 0x230e41a8055106d 0xf8a298c6a70a61)) (q (w 0xcbc6a448c78772 0xecc2928d2c9193 0xc1469683068a4b 0x23465c58d109197) (w 0x235659282970dc9 0xbba45bc57b116d 0x190467b42ef83fa 0x2de32580b691bf)))) (q (q (q (w 0x1b3a3c8c4e30f21 0x193409346cf8c7e 0x16e324805a824f 0xb82474c6431899) (w 0x132409442e18c82 0xe3e264838e8253 0x14922f9c4cf0be5 0x13141e545258076)) (q (w 0xb7e32682de8797 0x203a3ecc3ed0fb1 0x78c109480f875e 0x220626388808427) (w 0x8aa1aac64106a9 0x192413f422b899e 0x74e26281d284ff 0x1122190c0db0641))) (q (q (w 0x190c3144449899e 0x1e5631f87948c53 0x1ef41f5855f0741 0x13dc33747478e8e) (w 0x110c50b44f78cba 0x1afc69b8cec91df 0x23d659e805900a2 0x1f843d5826d0c31)) (q (w 0x9b631587e30f8a 0x23de167864105c5 0x23600380090119 0x91a47ec65b0951) (w 0xd2c4694903973e 0xcbc18248d38c82 0x26414243318662 0x21065428840850b))))))))) (q (q (q (q (q (q (q (q (w 0xd92482c0f10929 0xc1c251841d0526 0x228444d8b53197a 0xd9608e864d059e) (w 0x19345a988170945 0x37c0b34817823a 0xcbc4e7490980ae 0x9dc2ec8b40865f)) (q (w 0x9de337866b0662 0xf92485c5730d15 0xeec2f4491984a2 0x247e4fe8166923b) (w 0xc3c490c3231895 0x248e0038aa902a6 0x249e23a84bf0b69 0x244a009c5c90025))) (q (q (w 0xc02204c3df0812 0x2e32398ca9d0e62 0x14ac28349298a6e 0xa5c38d452b8326) (w 0x17e40b189309277 0x24c6578835282c7 0xe6c44d82df110d 0x30dc16889330e4a)) (q (w 0xb3c23a80670c9a 0x90c4ea42df8416 0x1e3c37586cb02ce 0x474070888700f6) (w 0x90e167864d08ea 0x92412382b300c9 0x7cc12b89b680cb 0x91e3528c5683e7)))) (q (q (q (w 0x854427424986fe 0x8561db83790fa2 0x2f6212bc3bb09b9 0x18c43f493d9a6e) (w 0x6840b5487f899e 0x2c8c3ff41a182ca 0x33d42a9854d07d6 0x10442f547ff898a)) (q (w 0x155446a42898512 0xe7636d839c8823 0x12a221ac3bf0869 0x243c1ce865f0a2e) (w 0x2eaa1cec5d30666 0x28e418246db875e 0x250632688a11136 0x273a2b3c56712a1))) (q (q (w 0x18f460c4943883e 0x252e10b8c1c928f 0x34da464c8c90cdd 0x22d40b581690226) (w 0x156c08683eb0eda 0x19aa089c55111de 0xfee28d859507f6 0x239a2a8c5db1125)) (q (w 0x63c0d9455b8a1a 0x44e0f1811291cf 0x240a477c65b12a5 0x240e112873b0e22) (w 0x15be394856f07e5 0x11260f185570891 0x1ca6447889b0579 0x125424c84e70751))))) (q (q (q (q (w 0x22343188c2892a7 0x2d436c87668c63 0x2d602f844f15b2 0x1b5a4abc6d70015) (w 0xb5c14549598276 0xb5e28b84868517 0x1b12080c1011199 0x6f454946c581c2)) (q (w 0xd2437e83070946 0x23dc08e864d197a 0x1cec23a8517059e 0x226c3c186cb0dd6) (w 0x191c07089af0ef2 0x2336583866a837b 0x256e17088f306d1 0x312420f846119b5))) (q (q (w 0x19c3ad87850766 0x145c23a82cf05be 0x19e2aa86490cb6 0x262a16fc55d16a9) (w 0x11862aa87d30c6a 0x2212295c56d0a55 0x24e239ac60b0e6a 0x62c16085990182)) (q (w 0x2860f580610142 0x243a060c2630bd5 0x155425b45eb91be 0x257626d8b8e9273) (w 0x1f0436588fb13e5 0x12d24b2c6470f92 0x3844d743118622 0x21624b3c4c50c82)))) (q (q (q (w 0x15443849798d4e 0xdc42b498190aa 0x265627188589307 0x9e4553884f1a8d) (w 0x213e62582331296 0xb2455483ab0109 0x181c1f6884f1a4e 0x2161528c4b0d2a)) (q (w 0x2a9c164c5690441 0x2514005813f018a 0x1a54042801b04aa 0x299451a8233054a) (w 0x328c65a8c69156e 0xb22042c3231896 0x31413c829b0d42 0x248c00586c904b6))) (q (q (w 0x21449683bf07ba 0x2adc6518cb51896 0xc8c5818c6914ca 0x1a5418a40858466) (w 0xa6e63482330646 0x21944218393162d 0xa96284880910da 0x38442f82df16ed)) (q (w 0x157455142c98c8e 0x200c40687fd0b92 0xb2442a42df9016 0x6c40ed82a505be) (w 0x14242a38021004a 0xcec2f3867f0d92 0xe2455386af00ee 0x20fc156827b06ae)))))) (q (q (q (q (q (w 0x333c0a582190036 0x8cc52f84d30bd2 0xd8c6348b030976 0x10cc1f883ed0bda) (w 0x2afc608810b1092 0x21414d8921054e 0x260c35740258646 0x123c13c811e8433)) (q (w 0x1abc10c86b105e2 0x4c42b411f89e6 0x2154009c85b10a6 0x9ec08f84e30433) (w 0x2c0c25d8c690646 0x2484153884907da 0x9601280850536 0x9a4110833705e5))) (q (q (w 0x2c09f80c5154e 0x6c12a825b007a 0xa9c6088233004a 0x96191829b1242) (w 0x2c1ab802114c1 0x5c40ba813904b6 0x9412c82c3026a 0x212441484371822)) (q (w 0x8cc191829b054e 0xd5a012c9211606 0x2aec12d80210172 0xb0c09a817102ea) (w 0x1aba010c23304b2 0x215c42a803709c6 0x53c0628c1b0026 0x9ec6348b030976)))) (q (q (q (w 0x2ae205cc0851242 0x172406c844f03ca 0x216c42988150fee 0x27dc0d8883f1002) (w 0x13400c8077002e 0x71c1878d271576 0x9ec05c813f039a 0x8408583ad0976)) (q (w 0x12b41e384270862 0x2145818921008e 0x249443540178646 0x86200cc87310ee) (w 0x2b3405d81af12a6 0x264435740778976 0xbcc03b85ab0406 0x4fc0628aa70442))) (q (q (w 0x6c12a86790016 0x8cc1918021002e 0x109c1f6892118d2 0x2c0c25683c70862) (w 0x22a00bc047010a 0xc8c3648255057e 0x17244b940218466 0x13442d885310b2)) (q (w 0x9e4444825b03b6 0x126428485490042 0x2c1d482c309e6 0x2c0c25d82330646) (w 0x2141e383ed075a 0x2aa410b82588043 0x2c062802080ef 0xddc1bf819700ee))))) (q (q (q (q (w 0x5c65b893518be 0x11c25683c707e2 0x944968319095e 0x8cc0428b031242) (w 0x26cc25040178646 0x961178c8c8043 0x212a023c9c50c51 0x2c4a03bc5d30b92)) (q (w 0x1641cb871f0ebe 0x11d403b40858b92 0x5644d340b98a2e 0x47e28b865b185e) (w 0x3dc1d6854b0961 0x5c42240f78252 0x4a61058b0c802f 0x2904194803b13a5))) (q (q (w 0x18c2e587090ebe 0x241400541358416 0x1ddc1f14139971a 0xeec483813b02e6) (w 0x1df20b8c4eb175a 0xeec25884b502e6 0x234139417589be 0x6e42b983590672)) (q (w 0x119404c853b0b62 0x1534458408d8402 0x145c03b41978cba 0xd14157890e838f) (w 0x27941c883af069a 0x275c4b988ad032e 0x112c2e5851f03ce 0x18f42e984cf00c6)))) (q (q (q (w 0x164432485f6832f 0x1c4c44d87c50f6a 0x16741d787990f3e 0x133c031844b12ea) (w 0x80e17482cc839b 0x208210bc5b91089 0xd2c40a821981f2 0x88641888010f2e)) (q (w 0x20fa119c3251001 0x85e00b82170442 0x1b1c49281ff15bd 0x20fc4208ac7097e) (w 0x200c492880c83ff 0x4f40ff80188443 0x81419f82211082 0x2bac4bd82f3043e))) (q (q (w 0x6641f853110aa 0x3ac4a68add0015 0x6616c801901f6 0x214c2e58563124d) (w 0x1fda075c5d31062 0x20c442989a3109a 0x5f4097800b00ea 0x394692818115c6)) (q (w 0x6441f80eb0196 0x85c00b88550ba6 0x664008a65108a 0x5fc42889010015) (w 0x4f469288150f8e 0x1dcc3d682e680eb 0x14c457040eb8416 0x268c03a80eb107e))))))) (q (q (q (q (q (q (w 0x172c26c813d160a 0x5c418880110ae 0x6410b88550ba6 0x200200cc8450466) (w 0x10d200cc01909de 0x2ac4005407588d6 0x11ac1dd8435103a 0x13467f832881d7)) (q (w 0x384216838d07ce 0x215c260820b0b96 0x13b43fb846b01d6 0x1b8c384805d10a6) (w 0x82c38e8563166a 0xd0c41888450b96 0x6400b85d30c82 0x3ac3cb883081d7))) (q (q (w 0x1d442940eb802e 0x2c016832900c6 0x1c2402e87f709ea 0x1e5c19f83430252) (w 0x241410585cb0ba6 0x3ac42a853709c6 0x2cd438440758032 0x1d410087f700ba)) (q (w 0x6410585cb0ba6 0x87a02ec0171062 0x30cc29b8103085e 0x217a03ac31f09c6) (w 0xdf44298855124a 0x81419f835315a6 0x2adc03a897b05e6 0x49464b40eb863e)))) (q (q (q (w 0x214c42a8063099a 0x32c3e88add0216 0x1d4418865501d6 0x17441f831f156e) (w 0x17600c8017108a 0x148c58884cd008d 0x205442a80478ba6 0x195402e801910a6)) (q (w 0x1d6422831f156e 0x211403a84e30b71 0x2a9c1b08bce80eb 0xc7c5778add028a) (w 0x17045eb867281d7 0x1dfc24687ad0fca 0xe4c29181ad1622 0x18f44198835195a))) (q (q (w 0x20cc2e985c90fea 0xc7c55b80751022 0x17400c8017108a 0x20541a587968033) (w 0x17400b883100eb 0x218a00cc019107e 0x230c402886b0e3a 0x215438e885280bb)) (q (w 0xdc540805c81f7 0x31ac00b8d43107e 0x21743558c55108a 0x6442e8c6d0032) (w 0x263c596800a8033 0xc7c578835313ea 0x49669b874080bb 0x161a00cc01910b5))))) (q (q (q (q (w 0x4f6459812f851a 0x5f639587ad11d1 0x2d5c0a5c14b12ad 0x4c20bfc5430396) (w 0x97434c4131875a 0xd0c0948134835b 0x217409ac7970ba6 0x214c42b802703ff)) (q (w 0xc7c41f832510b6 0x21141198655108a 0x130c36d87048403 0x22d4407876c842f) (w 0x56e26180cf02b6 0x80600b82011061 0x1dc2110c0171061 0x1ffa12cc5990a12))) (q (q (w 0x1ffa12dc2c10d7e 0x24520d0c4c50342 0x2c09c83a3118e 0x78c411804b0f66) (w 0x215446e804d0342 0x1e6c4d78cff0652 0x2cd42b186e30e12 0x131432282010792)) (q (w 0x1e5c1a588150686 0x21742e98ac50fee 0x215c013885b0b96 0xc7c41f820b064a) (w 0x2a0d0c8450442 0x1ecc34382ad165e 0x57c411824d0096 0x1e6c12d81db03c6)))) (q (q (q (w 0x1b7435786e30e12 0x215446e877b0252 0x32c07080dd019e 0x2b1440a87f70342) (w 0x21743cb85d30696 0x82c2e58027098a 0xc9442d801910ae 0xf24422831f107e)) (q (w 0x211411982210402 0x686119884482bf 0x78c21d82ff037d 0x42c5bb854b103a) (w 0x2ac427e84b10296 0x132c42984db0776 0x5c41888550e3a 0x57c422831f107e))) (q (q (w 0x1784239414b8342 0x2c0a480790852 0x25742128ab10962 0x136c1dd8bc309fa) (w 0x5fe269817e8293 0x2eb42a5822b10a5 0x22fc0a44201967e 0x2ddc2ae822b10a6)) (q (w 0x217c40a80d90402 0x216c00c80171062 0x5fc505831f107e 0x684422815f0296) (w 0x5260af814b0e92 0xa6432a81ff10a5 0x57c0d081491062 0x211442d831f107e)))))) (q (q (q (q (q (w 0x18d43ca414b802e 0x3842e98517119a 0x191410585cb0996 0x20c40a5885510ba) (w 0xc7c41f885b002e 0x52e42281490342 0x20fc4da8bef01f5 0x1abc0d0815f063e)) (q (w 0x21140a480190296 0xad20a4c0171062 0x105c652837104e2 0x1d541da85ef0d02) (w 0x27ac45a86b50e46 0x23144b787c5021a 0x17c02c80510dd6 0x1e943cc879d0f3e))) (q (q (w 0x17242ae85bf177e 0x78c1c984cf0896 0x436264822880bf 0x52e4008a5f1089) (w 0xb420afc1490cad 0x27441f417f93de 0x1274429871d0343 0x8840a48b050296)) (q (w 0x52e0af84d310aa 0x215a0afc1170891 0x4d442d41ff8296 0xb64013885c826b) (w 0x52c09a885702ae 0x200209ac8530caa 0x4d442a814914c6 0x217402a8856826b)))) (q (q (q (w 0x214c09a8cbb0403 0x2e0209ac85b0296 0x6e43d6833f0fc6 0x8e1c680230902) (w 0x88642e8a65006d 0x145c3ca80e102ed 0x82c2e58475097a 0x52409a85d303fe)) (q (w 0x4d451a885510b6 0x4d40ff82210292 0x5c41882d90292 0xe5c28681cc826b) (w 0x196c5df88b11166 0x18c2e9863d0aaa 0x214c42f885d0896 0x28d40188655098a))) (q (q (w 0x3ac00541cd9002 0x3ae10f810301e6 0x53c02e8a0b1001 0x1c00281050cf6) (w 0xc453181cd01d6 0x201a02eca351062 0x20c402e809d14c6 0x2a0c2ea86ae80bb)) (q (w 0x17641f805d10ae 0xbcc10280cb0f29 0x8142de40eb9406 0x1eac4d780cb12f6) (w 0xcfc33887e111f2 0x11d42e585d301d6 0x217428b863f097a 0x214c0cb881481d7))))) (q (q (q (q (w 0xef460b814f9002 0x3ac0aa8855146a 0x90442e88310482 0x4d441f805d10ae) (w 0x211400b81490296 0x216200bc85b0032 0x1cfa00bc0170032 0x660b38cff0222)) (q (w 0x20c402ec0fb1001 0xc94541883f01d7 0x1ab46158a7d0646 0x5c4228aa5002e) (w 0x155408640fb90b2 0x22cc2ad410d88ea 0xb3420884190b32 0x231432d85550c92))) (q (q (w 0x4463f287a10fb6 0x1f5a09ac5fd0639 0x188a0a4c073046a 0x3064dc823d0182) (w 0x52e2e3824f0809 0x215a0aacc691089 0x145c070885f0dfa 0x26bc3f482cc832f)) (q (w 0x132c070885f10ae 0x7fe42a8233039b 0x88642285c50621 0x2a0c41f84d301d5) (w 0x194c192865102aa 0x2a0c4c14229908a 0x21744228653064a 0x260c42e42298452)))) (q (q (q (w 0x1944541822909b6 0x8a64228653064a 0x215c26984db01d5 0x194c192865102aa) (w 0x8ae4228a83107e 0x734043895f023d 0x145c0708475032e 0x1554341849d0c82)) (q (w 0x8ac18588dd010f 0x20fc32884bb0452 0x5c07d88451506 0x1c440ec827e823f) (w 0xd7a0ecc7670eba 0x1ef4005800d1672 0x231413f83a10476 0x2e6a120c6490aaa))) (q (q (w 0x33bc550824d9752 0x1c943cc866319a6 0x1b6c12087db0e0e 0x82c2e687b303b2) (w 0x47c42a8063102a 0x15541aa86410c12 0x8ac18580870cb6 0x20fc32884bb0452)) (q (w 0x5c07d88451506 0x96e0aa8830823f 0x47e12d811f1045 0x5c42f82491045) (w 0x214a08fc11f108a 0x6b40b183ad0706 0x217c41885f9048e 0x194c328815501f6)))))))) (q (q (q (q (q (q (w 0xc2c1158845002e 0x4bc3fd4155823e 0x18c2e6836b112a 0x2d4446e820b1166) (w 0x196c324808704b6 0x155c08b81e302aa 0x8a4115830b023e 0x2a0c41f86510976)) (q (w 0x21e42280fb002e 0x1fec5a8813d06d5 0x18c267811703c6 0x33e208fc20b0b9a) (w 0x334c6828cef1752 0x1f6c38387250cc6 0x47c41187b30482 0xebc1d88355102a))) (q (q (w 0x196c31e85550c92 0x82c2e68063099e 0x17ec48a8814823f 0x2c2e3835516ae) (w 0x2ac45e082210a96 0xeb408f8857117a 0x1aa442e865b0c12 0x17432780fb099e)) (q (w 0x21c422831f107e 0x4be0ab83c9002e 0x254209ec91516ad 0x55609e800b01e2) (w 0x2054505834b0241 0x1b8438380188243 0x76413f85890033 0x8ec63780cb10ae)))) (q (q (q (w 0x173409e815512a2 0x55c1e4805d0c9e 0x20fc1058121025e 0x133c0318845063e) (w 0x5c04386a910ba 0x32c00c416381f6 0xe343d984970482 0x22541ea85891046)) (q (w 0x173403184cf03b2 0x8845f140198416 0x58c20a801910ae 0x174105812f0242) (w 0x182418f864f107e 0x1aa442e865b108a 0xf240ab8017010e 0x6603180fb099e))) (q (q (w 0xef433d8659043d 0x35c49d41218206 0x21fc4c58b91069a 0x4444be84b70e86) (w 0x18f440a8a0b0a3e 0x19242aa84cf0cb6 0x334c677824c81af 0x1f6c38387250cc6)) (q (w 0x113441187b30482 0x47c36d8ba7112a 0x48441f820b03b2 0x182454c885701ae) (w 0x217432d863d108a 0x3ec26781570d52 0x21c2e68063047e 0x27206bc019002e))))) (q (q (q (q (w 0x35c075883f1a8a 0x55c07d858d0032 0x283200cc23f0792 0x1ac5e8813f077a) (w 0x34641d682550036 0x1fdc40a84a1058a 0x1fbc55086d112d6 0x1bdc2aa8b250f32)) (q (w 0x32d442b83630216 0x21743528a991242 0x294c07d84cf0d52 0x21c00c88310646) (w 0x180a035c845002e 0x35e42280fb0b1a 0x2c496861d0035 0x2c0c6088911095a))) (q (q (w 0xc8c03580d70286 0xf2400c883114a6 0x55c00b8087108a 0x195c11085c68033) (w 0x2f0c005881d0c36 0x211426d83bb1562 0x28200dc017010e 0x1de43cc883112ee)) (q (w 0x9fc3fb8cb50dc2 0x211411d804b028a 0xa0441184cb0a2e 0x1aa442e80fb0c92) (w 0x64429801b10ae 0x1042035c017010e 0x107c4e78779118a 0x1b141a480a18686)))) (q (q (q (w 0x20fc3c281ff12ce 0x195c2658649063e 0x18f435288450c12 0x215c354885d01f6) (w 0x215400c88530036 0x1b1206bc017010e 0x1e144b381cd0142 0x26ba050c4cb0c92)) (q (w 0xd8c0658b250fd2 0x28441f83170cf6 0x132c2aa828304d6 0x282c49889f48143) (w 0x65c3e9800b107e 0x1a94422810b027e 0x208c23a84cb0a2e 0x1aa442e80fb0502))) (q (q (w 0x28400b808710ae 0x208c03580d70c9e 0x211430488550502 0x1aa442e863d0d4a) (w 0x215c32480fb0aaa 0x21c00c88530036 0x32c12c406b802e 0x1b843cc81eb0316)) (q (w 0x8ec025827f0fee 0x2c0c41887b30016 0x20fc1aa88150202 0x13144228a35063e) (w 0x3ec00d88570aaa 0x139c354885d0cb6 0x21c00c885300d6 0x1b84030404b802e)))))) (q (q (q (q (w 0xefc3c9827f0fee 0x250a030c4c50476 0x841b48343052e 0x142433784b708c2) (w 0x444030800b120a 0x12c411811703c6 0x20fc1aa88150202 0x139c581831f1062)) (q (w 0x192403584c5146a 0x214c00d88570aaa 0x211407d86090032 0x1aa442e865b0c7a) (w 0x5da00cc017010e 0x6e42280190466 0xb3446a832f0cdd 0x123446287e5164a))) (q (q (w 0x1f0c4e185df0ef2 0x19240868475087a 0x145c32d863d0aaa 0x297c42b404b8992) (w 0x215400d88530096 0x64119880114c6 0x211407d860910ba 0x217c00b80870d52)) (q (w 0x5e00b80870d4a 0x153413b86370b5d 0x221c06d80d1083a 0x226c48489af16a6) (w 0x1cec37588fb1156 0x19343d2879b0f32 0x15442e863f08ea 0x240c38b4019823a)))) (q (q (q (w 0x5f4677878305c2 0x18fc2e6820b1386 0x100c1ef401b859e 0x1ba45224061873e) (w 0x187414f82c680d7 0xbda043c9b90b8e 0x41419640a181e6 0x17da06bccb90936)) (q (w 0x240c1f084850f7a 0xd0c3d8875f0f82 0x1e5c24081290692 0x173c326820b0ba6) (w 0x1202075c2cf0896 0x3ee10582d11776 0x436293847d0391 0x16ca088c5d30f99))) (q (q (w 0x134c2494117898e 0x1d8c08d8704823f 0x1b9c1c888a11136 0x2d440b4868f0dc2) (w 0x46e08e864d101e 0x251a01ac035102d 0x9424c83ad071a 0x147c40a8103076e)) (w 0x172449a885d0a12 0x90cb1f10b6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,220453289377796),(8,37728824822164751478158832505188415205695633408006),(9,77682339311275587821830229),(10,10920940888539839766533),(11,54),(12,3936235351289258897145924820156987228704546841),(13,539028040783752806234129467503272595464233),(14,7674732831760427630725),(15,66800826099900788803485832),(16,240188780772721991279255486486),(17,299481218375396345892905519717459902136356),(18,140201021530281),(19,9334863232798682423321),(24,1139527817136242775),(26,465521233547863869795432815768589085909001),(27,139100301754455),(32,963883583378350217),(35,37783101295538915458129945),(36,118761685573767),(37,38388006963239394103435337),(39,62871669792371028689821838),(42,16979255381),(45,572005537026596895),(46,954873082366304297),(47,2576145823432264988264966830415897),(48,8154433775210881163462),(50,402913099889380477215662886066372529405956),(51,21104029974472963140662540040533352489),(52,62870046294220767264604295),(53,10367633169959751163924),(55,126035018231850567370989621),(56,7859249834636969451655),(58,702630268930269225),(59,37783101241497370002866249),(61,232759326963785807757710770198),(62,132505044328614),(64,131406270963909),(66,279807093454690244317512146949),(67,636361028994458911303009632390),(70,21925033690560495940328908781866584545206383837329),(71,900812294652559497),(72,131953274978448),(77,71334740861516989435453573),(78,815204864639705113),(79,314474553264290115619553525808),(80,959370086870974611),(82,62870636594538024132509831),(90,18777455028960228797898645005754572812),(91,1720444882952609847),(92,37783101264015368273961033),(94,11400484168065083408392),(96,41875570517261660418607913326853021830),(97,126033542186047456325828627),(105,93089243690403532552511494),(107,4462664967283055145951030502817925),(113,1387137825643929605),(117,20937876514616649996721820475861671977),(123,65289926922153752879865929),(125,309519165812978223245628350484),(128,972894630990553221),(131,940887324973705647062472310844),(132,1711471770639220849),(134,8302030247448633057428),(136,1878069771674386500),(137,871594416043345451372217884697),(139,84628017435285879810891796),(141,11419141312442184278915133500243946071113603284996),(143,120960709206212),(144,5172541867005177714892950580428873),(145,14646962509548863242244),(146,1825632291587963895034966016434182),(147,11437373169107428777991),(148,15385147566807795015721),(149,421969742839399216664811600057862973464582),(150,287228688692211927766289031187),(152,972895727280873543),(153,93696437024583479422476329),(154,623994625439591663108569243805),(156,8117540287063193264262),(158,972894631326097541),(164,77682376213771486198308999),(165,77380144857949219730170025),(167,495223169429490290987505475625),(168,963870386419859607),(170,7969952819826276933766),(173,16118715081180972728989004780991062025),(175,29319661219451688064376857),(184,968391031363412121),(186,72543814286607205581136016),(188,465525886028393280825310219089605591900164),(190,1391669465166979108),(191,217893467026195894768352002056),(195,1148557009308057772),(198,1270082716897075218),(200,16980312160),(205,708130115659372115451963482134),(206,139644487065687),(207,3247009803076939096084),(208,436896446344929305),(210,703187724824897537175839735820),(213,8154415732221512163463),(219,84628386433217747979804692),(221,9408803357876647608454),(222,309514329519489540355665600537),(223,84628386424209449414762518),(224,2393557084698662332589892580884502),(226,217903744076398367667885776903),(227,37783101264015368139718729),(228,981903480318443668),(229,1139529467276009619),(231,38085775287639561577226270),(233,15237582615368918556697),(234,628940642055360348704992313486),(240,86871082541081),(246,106389641527147773028409361),(249,42540468503560865471002480447170674833),(251,8818476012422328213654),(256,14362312789),(257,2576175538829796663165456852115536),(265,29319698144468880494632980),(266,631410175347196641641105711261),(267,54500457437967902225179079401522921476),(268,1013428677709635737),(269,828761848849604741),(270,103916265341093),(278,8892159402078050238597),(280,529900603873446858035872211110),(283,17114603735),(289,232759326963799318556794232857),(290,972894630655205523),(291,17114734782),(297,15973531687),(299,968388282584080529),(303,2555739608943097776962134851239940),(304,4575067281746162917404),(306,105015575683230),(310,115154353768900027180777517),(311,56826191999934962934694036),(314,34897321296804693405837942522343605382725469978682),(318,887310293809823892),(320,37783285731455555479003161),(322,61964864567030738534408327),(323,110514274451588),(324,16913375373),(325,2029371555881054167044),(330,13577312602188096593959),(334,8437774580403684574902514461474823),(347,972890232943943813),(350,59157582688701210109642512751053160452),(357,140204712763580),(358,14093884498193632993367),(360,1387137825644027924),(361,1878058224922992676),(363,841837009926003066741801500692),(365,812120101421584147895967621137),(368,11363757328498919055401),(374,17114603673),(375,8117414155484079988869),(380,126035128903323205012987977),(382,38388006895679902000422967),(384,1396149973036613654),(388,1950163645703176214),(390,123709756727497),(393,124825944730198607066210326),(397,1387212592636117033),(400,4543569271289854405149543056482326),(405,517271073270058844266171789271034418380916),(408,11437512783995016241174),(409,1711436585126076507),(410,7896021707445729148953),(412,544759509646406076895413289100),(414,1603343595321532489),(416,1603345243917590533),(419,16980386007),(424,1396163716931960851),(425,103915996954781),(429,16980517045),(431,8376949636931509705140114309693444),(434,562162422714974528704696447195724034441241),(437,217899511765974435655487528982),(442,391217465381057425583852937269),(444,9408654724793481027741),(445,12986944727638752878617),(449,29319661187924841405341721),(450,2695479),(451,139650796011678),(453,314474553079705551050744520733),(455,102762974748764479068676169),(458,62870046294216368882516103),(462,517249969199413072931961358842556555034628),(475,828761848916713620),(485,84628386433217748785111057),(486,103367511418528140332621849),(489,2109588500407897883215809248149512),(491,17531453724441157293981700),(493,1387137825643855877),(501,224306412503116),(507,1603350193800618061),(508,99135754550050072937701446),(509,7708187196958725059795520710180941),(511,287228385538451353318900047892),(514,1153054011731583152),(516,8154433774661326676166),(518,12101446962307156746265),(519,15100879001),(521,106390158035981836896297033),(523,13577312604388730724423),(525,17249067120),(528,124826276857160326758129737),(529,12544200349672429617172),(530,118211460276420),(533,589286058277885254934903070728),(538,972891882211385479),(546,990909029500002452),(552,106389641527148872808505361),(553,13023973324872827199510),(557,14020088513050473570349),(564,12544348970109601751113),(574,123709555400911),(576,13134644792564008910884),(578,224854020571180),(581,2352999702199755993894608833871892),(582,3514709),(591,68010158000121807321170079),(592,12617996333166656798742),(595,232759326963731751916120752148),(596,1711436586065731676),(601,1013430327178879126),(616,1139528917520589001),(618,103366404595866019775832071),(620,123709487833241),(622,7933036810931807658129),(624,123709353992393),(626,1013427027301343385),(628,139100904914972),(635,14020088509750731038780),(636,38388006967740244951490591),(637,102762974739760578751537172),(638,118761685852310),(639,1008905828105003033),(642,67405731997284298554245260),(647,1010265461698397453190225461277),(654,693273021577825671729526317081),(658,2878016373708751700007),(660,15385147558008279416877),(661,123709756268701),(668,15384967403578293919769),(670,13577366650333440639017),(679,1783495277937418316),(680,111225787599515054718165033),(684,972894627769163909),(688,65969227129974962935797569093846114325),(690,124524045330201274516955168),(691,8191327264458348757124),(693,84628386370159656816549910),(695,1013428677844238471),(699,314470925970209835031416348680),(700,1148538315999994054),(702,140202699489439),(712,56826890376898315890425389822840610820),(713,1139527816062607517),(717,2576106208444534829790038247866390),(727,465557787317747955888484384648388247961604),(730,12544182333624451407892),(731,15384980920975722356756),(746,16980279383),(752,1144037465621373086),(753,5984004106098303988306118749339654),(754,68010194893606655735627935),(756,123709958054086),(757,7707625167041774001019491640000556),(761,10330613570575056158737),(762,62569327548896196110172300),(770,140201625510047),(773,11437553313092724842521),(774,42207857236273560465335635698590482564),(776,8781614062669124649094),(778,15827828880634030923796),(779,9408771833228944466065),(783,37782178872765186451062813),(784,68010268680581851062206621),(786,107598678099293233249329188),(790,1711436585126035507),(791,12618126937555850543126),(792,7748194939520539385906407246585900),(793,123705863954448),(796,59244043621148172366184581),(797,15643388478539210309682),(810,131954817966121),(816,7822320286348798533641),(824,1711436585126035516),(826,10330847735215691055112),(832,14093884491595690663998),(834,7969925795479599325320),(835,1148538315798208669),(837,122060556394709),(838,1720444884026638398),(839,2109588500407897874208609993408520),(840,1715935236951179332),(845,123705862897692),(849,11474311713594637156384),(857,41873886802416477218356263193124708377),(859,218254266122244),(860,77380587593326034448359581),(861,68010268698602297355378833),(862,222652312633348),(863,224851335888900),(864,7969948313477736104068),(865,114912388489348),(869,3547445),(870,15237542059880044871702),(871,1711436585126027349),(872,106390084249006641569308697),(875,118761685434503),(876,3547409),(877,812120101421584155593287475208),(878,7969952819276588228756),(879,1787975784867209222),(882,14093884498194169970782),(884,3514649),(885,3547417),(887,3350811),(888,3514653),(889,972895730972303496),(890,3514655),(893,103366625961301253099692054),(896,3252519),(901,3023145),(902,2140043014223769698320),(903,240188780772721990180415242260),(904,3547433),(905,216060075294796),(906,216057927548972),(907,217707194990636),(908,120960709206164),(909,222105241501740),(910,382846104058011673),(912,26297272838395678129823769),(915,2531609),(916,69294386207643052909134141840532094980),(919,25691813727839492241530886),(920,2292093043198753985496359578574870),(922,38388006882151508784439321),(925,3547447),(929,28413003779754060390014983),(930,1144052859925168344),(931,1010274529158647982460615901260),(933,3350847),(934,34156139297190099395354641),(935,3187015),(936,1711436585461579859),(937,3320765255824928464902),(939,56825896815999337094086801),(940,17114734808),(944,3023177),(945,3481929),(946,3514697),(948,222657145061452),(949,15385134061507276587058),(950,217709342736460),(951,15790962431128886722610),(953,13134568226420125245481),(954,1878058223781978153),(960,118761685508231),(964,14295572633),(966,3514711),(968,123709353918621),(970,2535568626940410352386207677448212),(971,563012079855247401),(976,3514721),(977,1711436586065731644),(980,120960574890180),(982,3481957),(987,14020912673431549812781),(988,26297272851903727293112340),(989,7895918079571503816727),(994,3481969),(997,15237560108917600174130),(998,1878069771338842180),(999,1769943792292634630),(1000,99516339626118),(1002,1878069771338743868),(1004,972894081704911049),(1006,132505580584990),(1007,8052963399303364421297108674592772),(1013,1069657872075495201559860740125),(1020,900799093062967305),(1031,29319698144468333557448726),(1033,2535452245765937192140834678652932),(1035,56826322454573226293387794892552609798),(1036,986407079945412756),(1037,9297861642867715055701),(1038,972891882211819653),(1039,990910679572979859),(1042,2576175539736011340464121482543136),(1044,1144046262788169902),(1059,15100747828),(1072,140201625698470),(1076,7932933216593492828311),(1084,38385719337267581029810204),(1085,60450977016729466535845943),(1086,314474552378733797443608436758),(1088,2109586025132282222282367259844616),(1089,14093884498194169839678),(1090,14093884498192558907423),(1091,103367511432038939215175702),(1093,1878069769996509261),(1094,1720444882952806462),(1095,3416421),(1096,35063018228440244043776068),(1097,111225344855139287552073769),(1099,11363577188362450542617),(1100,1148536666665377990),(1101,3383639),(1102,314474552489414261885865746457),(1103,12138380987250208456726),(1104,3383607),(1105,2547993),(1106,2393542229418190921537392270819348),(1107,2393542236369772647757286555721750),(1108,14093884498192760234015),(1109,3416445),(1111,2535603292888878138225496202870864),(1114,1787969185918369801),(1115,120410952949913),(1116,2393557092255444932944096265420817),(1117,4612194978517299568676),(1118,122060220833990),(1120,11437512784544503603222),(1121,1139528367697362984),(1122,3383679),(1124,63140865403076392877940013963686559772),(1125,767611684758356772547232710662),(1127,972894630990749829),(1128,37782363340203722644037638),(1129,11363757328498918924313),(1131,14496997545),(1132,17249050720),(1133,17247993952),(1134,14563311688),(1135,1711436585125765173),(1136,2393611563733162676467502080507924),(1137,17249067132),(1138,17248010364),(1139,66496823753066854013362316),(1140,1603338647653392420),(1141,102763306749625409193877529),(1142,314470019017617729175188652064),(1143,38388006895661207953637405),(1144,17114833112),(1145,3121461),(1146,1012719580189823891986786287641),(1147,11363757332347545362452),(1148,3449173),(1149,3416405),(1150,1711437685778686044),(1151,65288783476248604302254213),(1153,1072091741169988442425332670500),(1154,990910679572783251),(1155,118210990121107),(1156,84628054382809525103280133),(1157,1013430876867567775),(1158,124523528821368310161023008),(1159,3320765255823988736044),(1161,7969948317326429987014),(1163,972890232944377992),(1164,65289669010057027776749735),(1165,3416373),(1166,123709958054089),(1167,12138353931013465473032),(1170,38388006967736395721310244),(1171,1531271707766628372),(1172,8302007727800288780421),(1173,54504960150230468946205226830360248345),(1175,1139511872942481556),(1177,217903139613466041255649902612),(1179,17181352105),(1180,2576168112700718175855900350930976),(1182,25995041419526863155535878),(1183,139103053660317),(1184,124824837894019089818902550),(1188,140754603090142),(1191,37783433305389451108917273),(1192,972894630923370628),(1193,990909029701288068),(1194,14020097521897922011165),(1196,118761685459079),(1197,37783433282871452972195881),(1198,118210990473352),(1200,2531625),(1201,959353042293112966),(1202,111526653869249869526630420),(1204,972877587151126680),(1206,38388006855147505353941023),(1208,1153061709319749852),(1212,17249067104),(1215,9445868005352512290988),(1216,1139533865390080096),(1218,1139531116677685405),(1219,11437512784544503603238),(1220,139100905914525),(1222,2810167),(1225,10920940895137580785702),(1226,14564368480),(1227,17114734814),(1229,38388006895662307465281567),(1231,1603321604082147369),(1232,17181253656),(1233,13422469189),(1235,309521886043754414385807376404),(1237,140204712566953),(1238,106389641527147772021833753),(1242,17181630677),(1244,833265998501306502),(1246,232759326963731764562383650841),(1247,122609976574111),(1249,12544200349672429731913),(1252,1080973870121197640),(1254,99135164164157825475747865),(1258,11363577185613537116185),(1260,1013431426489106636),(1261,1787959290313760772),(1263,124523971592764575579807764),(1264,103915996954652),(1267,106691540900119108827791428),(1268,34155733486841473700249632),(1269,99136086568923752506662982),(1270,1148538865956675741),(1277,314466089676622037763198541849),(1278,2695449),(1283,972894630923640979),(1284,92363875885065),(1285,85768416796697),(1290,2433305),(1292,217903744076384856869003640854),(1296,140204712902846),(1297,927853684095951003),(1302,139103053717710),(1303,279803768798005839646165598240),(1304,123709890928846),(1306,14295834808),(1310,1157563658807279743),(1311,84628054238689389224984581),(1312,10920801283548662513672),(1314,15790975927630359339028),(1320,812120101089506725772176728089),(1322,12416393268),(1323,14496768052),(1324,14295441460),(1326,14429790361),(1329,14295695513),(1330,13490389145),(1334,2393564522011669832017055712935958),(1337,14496899225),(1338,14496997529),(1341,17181712537),(1343,14564384864),(1346,15100977305),(1349,8265145769249046364316),(1350,3137893),(1355,1855551773537116201),(1357,8265118742703144231064),(1358,89464679944432381115809817),(1362,16175079608),(1365,881448370804924718791872774153),(1374,828761847171096613),(1376,287234733948656942999981817864),(1386,1603389777024712740),(1388,812122821762932697843544301585),(1396,7859218307238809895077),(1404,131944684003345),(1406,93701196901639459355156502),(1408,3456787027693052398431958172136849869298147350),(1410,14430052536),(1414,1878069771338842148),(1415,3136320334185749331972),(1417,812122821762973238486863740936),(1418,35062427820024499074736153),(1419,227807566732794247322431307796),(1420,227807566732794247322431291400),(1422,16980517048),(1423,17114734776),(1433,968373436358566035),(1439,122060220833942),(1440,222852783929030785421197803548),(1443,12544222869869589766164),(1444,102762974748767778006278212),(1447,11437512784544503373843),(1448,309520676712101926535528972310),(1449,103366404595866019574505497),(1451,120960776315013),(1454,88521356574736),(1455,314474552489265612859512143894),(1456,14093884489946423025695),(1457,990910679572979869),(1460,1139529467276402889),(1461,990910679572979845),(1462,1153060607123431581),(1466,12544222866020157857817),(1468,17181515929),(1469,122060220833993),(1472,1711437685778686012),(1473,7707625169460289786072603707146268),(1474,2250764014361342476316),(1475,10920940892388331823109),(1476,1878069771674386468),(1482,85767611424789),(1485,4132331908230449299472),(1489,544758906216522944908151144581),(1492,1711436586065207341),(1494,118211795820694),(1496,140203907399846),(1497,139103321890973),(1499,76170591758970140203647124),(1500,1085485721589112977),(1502,118761685901462),(1506,1139528917520195732),(1508,1603350193800355885),(1510,7969948313477736210568),(1512,132504440135849),(1513,8892299018614703702167),(1514,118761551667348),(1517,140202229817551),(1518,118211258949768),(1519,17114603736),(1521,132505581248678),(1522,16175079640),(1524,122060220833927),(1526,3837229041246661804052),(1528,16175079639),(1529,1855546825399664708),(1531,14094204276308305494078),(1533,9445818464105330450577),(1535,986407079945396372),(1540,16980386008),(1541,16980517080),(1543,84628054328757533280468999),(1553,77077913146324987896111249),(1554,1144046262788145329),(1555,1085468677011480712),(1556,38386715538020300621275180),(1557,17181712597),(1564,959366236768223379),(1565,123709689569481),(1566,124825059259460919809728537),(1568,10330793722806488186900),(1576,103371385356380809277882390),(1578,16980385993),(1579,140754603090110),(1580,131406539448470),(1581,13490364569),(1582,14429888665),(1584,972895730300788883),(1590,16980386005),(1593,118210990121110),(1594,109964384379012),(1602,815243898041057305),(1605,65289927187903518518485139),(1606,140201021530278),(1607,140202632143007),(1609,1013428677843869843),(1610,2878016373705731522564),(1614,1697280620208058318852),(1616,21762140573662811898560516),(1623,103367511432038389324652566),(1625,1783478785128718412),(1630,11437373172956055117849),(1636,819750800968704151),(1641,89464347903039054343864345),(1642,2353026940507397740114492508250137),(1646,106390158108042179981795401),(1655,11363757363134139375652),(1657,14020088509751603486811),(1661,2140029502325107515398),(1667,123709890871453),(1671,1783487578738401321),(1672,1783494178157273166),(1679,88521223381022),(1691,1842018978516606982),(1693,93091568245876895357747245)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1562890 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9430282b90461 0x4be08183b7045e 0xd8c2a585ed0d39 0x1f0465e85950c26) (w 0x131400b87330f36 0x22d448f8216827f 0xfac37781890186 0x78c26285531966)) (q (w 0xe4431a8a6d03ce 0xccc254867105ba 0x22ac586811111be 0xb3c061c085027e) (w 0x174c2e4812f107e 0x127458f885b0896 0x131400b811d0c9a 0x78c4118a0b10a6))) (q (q (w 0x30a0a1c1eb0fee 0x193422585d30b92 0x5c16784c5023a 0xb14202857c8187) (w 0x216c0a2c5f9132e 0x193c193883f0186 0x127427988530286 0x78c411858d02ae)) (q (w 0x1efa0a1c1eb0fee 0x16420b1c7c10e52 0x237c38641778df6 0x1e1c44788ab1792) (w 0x1864309829102ee 0x174c2e4808502c6 0x1a940a24163898a 0x4be193812e828b)))) (q (q (q (w 0x146c286858f02c5 0x20fc01b885d0286 0x51442d812f0896 0x282c0f588230fee) (w 0x474326823f03c6 0x13cc429885f002e 0xde2c68157093a 0x1c0c0b288a31195)) (q (w 0xb3c326876902b6 0x144262811d101e 0xe44088813e8287 0x21408d81430a36) (w 0x112c11f85d30b92 0x5c08e864d16a2 0x4fe42e8085898a 0xdc0ab82d9004e))) (q (q (w 0x217c3fb814510b6 0x1764316415b90a6 0x22d42f1876d1196 0x5940b480cd00a2) (w 0x1e6c39d86eb1156 0x203c28f859f0f4a 0x4bc42e881516a2 0x112c0ad883f1356)) (q (w 0x193411f814510b6 0x217c2628017023a 0x55c24e84f310a6 0x3363fb80370b1a) (w 0x1e64375889b0021 0x2fea008c11d0f4a 0x112c42d86a50bf2 0x1d0c008859d0876))))) (q (q (q (q (w 0x1fdc06688230aae 0x217c262823f002e 0x20fa008c03710a6 0x216c49b8971027e) (w 0x21442940cd932e 0x214090883e810b 0x216c06688e30c9e 0x167c2a58509132e)) (q (w 0x113437587a50b3a 0x13cc01b80110be6 0x55c24e858d10a6 0x217c2628017023a) (w 0x205450583208023 0x15442e863f0b1a 0x1e1c19f87d4806f 0x32bc3e882f30ba6))) (q (q (w 0x323c012854b077e 0xa044118037042a 0x20fc1938b1f10b6 0x15442e81bd0a2e) (w 0x193400883c911ba 0x217c2628017023a 0x1e840f687f68023 0xc1c1f2873908b2)) (q (w 0x17fc2e3822304a2 0x14bc2a083f30772 0x27b441140858a12 0x125406580810426) (w 0x171c21d84c50926 0xefc039823507ca 0x47432680850272 0x1ac28e4085898a)))) (q (q (q (w 0x282c28f80d90696 0x592035c4c5102a 0x216c429811d0186 0x33642e84c5002e) (w 0x14a44508b011489 0x33437186e10dd2 0x112c109811d0c9a 0x195c035808510a6)) (q (w 0x217426281bd10aa 0x23c446b883f059e 0x443ac885b002e 0x73c17140cd90be) (w 0x1ce43968cbd060e 0x1904167811d0c9a 0x163c02c81768243 0x1ba43c6816502ce))) (q (q (w 0x334286851b0242 0x112c08e864d0426 0x195c035808510a6 0x217426281bd10aa) (w 0x23c446b883f059e 0x443ac885b002e 0x142424a40cd90be 0x30c4d641218196)) (q (w 0x215442d87a10242 0x1d6442e84c5037a 0x30e41f801711e2 0xb40dd886102a9) (w 0xd8c1118293193a 0x30c39c8cbd060e 0x214c06680cf01ba 0x215432b806b010a)))))) (q (q (q (q (q (w 0x217441f82cf037a 0x1d6447888d710b6 0x193424e823f0022 0x217c2628017023a) (w 0x17fc2c2869c8023 0x30e20d89a0810b 0x171c040c08107c9 0xefc039823507c6)) (q (w 0x72c4b140cd8272 0x116c2f54121978a 0x1f2c1368630825f 0x17bc09787db118a) (w 0x143428d82030be2 0x130c22585c9115e 0x5c3268641059e 0x4fe2e985550cb6))) (q (q (w 0x51642a87891001 0x56e42c840f1001 0xbf442f80770185 0x12ec00b847510a6) (w 0x51428b8a7309e2 0x4aa061c85702b6 0x30c10040398072 0x226c2d740c3828a)) (q (w 0x4ae3f387db0e76 0x2622061c0c31001 0x25c433e84ab004a 0xc0a012c69f11e2) (w 0xe616783050072 0xe43b681230609 0x11a420980d501ce 0x23ec44587a10846)))) (q (q (q (w 0x1fcc3f687f10e76 0x192c28b82cf0d12 0xe61c984c90cb6 0x2002091c5c90221) (w 0x343a061c0c314ba 0x29044c980530dbe 0x1b2c1708cef07ae 0x35407387b10e22)) (q (w 0x18fc2e980fb0c4a 0x17341058393059e 0xb84677872e80a7 0x1cec3658903024e) (w 0x18fc3b980fb0f62 0x193410582cf0ba6 0xc141458300828b 0x2164277819082b7))) (q (q (w 0x5de2e9874c82c7 0x3e40dc802318e9 0xcfc1a5881509ca 0x7e442f820b0f2e) (w 0x216c41888530b9e 0x14dc03a40238d5a 0x216c41880230313 0x62441840238d5a)) (q (w 0x3e403a418990b6 0x29640118189088a 0x8e356885b1062 0x196c32587cb152d) (w 0xb3c23a863f10be 0x20c4542883f002e 0x1d642a885b10ae 0x136453d86ad0046))))) (q (q (q (q (w 0x2164411816310ba 0x8e00b885f06de 0x8c0b1c2ed10b1 0x217a011c8010186) (w 0x13bc325818997be 0x58c400418b802e 0x6464628a9682c7 0x14c429891d00e9)) (q (w 0x20c4304801710aa 0x65e07c849480eb 0x220c2a5821900e9 0x1e5c1a588150322) (w 0x13bc011816310be 0x216406188310316 0x2f9442d40239002 0x2164277802300eb))) (q (q (w 0x200442c88471002 0x1541a388568047 0x8c42e8c6d10aa 0xdbc2cd402390b2) (w 0x58e2a5882303be 0x2d5c07689590015 0x32c5f640ed8e32 0xb3c3d48495071a)) (q (w 0x28d452a820b002e 0x172c07688570062 0x62e061883110b6 0xeec0b98ad507c5) (w 0x2d1c4298b0518e6 0x1cac39687ad091a 0xb3c10580e505a2 0x20c442d85cb002e)))) (q (q (q (w 0x8c28c86430186 0x16541b7845281cb 0x42c09b854b1046 0x2a0c8c4b50962) (w 0x7a464587f711fe 0xeb41e289e903b6 0x112c26481910a32 0x20fc52a8c5b10a6)) (q (w 0x215c42d801701ca 0x396011851900aa 0x231405b827516c1 0xdbc3af875d111e) (w 0x60410e802a816f 0xe9c07a82ef012a 0x12c409d85e10016 0x1341d681fd096a))) (q (q (w 0xb6c58989eb0fee 0x268c41885cb0b1a 0x215442984c90896 0x22341c780b68057) (w 0x1d7447d88c51692 0x157426486430ebe 0x4c401540b786de 0x172c41180b713d6)) (q (w 0x217402a88571062 0x214c264844b1346 0xb3c18d402b90aa 0x3a40c7883f036a) (w 0x13a205bc1f11666 0x2dc0058ba30eea 0x27ac3b3875f0d96 0x7c43c084b5075a))))))) (q (q (q (q (q (q (w 0x112c264802b026e 0x20c42e588531346 0x217442a805510ae 0x14142c5402b902a) (w 0x12c40058459012a 0x5bc0b6813b09ba 0xeec483886902ea 0xac62d8b0518e6)) (q (w 0x15442b80e5102a 0x30c00b818b10aa 0x1a7c42d80230b1a 0xae32888e510ba) (w 0x15422c817510ad 0x150c49f88550fb2 0x2de53280230b1a 0x1b2c481812701a5))) (q (q (w 0x34e10582cf0e76 0x11443fb80830d09 0xee42aa80d30f4a 0x14fc0b883f310ae) (w 0x205407288550a5a 0x316c532883f016e 0x20c442d85cb0046 0x142400b864b0186)) (q (w 0x42c09b8162816f 0x215c1e08bbd0962 0x14b429f803107e6 0x30c00b80e510aa) (w 0x2dc429844b0a12 0x642069c85b0046 0x15426488570782 0x20542a1893f10aa)))) (q (q (q (w 0x2dc429844b01a6 0x1944472802b0a12 0x217442d8023002e 0x199434187448057) (w 0x2de011802b0b1a 0xe6c06a83d700c9 0xd241a18709053a 0x1e5c5c481450f2a)) (q (w 0x19342e585d30416 0x19623a8517097a 0x2152069c3491025 0x8c42d883100ca) (w 0x5c06183c910ae 0x1960158a75107e 0x1c6c1a880150d79 0x1ec42e389030446))) (q (q (w 0x120407d83b90bfe 0x125c297838d07e6 0x3e409386dd092a 0x4a440a87330e12) (w 0x1e5c1a4834b0686 0x1942e585d30416 0x20c453a883f059e 0x217c42d802b0186)) (q (w 0x5c42b864d016e 0x5c0758a56802b 0x216c01580c31062 0x214c42b80b70046) (w 0x125a032c38d002a 0x21541a5881501f2 0x20c400b80530f2e 0x214c0328a5701cb))))) (q (q (q (q (w 0x216c01580c3002a 0x19606180e4802b 0x2c140ba808312b9 0x2952041c0230b1a) (w 0x20c429802b00ca 0x19632b885b002a 0x20542978bdb0391 0x2154065834b01da)) (q (w 0xb3c02980fb0f2e 0x295441885cf002e 0x216c01580c30cae 0xe3400a80b710be) (w 0x118c1f9402b80ca 0x5d444c857909ba 0xac4298b050776 0x163405b885f002a))) (q (q (w 0x71c42e40158046 0x214c42a805508ea 0x137c27884eb10ae 0x8c42d80150976) (w 0x264c0998b9a802b 0x33bc1eb87330e12 0x35407382d312b6 0x145c32d817d0c96)) (q (w 0x217c2e684c9033e 0x302c3ac885310ba 0x2c430484df04ae 0x82c3228017059e) (w 0x71436f801a8057 0x11d432682cf033e 0x217a00dc517097a 0x214c03384f10eb2)))) (q (q (q (w 0x15442e84bd0036 0x8c01588570037 0x5c06180151062 0x2c03483388057) (w 0x150404c80f9120a 0x217c477881503fa 0x13ac605875910ba 0xb3c105802b10aa)) (q (w 0x30c4188023002e 0x14e00a846707de 0x217c42a804b10a5 0x298c532885d10ae) (w 0x29541ad8c5d163e 0x543048023107e 0xe9427584968097 0xac029885501fa))) (q (q (w 0xae00a84670096 0x23bc40a8541032d 0x217442f82cf0416 0x298c605875914aa) (w 0x8a025c01709d6 0x30c00a88310036 0x5cc25a401b802e 0x14e26f83bb17ba)) (q (w 0x132416d82d30ebd 0x14c42989a30b9a 0x6c42b84df0cae 0x12c42a802b0fee) (w 0x20c41058023002a 0x21ec42f401b8186 0x2c7c532885d10ae 0x20fc52a835b18ba)))))) (q (q (q (q (q (w 0x5c02588550036 0x5406188310046 0xd8c1ba8a548037 0x91c58f854b0afa) (w 0x217417e885f132e 0x1e9a015c01700aa 0x5ec4cf810b06be 0x125c0068559071a)) (q (w 0x205407c8d1f12a2 0x214c261820b11de 0x217c167805b0aaa 0x302c3ac8a5510ba) (w 0xac42a84eb14c6 0x8c00b88530986 0x5430480c31062 0x302006c8570036))) (q (q (w 0x115c1dc807d00e2 0x254c29783f30bf6 0x23bc40a80f90202 0x20c417d8a630416) (w 0x8c605885d0036 0x20fc167875910be 0x5400684f114ea 0x19a015c0170186)) (q (w 0x20fc0158855097a 0x1d6453a885d10be 0x341e484f11816 0x20c4011801710ae) (w 0x94a006c0150186 0x208c379899b0c36 0x2de425a89bf02e6 0x8c1dd8b050962)))) (q (q (q (w 0x217c605885d0036 0x20fc16784df0eb2 0x5c00a800d18ba 0x88c4cd88228057) (w 0x12e25885c7137e 0x208c4748a8d1151 0xfcc0aa88b710aa 0x137c00b83c1078a)) (q (w 0xe442a405390a6 0x17ec411815506de 0x12c4df813b0bda 0x205402984b1096a) (w 0x20c410585cd11de 0x20fc167849d0036 0x217400b80c318ba 0x1d6442f80231816))) (q (q (w 0x214c00a800d09be 0x160445e400d8056 0x3440040158782 0x6e1dc8616801b) (w 0x22ac5c48abd0ce1 0x13f2011c5170ba6 0x27446c402b89b6 0x20c424e8651001a)) (q (w 0x175404e403991ae 0x1aac01c88c31302 0xe632888d7001a 0x145c33586d11191) (w 0x1f6c3cc836d0c7e 0x15540e9887d10aa 0x12e262811d0cb6 0x9bc19f810713c1))))) (q (q (q (q (w 0xf9c03c800b031e 0x22ac21a8483071a 0x32c21d844111f6 0x32bc47085950f0e) (w 0x1fdc23a863f11ae 0x145c42d81ed16ba 0x47401b8199098a 0x193400682811046)) (q (w 0xe040eb4053802e 0xd4c3ab40658152 0x3bc0c7806506f2 0xefc0368bcc80cf) (w 0xde404b81b10fa2 0x2a032c85f00ca 0x192034c2b7050a 0xfcc0c98c8f06a6))) (q (q (w 0x14c2a5806700d2 0x6643fb8b5d0036 0xdc411801903da 0xf2446b883110b6) (w 0x217c3ac84c5023a 0x20fc00682810096 0x6e28b80170c9a 0x2152029c03f0b8d)) (q (w 0xe442e88570036 0x30ec40e401b907e 0x341c5ca848680cb 0x26447340698a12) (w 0x15b41f982b70016 0x1c60fd846b0b62 0x63c1f3840b0365 0xfcc04d800b0112)))) (q (q (q (w 0x6d203cc5b10ada 0x1e422f8a230212 0x1f44038869b0656 0x22ac03488eb102a) (w 0xefc5a9878711f6 0x55c00b83ad0772 0x130431f885b11ae 0x1a64118475001a)) (q (w 0x16ec2a583130f4d 0xf7c204838d0b62 0x19340fa852b1876 0x21542608017023a) (w 0x36c4d34071801a 0x172c03888150a46 0x25b441180690ba6 0x216c31f84c108ea))) (q (q (w 0x215c006801710aa 0x1abc42e885f0cb6 0x20c441f80390ca2 0x216201cc83f11ae) (w 0x6c32880390d5a 0x6e328801b12f2 0x127401ccc850019 0xaa405d406991ae)) (q (w 0x2ea038cc250c0e 0x171c66489b90546 0x102c01e808900e2 0x19421283e51226) (w 0xc3423e85a30b4a 0x1a442c8be5046e 0x6c1dd802b0962 0x340ab801705f6)))))))) (q (q (q (q (q (q (q (w 0x20fc32b865111ae 0x11f427083f28037 0x4743dd4069861a 0x1b943f986eb02c2) (w 0xfc0f085c70bda 0xfcc1f2849f009a 0x2c06583bf086a 0x168c2d2881f092a)) (q (w 0x1384325854b0b42 0xe2c40a4079919e 0x78442b885b1046 0x171c01f83e508d6) (w 0x240ca82670c0e 0x16b40ea4083877e 0xfc11c804307ca 0x2242021c3bf008a))) (q (q (w 0x216c2e985cb0c7a 0x22621d80459062 0x216c3fb82b30a79 0x25e37387c51062) (w 0x26e0b0811d10ad 0xf940ed804d012e 0x17b404485b1086a 0x40c04180430b8e)) (q (w 0x12541c685070196 0xefc1f985270926 0x1a403c84e105f6 0x21745ef885f11ae) (w 0x194400d8be518aa 0x10e00b800d107e 0x10c00589d9103d 0x20fc00d88cf09c2)))) (q (q (q (w 0x10e4056823c8087 0x1a4447e40798b8e 0x18f42e985cb0107 0x207c284883110b6) (w 0x315442e88d70016 0xe345ef885f17ca 0x2261dc845507be 0x208c42d84f910ad)) (q (w 0xbec28485a903ee 0x32c0ed809a815b 0x25c05684950b62 0xfc2e385ed0866) (w 0x1340448435007a 0x10c22a83b907ca 0x2174328800d119e 0x2f7c42f8be518aa))) (q (q (w 0x235c00d8069002e 0x9140054043907e 0x172c4a08bf28113 0x1a7442d83630ba6) (w 0x842aa885f0eb2 0x215c42e84c50c7a 0x3400b8a0b1062 0x30e442c810b11ae)) (q (w 0x14bc28085030b86 0xe7c00583f30a5a 0xeec1df8089071a 0x233c28483ad0772) (w 0xe646b80388043 0x1b8408881d311c9 0x22600680170dc6 0x26e0ed826f1415))))) (q (q (q (q (w 0x10ec414804511c5 0x2240b4804d07ca 0x5c08e885b0b96 0x17b4418800d098a) (w 0x217c32d8938808b 0x11460586a510ba 0x33242e385ed0136 0x19440508ae904c6)) (q (w 0xbec122838d01e6 0x131400b864d11ae 0x171a044c0c7001a 0x15f46478cc9008a) (w 0x1314412885f0eb2 0xbec006815702a2 0x2c631e849d002e 0x1fdc05485f507e5))) (q (q (w 0x7ac4f08819035e 0x2c40ed81e71416 0xcfc33b808710ba 0x340ab81510112) (w 0x3cc28486570ca2 0x24122839f071a 0x127446b801705f6 0x282c0c78822810f)) (q (w 0x74c2b2408983c6 0x1e6c1bd40b1898a 0x216c2e588230222 0x2ba205bc83111ca) (w 0x6a411e80a104c6 0x1a7c2ff8bb70b8e 0xfcc04480b110be 0xe404380c917fe)))) (q (q (q (w 0x914079839f10b2 0x3400b82fb0012 0x84284865111ae 0x1a7418487a48013) (w 0xf9421d84290b3e 0x17fc2e38223007e 0xc0421d86a28073 0x88c01f836307ca)) (q (w 0x112043c5c70d3a 0xfcc28080870c02 0x1d6424b8bd5071a 0x1314058885f0072) (w 0x1944284800d023a 0x1b42394087802e 0x1b61ef83e30806 0xe40368491010d))) (q (q (w 0x2c442f87590016 0x3400b811d098a 0x84467850911ae 0x20fc00d80430012) (w 0x171c040895c8073 0x2dec024803d0a02 0x27441b800b0056 0x1b646788d7001a)) (q (w 0x1fdc1f984590869 0x2c08188190a82 0x1b401c8a0b03d6 0x2401088cf001a) (w 0x216441f801b0086 0xe8c06b40098086 0x345b18a0a8043 0x1bac0e987ea8073)))))) (q (q (q (q (q (w 0x27426281b70dc2 0x2d8c24a88150196 0x235c00680171062 0x1b621d80390ca2) (w 0x217c3ac8c8d0089 0x215c1e586e103a6 0xac2e388310fee 0xf941c6803d007e)) (q (w 0x5c03683df086a 0xe432888d7001a 0x8440f800b10b2 0x5c17d88d70cae) (w 0x2440f8021050e 0xbec32b801b0086 0x2641f88d7002e 0x207c00dcb6b0015))) (q (q (w 0x216c0a7885c8043 0x55c015c83110ae 0xe401883348073 0xea434985e08073) (w 0x1b842b58852807f 0xe2021c11d03a6 0xcd4021885f0eb2 0x3450588d7002e)) (q (w 0x254201cc8d71062 0x216401c80438206 0x171a022c021000a 0x1243c0811f007e) (w 0x840028045117a 0x27f44e6403f8ca2 0x21944388117098e 0x3400b80391072)))) (q (q (q (w 0xfc1e283ad11ae 0x32c249838d0042 0x10a010c4950206 0x22e43fb4039800a) (w 0xfe325811d10a6 0x17b4021c3c50b8d 0x27c42b8223008b 0x4541b7838b0e62)) (q (w 0x104029406d8c96 0x15d41ca8c250083 0x24403688231216 0x31b442e8017055a) (w 0x214c418885f001a 0x29401f405390b6 0x3400b890b10ae 0x1bac33a403f90be))) (q (q (w 0x221442b87f30e32 0xfc41181150716 0x31b442e801700a6 0x205442d854b10be) (w 0x34418885300c6 0xe540388040807f 0x208c3fb890b0aea 0x195401f81dd03ca)) (q (w 0x16940068831102a 0x1d343198822807f 0x215c2e984c70716 0x20c4429885b102a) (w 0xfc2b385b103b6 0x21745f280170ca2 0x8446b800d18da 0x2401c800510be))))) (q (q (q (q (w 0x102c2b7403f907e 0x102c2494041823e 0x16c424f857507e6 0x1d3441187f703f6) (w 0x174c42b84c700b6 0x5c418885310b6 0x34636885d17ca 0x84020885f11ae)) (q (w 0xfe41f8009007e 0x144c2b3854b0c61 0x2e0447e8857069a 0x1bac46287e3022e) (w 0x16ec3d887a70f5a 0x216c40a86550ba6 0x32c1fa883110a6 0x18ac24984950752))) (q (q (w 0x21745f28017007e 0x8446b800d18da 0x2401c800510be 0x30a40ad403f907e) (w 0xaf45c0855f069a 0x223c45588a11136 0x131c37186e10aee 0xe5c1c8811d022e)) (q (w 0x205442b865500c6 0x192c418885310b6 0x47c24d80cb0083 0x2f9400b803f071a) (w 0x34636885d10be 0x2401c802111ae 0x27f4528403f907e 0x10432a84c7022e)))) (q (q (q (w 0x32c418885310ae 0x10ec361811f0936 0x5c0028039007e 0x34636885d17ca) (w 0x20fc004802111ae 0x20fc40f801b10be 0x6c5ef80208037 0x45a00dc83f0012)) (q (w 0xf4429801f012e 0x169c2f68437015a 0x149c29983f30b52 0x104088401f8196) (w 0x7840b086e310b6 0x10e405380af0ff2 0x4744a880cb003e 0xfcc5f483c310ae))) (q (q (w 0x169c2998527000a 0x217c41886550b42 0x14d429b885d0d4e 0x2f9400b800d11ae) (w 0x174c263874c803f 0x86429885b0fee 0x5c17d843100f1 0xe34010801d11ae)) (q (w 0x2c082800d092e 0x215c0a980ad140e 0x2c08283f3021a 0xbec5038831003e) (w 0x235c0068157002e 0x169c299852717ca 0x1a9c42f85a10b52 0x76328853510ba))))))) (q (q (q (q (q (q (w 0xaa00fc33510e1 0x21640ab809d093a 0x20c2010c831001a 0x84018803989fe) (w 0x8646b800d003a 0x216450580b11909 0x8432886a510be 0x2400d801d0a12)) (q (w 0x5c41f88d7001a 0x1174055804e8043 0x7ac41187f7092e 0x133c058805b03b6) (w 0x20c442983f3013a 0x217c00b88d7001a 0x142442c86510d4a 0x2dc42c403d803a))) (q (q (w 0x7c17b83530c0a 0x125c5ed838d0052 0x1944357868312a2 0xfcc08188d7001a) (w 0x40c2978541007a 0x142400e80210a86 0x6e004883f0036 0x20d441e80f71075)) (q (w 0x7624e809d1066 0x8624e8039107d 0x217442d84c50171 0x1da014c85500aa) (w 0xebc1d886b71a22 0xe4c06f80d11102 0x11d426380630f72 0x242450a8b86807b)))) (q (q (q (w 0x10623286ba807f 0x1b5404983e90145 0x4544ed80db0da6 0x5a405a816b0166) (w 0x1d9c36c86eb089e 0x2172027c4cd15b2 0x79440a8bb302ee 0x89c1128209009e)) (q (w 0x1c4454e8cd3170e 0x1fdc57c8ad90ece 0x18c266885b002e 0x190c041404f801a) (w 0x1f0420b40538ba6 0x190c5878ac105f2 0x18ea02dc5210ba6 0x24f2036c5bb0f5a))) (q (q (w 0x1f044e68489082e 0x1ebc4478765091a 0xf42038c643099a 0x1f043af843f082e) (w 0x34014885880ef 0x2442988570036 0x1e600d88548053 0x5c42d85cf0079)) (q (w 0x20c40148c0910ba 0x1e4006883f11ae 0xa6004885310ae 0x215442d80471029) (w 0x235c42e88310b9a 0x254238403d801a 0x18e203cca230366 0x101c04781b905d6))))) (q (q (q (q (w 0x16c403c80410802 0xf468387d103ea 0x340ab847d0ae6 0x14429865711ae) (w 0x216464981470016 0x10600688d7003a 0x1e632a85c91075 0x89c02d80710b75)) (q (w 0x174c0318731007e 0xcc201fc4cd00a6 0x12045c287b10e76 0x1a2202dc64b124a) (w 0x1d8c3f9840d0c1e 0x8340ad87370e76 0xfc15782b100b6 0x216c4d1882306de))) (q (q (w 0x664020883110aa 0x217c01e864b0cb6 0x1274085885917be 0x5c00e885d0c7a) (w 0xa44298079001a 0x20fc46b80090036 0xfcc3e8808c807f 0x12cc36b804f007a)) (q (w 0x20c442a89a308fa 0x3400e815710b2 0xfc46b885300f2 0xa441f801b0012) (w 0x1db42f788ec8013 0x84006401d8a9e 0x1944355802911ae 0x2162004c009107e)))) (q (q (q (w 0x20fc42e801f0096 0x7c24e8038803f 0x346058be50036 0x1944352885f11ae) (w 0x2600b883f0012 0x11b40f9401b94fe 0x325406f84fa803f 0x2d3c180803b0ea6)) (q (w 0x1f8439d894111f2 0x47432687e70fb6 0x2d4c26a81248043 0x222c44d8469124e) (w 0x11d437186e111f6 0x249c46889c28053 0xe61d883af08ea 0xc9c49b8aa50025))) (q (q (w 0x2427684bb107e 0x97c2ef815a8027 0xf342af86cf09ee 0x47432688870c86) (w 0xf41fb83ea807b 0x1eb43f2840d1a6e 0xebc01c877f091a 0x1d7c3c38b5309aa)) (q (w 0x24242e684750e66 0x34406d8029023a 0x23ec01c40298f72 0x173403180291102) (w 0x214c4d180131062 0x12ec006801708ea 0x80442b800909da 0x4e42a801b10b2)))))) (q (q (q (q (q (w 0x6e2ff857f0d2d 0x4a014c34102b5 0x11a009c009132a 0x82466940398b92) (w 0x14a01fc2b1007b 0x2c52020c3930b92 0x74c3d340478896 0x342e485d30b7a)) (q (w 0x13e31e8013002e 0x4c370856b1061 0x14e00b800d023a 0x12641c6807907b1) (w 0x1d8c3d289ad0a12 0x28240b486e70dd6 0x40c08e83c90896 0x5c25d885b107e))) (q (q (w 0x340ab849d09e6 0xf24009858d0012 0x91c0e9885e80b7 0x5c029805b00e3) (w 0x9f2029c013001a 0x180434c84990c9e 0x150404c81b913c2 0x24042868707e6)) (q (w 0x16e41f81030332 0x154428d850d1851 0x21f43cc87bf19ba 0x217c2aa81d30aee) (w 0x5c08e84bb00b6 0x240ab849d09e6 0x1fdc0ed83c90b1a 0x18c0f1882303d6)))) (q (q (q (w 0x14c41885cf0896 0x224a029c00d0026 0xfe2e7803f0e16 0x154c1d7889f0db5) (w 0x14e029885a80b7 0x2062c9864f16d9 0xf62e68ba90079 0x21e4614850d0cdd)) (q (w 0x18f402d83fb007a 0x21f432d80630b9a 0x1c1c3cc811d0aaa 0x91c42f81d30fb6) (w 0x66425d801700a6 0x13cc040885d1062 0xf242c68157093a 0x34009883f0012))) (q (q (w 0x98c09a86ae807b 0x24dc00883b70d06 0x13cc0408103064e 0x16340068157093a) (w 0x20fc00483c90026 0x20fa01ec03d00a7 0x16e0068013190a 0x21e43444083807a)) (q (w 0x19ac33785ed0bbe 0xf1446287e50b8e 0x2c3bc848d046a 0x32c07f80ef0846) (w 0x196c3258199107e 0x22408a8b5e810b 0x2a406488230306 0xf14155808b0016))))) (q (q (q (q (w 0x17f4613822d17a6 0xedc1178bd10576 0x268c31e8517010a 0x215c42e84d310aa) (w 0x12ec0068157002e 0x2c7401e83c90012 0x91c42f883f064e 0x10a043c0130106)) (q (w 0x1aba021c00b046a 0xbd441f408986ba 0xbcc30080888117 0x10c2794089876e) (w 0x55c08180ff01de 0x1634004883f001a 0x24bc42e408d8026 0x4c04582051176))) (q (q (w 0x216c041883f064e 0x215c2698855010e 0x75a047c009007a 0x6ac41189bf086e) (w 0x17c2a2893f034e 0x2174472835d0cfe 0x17b444885d10ba6 0x190c04787d1011a)) (q (w 0x112c2e488551346 0x55c42b885b09a6 0xf240098009001a 0x20fc49b823f007a) (w 0x316201ec0870106 0x1f441c38433028e 0xa9c04486950c0e 0x13a445d885c80bf)))) (q (q (q (w 0x23404582f3040a 0x163400b82fb00be 0xc9c01e81990026 0x242698855126e) (w 0x14c42b83c9107e 0x8b4021405f90b6 0x2141db822f054e 0xe1c42e8b330a2e)) (q (w 0x17c3528b1d10be 0x134c42a89a30c86 0x12ec00b82fb10ae 0xf41e480130012) (w 0x20fc49b8053064e 0x208c1c1809c80a7 0xe0464683ad1062 0xd741a986af0542))) (q (q (w 0x14c01e858d05e6 0x20fc3298013001a 0x13cc24e8c8480bf 0x1634004883f02ae) (w 0x3402983c90026 0x13c34b885e8107 0xbdc04d820503a2 0x14c01e883f001a)) (q (w 0x155443e404f8026 0x13c1a9838110be 0x112c215815f1046 0x20c442d885d00c6) (w 0xcd402f811d0c9e 0x20c26981030102 0x4c00484bb107e 0x34029803d06c6))))))))) (q (q (q (q (q (q (q (w 0x223c014404f802e 0x184c3e487c10e76 0x112c31e85d3007e 0x1e4418885b10ba) (w 0xcd4326811d0792 0x2404184d30102 0x3402983630026 0x20fc01e85ed002e)) (q (w 0x152c34b4029809e 0x4742b586e1187a 0x17e0298830809f 0x15f43fb8c230809) (w 0x13c0f181eb1046 0x265c2fc805f013a 0x2425d883f0d4a 0x3401e83630026))) (q (q (w 0x272027c029002e 0x20c41ad885d113a 0x4c00484bb107e 0x217c00b800d06c6) (w 0xf40298029009e 0x30f42fc819c8053 0x12ec00680170856 0x1c201ec0130012)) (q (w 0x1b84031803d06c6 0x4c0148a0b0ad6 0xf600b800d023a 0x55c27980310055) (w 0xa41e4858d0012 0x20c4009803d001a 0x684006402b90ae 0x20c4015849d0026)))) (q (q (q (w 0x22d42a785988057 0x23ec08784430f36 0x2d1c58b8b190916 0x2e54018c6430726) (w 0x145c40d403d9416 0x147c42e403d807a 0x134c42b80b1102a 0x2c7442f803d10aa)) (q (w 0x2425d8017163e 0x4c00680291416 0xf6015883f064e 0x216c0e985551219) (w 0xc2027ca0b10ae 0x190c02340538a32 0x205442a89a310b6 0x3400b804f09a6))) (q (q (w 0xf2400980090976 0x11e42f803d0052 0x2154471803910b5 0x4442b84d3102a) (w 0x24dc01e80470d06 0x2441f800d0056 0x2374014c0290026 0x136c439402b8012)) (q (w 0xc9c02d403990ce 0x20fc02a8039163a 0xe601580290012 0xe442e804b0021) (w 0x215c009802b08fe 0xa4004885309b6 0x1fda01ec017001a 0x30f437083cb003e))))) (q (q (q (q (w 0x91c4cb83630a96 0x12c42f86a50bf2 0x136c42b803d1062 0xe442e885b10a6) (w 0x3400b802b08fe 0x4c2c680090976 0x176c316401f8052 0x14f2015c30502b6)) (q (w 0xde4135839d055e 0x208c41f85ed0c02 0x111c47080df0502 0xa400c85950882) (w 0x1e2c3e288ab003e 0x32bc3c388fb0906 0x3400b811d0c9a 0x11d400484bb0c7e))) (q (q (w 0x8a01cc0130a2e 0xe434c864f0b96 0x1cec455802b06c6 0x32c06f878f0f0e) (w 0x2425d88e1195e 0x145c31f864d003e 0x5c08e883f006e 0xeca011c013001a)) (q (w 0x1cf40168a190e9e 0x2e0c1a7800b044a 0x323c1bc826b0436 0x12a431686710cbe) (w 0x18fc0cc883f0ba6 0x6645ae806708ea 0x7b43fb811d006e 0x2425d80290032)))) (q (q (q (w 0x3414088230a2e 0x4c00f80170c9a 0x9ac5a04019907e 0x323c39983791116) (w 0x12a4338865f15fa 0x12ec41f80190c9e 0xa0441185170012 0x47401b81990c9a)) (q (w 0x174c009800d002e 0xa3c1b94019803e 0x5e411382d50496 0x11d43268c950256) (w 0x1f6c44d87e70e22 0x841f5874b1212 0xb5c24180d10732 0x1bac44d88f916a6))) (q (q (w 0x643f387db0fc2 0x152c2a9854d0b96 0x2425d88310046 0x18fc42f811d0052) (w 0x3414084750a2e 0x4c00f80170c9a 0x66014800911ba 0x12a010c02910a5)) (q (w 0x2400c802109ce 0x6600b800d0026 0x6449b8a3d0021 0x18242c6883f001a) (w 0x4e009801f0cca 0x8400cc4db10ad 0x4e0048013003f 0x22010c4db10a5)))))) (q (q (q (q (q (w 0x4c42e8055003e 0x26014800911ba 0x2416c802710ad 0x84009c00d02ae) (w 0x860708854803f 0x8e41189fb10a9 0xa600984d310a9 0x14a015c5450d71)) (q (w 0x216407084bb03ce 0x7c00984d70052 0xde00b800d0012 0x26fc1f98a9b0971) (w 0x134c26b800d02ae 0x1ce437485f28073 0x42c11187f7060e 0xfcc01c8be31772))) (q (q (w 0xb3c40a89850056 0xcb43548013003e 0x2416c801705f6 0xdc0068157163a) (w 0x135c25d88590046 0x5c325801309a6 0xf6a015c00d0012 0x22d401bca3f0e4e)) (q (w 0x7408781190d6e 0x112c32582cf114e 0x384018850b0a2a 0xde02c8036803b) (w 0x175c10789650c25 0xe63b687170bde 0x1ba402887391195 0x1c044ed81bf0d1e)))) (q (q (q (w 0xd9c1b680370072 0xc428a850b003a 0x112c070864b059e 0x16dc399401d8b92) (w 0x276c35b88cb08f2 0x1b8c60740318e02 0x1c5c29c89db0062 0xb3c1b3836d04c2)) (q (w 0xc610780e10c96 0x144460838507b1 0xcf458740398232 0x223c3f985b50d02) (w 0xf6399873b11f6 0x32741ec87610529 0x2d3c182898702ba 0x192c0188039007a))) (q (q (w 0x74323844b162a 0xb3c07085c917da 0x216c2e48bed0422 0x3841e482cf1346) (w 0x761e4815700ba 0x4c26980290056 0x2433284bb003e 0x135c42c8017001a)) (q (w 0x29fc00940298026 0x27ac20e85968057 0x112c2e4875b1256 0x265c505885b11ea) (w 0x9c00b8583127e 0x6c25d815705b2 0x4c014885f0d3e 0x1d8c3c186eb0726))))) (q (q (q (q (w 0x2d1c47d879b0efe 0x34070802b0a12 0x61a018c01f0012 0x2a2c4cb8a2104ca) (w 0x4c26984d705f6 0x19f401882cb002e 0x24fc014885f0d3e 0x217c34f801b0cfa)) (q (w 0x9200dc0130052 0x2dd45a388150a12 0x225c418872d091a 0x1c741c9801b067e) (w 0x217c009801f002e 0x2400680e10052 0x18c0bf401b8056 0x134c00d8854803f))) (q (q (w 0x37401b401b8026 0xb440ac8306804b 0x1c24383891b1142 0xa603182cf1482) (w 0x112015c0bd05a1 0x152c005868d0092 0x217c00d868b16ae 0xde00d86508063)) (q (w 0xdbc39d87f30061 0x4843c088230c16 0xdc34f885f10ae 0x2416c8027002e) (w 0x6c0e5800d02ae 0x32018c8550a86 0x114465040399416 0x5840e1819b005e)))) (q (q (q (w 0x1bd40c282e301c6 0x1ce40e0891b0dd2 0x230422988230e66 0x42c2a589bf047e) (w 0x13445d68b7b065a 0x55c17d8853146a 0x192c32282cf05b2 0x5c01b869f10be)) (q (w 0x36400d8c0b10b6 0x279a017c009001a 0x152c08f850f071a 0x2cfc35f8a2d075a) (w 0x43c08c8bbd096a 0x172401288a50216 0xb3c01784cf0896 0xdc34f885f0c96))) (q (q (w 0x6c605885b002e 0xbe004800d01b2 0x214c1d684cf145d 0xe340058b6918c2) (w 0x47c5ab854b137e 0x5451687190d16 0xbc1b788230f02 0x217c42b885b102a)) (q (w 0x5c01c80370d3e 0x340ab82d9004e 0xc4004801b1816 0x236c01b402790aa) (w 0x9e3328027005f 0x5c004801d10a5 0x11fc00d8c0b0cca 0x7600680270996))))))) (q (q (q (q (q (q (w 0x2c4df807f122d 0x8c3c084b10282 0x2c141dd832d096a 0xb640ab801705f6) (w 0x132c23f801b0012 0x217c009800d004e 0x6c478885f003a 0x4c332802e8027)) (q (w 0x215c50580b08027 0x1314253401b90b2 0x215c505811d0aaa 0x21640088856803b) (w 0x9e07888188047 0xb44149803319f5 0x1bac36588c102ce 0xd241a1878f0e76))) (q (q (w 0x130439084a51432 0x193408e80e108ea 0xbe167887110da 0x2442c81bd10a9) (w 0x4c42e800d002e 0x1314436403190ae 0x3442b80310982 0x217c39a882a8063)) (q (w 0x21741f985790af6 0x4c004800d002e 0x1cd441340338a96 0xfcc2bc857b10be) (w 0x24006801710de 0xf8a01bc54b0026 0x1e941c686eb1882 0xe626585950e1e)))) (q (q (q (w 0x15e42bd86b310bd 0x132c01c851707e6 0x10a4019803701c2 0x244c085854b0876) (w 0xc41dd84fd0962 0x4c00680170012 0x1243f98bf68067 0xdbc062800b0e76)) (q (w 0x20bc38c8b570c16 0x15e42bd850110be 0x4c004800d002e 0xcb201bc4b10a96) (w 0x10a42e383e504a2 0xdc1f980398866 0x2416c815705f6 0x13f432b800d002e))) (q (q (w 0xe201bc3bb0962 0x2416c815705f6 0x12c432b800d002e 0x1cd441140398776) (w 0x15ec022c85f007b 0xdc01c83f30af2 0x241dd84b10a96 0x3201bc00d002e)) (q (w 0xe619680238046 0x195c00b82fb0d06 0xcc0068157006e 0x1aba023c00905b2) (w 0x11c1df832d0292 0x195c009801705f6 0xb6400681570ca2 0xbec01c40478012))))) (q (q (q (q (w 0xb640068157002e 0x14bc00d40398012 0x6e00680170a12 0x5c42c806b10ad) (w 0x2c0138009001a 0x195c01c801b16ae 0xcc01b83f3008e 0x1abc34180228037)) (q (w 0x2462013c2fb065a 0x216c1dc807d08ae 0x55c00b82fb065a 0x195c00482d9001a) (w 0x9c00b401b8036 0x182401b86510cae 0x4c00d800d02ae 0x217400482d90066))) (q (q (w 0x100c212401b8026 0x8a013c39f023e 0x1842a083ad003a 0x9c5ea87a90196) (w 0x6c0068017073e 0x1a4c0a0858a803b 0x1fc03985c70016 0x2f7427e84b104a2)) (q (w 0xfb400e80310776 0x194432b801b07de 0xbec4b4401b90b2 0x6c00482d9002e) (w 0x188200dc00d02ae 0x1bc1f9878718a2 0x269c28485e50a56 0x47432680e10ba6)))) (q (q (q (w 0x1a6c411865b102a 0x11d430f885f12da 0x4c00d885d059e 0x3400b88550982) (w 0x1d400d8bdf0012 0x181a00ec01b10ae 0x1cc1f885c70c1a 0x4e406683bf046a)) (q (w 0x1e8a011c5371252 0x234c1a586cb0fce 0xb3c42d8023102a 0xbec51a832d17ca) (w 0x55c00482d9002e 0x2f7c42f865b001a 0x74009801b10ba 0x8e034801a803b))) (q (q (w 0x17a4649854b0079 0xcb442f80730016 0x5c17d865717be 0x2416c800d02ae) (w 0x8c360801310ba 0xeec00d830d00ca 0xff440b401b803a 0x49c27d8933090e)) (q (w 0x1904167824308ea 0x1c9444d88a101c2 0x215c4ea872d091a 0x136c25d800d002e) (w 0xf24009801b10ba 0x6c46e80090416 0x15c015401d8792 0x277c46e402381ba)))))) (q (q (q (q (q (w 0x1dac1ff86670cd2 0x1d5439988a10f9e 0x107429283b3060a 0x12ec16784a50946) (w 0x4c00d885d0c82 0x47432680090792 0x33ea013c017001a 0xb9447b820f0686)) (q (w 0x232c14986ff0f9e 0x1e3c39d86cb197a 0x217432082cf004e 0x193400e80090026) (w 0x9e00b800d023a 0x20d4008865b0ed5 0xbc5a981bd0f0e 0x13b425d800d059e))) (q (q (w 0x217432084db09ce 0x7400480130036 0x9a017c0170c9a 0x6a013c02f0076) (w 0x148401a40198032 0x38424384fb02ce 0xc647d811d0c82 0x21b441a85550021)) (q (w 0x1ce4374878d0062 0x9c183807b0e66 0x64326811d005e 0x3400b8009059e) (w 0x217427384ed0976 0x741e480130036 0x6423a88dc803b 0x661e4801b003a)))) (q (q (q (w 0xc376818d129d 0x4540878119001e 0x5ac0b281a50346 0x147c39686e90de2) (w 0x5c16788d30696 0x340f3800901b2 0x148c4d184228007 0x1cb424680d90032)) (q (w 0x5c00482cf11a6 0x4c42e8855001a 0x642668852801f 0x3e42a800f001a) (w 0x6e23e8a310d15 0x217c3058b811059 0x5c00d85730ae2 0x215c5f28009001a))) (q (q (w 0x1c9445086cb0fce 0x3400b82cf11a6 0x216400780090696 0x21c200ec01310ba) (w 0x3c00e84e309a6 0x21d42678002803b 0x64009800d10c6 0x27243384027803a)) (q (w 0x1f9c4aa885f0eb2 0x147c00186cb099e 0x2416788d30696 0x134c00c800d002e) (w 0x3c00e802710ba 0x3c402140038026 0x3e269801912a2 0x4f45de80150299))))) (q (q (q (w 0x5c17d8007000a 0x16269800d02ae 0x2302003c01310b9 0x11dc3b68c2913b6) (w 0x104c335876f0bba 0x132c320864b0cb6 0x1f9447d879b0e76 0x83c16783db091a)) (q (w 0x2d1c3c186cb13aa 0x44c3ee851701c2 0x23ec3cd86eb0996 0x644298b470f06) (w 0x5c006851701c2 0x1d440e340158012 0x12343f2801510b6 0x132c28b8853168e))) (q (q (w 0x64004800d01c2 0x1a4c4da4015800e 0x217c00f8831001e 0x1e04411873503c6) (w 0x32c078854b0016 0x2416789510ace 0x214c2678005002e 0x2054269800d0032)) (w 0xc00a800710aa 0xb 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,704541),(2,14429200470),(3,124),(4,52),(6,24),(8,761177612768436249),(9,253),(11,54),(12,201),(13,1013431976446320853),(16,116551789518869),(17,26598323611596178090803205),(18,26599061494874873627090949),(20,292175914196938273289471795225),(21,217893467026195890919859978248),(31,34156139261161300832886809),(32,4686036006804229103689),(34,76772619279657878971392025),(54,302093037177442489676520259634),(59,1030000268824805644656580304964),(105,309503447969474753250602401796),(136,1878069771674386500),(139,84628017435285879810891796),(141,11419141312442184278915133500243946071113603284996),(145,1878069771674132548),(150,287228688692211927766289031187),(151,63140865403075486146672815893079564334),(159,38388006967742993730707509),(161,132044513945034528595951808726012868632585),(165,77380144857949219730170025),(196,15101263998),(233,15237582615368918556697),(306,105015575683230),(324,16913375373),(350,59157582688701210109642512751053160452),(358,14093884498193632993367),(368,11363757328498919055401),(414,1603343595321532489),(434,562162422714974528704696447195724034441241),(437,217899511765974435655487528982),(489,2109588500407897883215809248149512),(491,17531453724441157293981700),(501,224306412503116),(508,99135754550050072937701446),(509,7708187196958725059795520710180941),(528,124826276857160326758129737),(578,224854020571180),(592,12617996333166656798742),(618,103366404595866019775832071),(688,65969227129974962935797569093846114325),(702,140202699489439),(730,12544182333624451407892),(773,11437553313092724842521),(776,8781614062669124649094),(778,15827828880634030923796),(791,12618126937555850543126),(816,7822320286348798533641),(859,218254266122244),(862,222652312633348),(869,3547445),(870,15237542059880044871702),(905,216060075294796),(906,216057927548972),(907,217707194990636),(909,222105241501740),(925,3547447),(931,1010274529158647982460615901260),(946,3514697),(966,3514711),(968,123709353918621),(971,563012079855247401),(977,1711436586065731644),(982,3481957),(987,14020912673431549812781),(994,3481969),(998,1878069771338842180),(999,1769943792292634630),(1007,8052963399303364421297108674592772),(1033,2535452245765937192140834678652932),(1095,3416421),(1099,11363577188362450542617),(1101,3383639),(1102,314474552489414261885865746457),(1104,3383607),(1106,2393542229418190921537392270819348),(1109,3416445),(1125,767611684758356772547232710662),(1135,1711436585125765173),(1145,3121461),(1146,1012719580189823891986786287641),(1147,11363757332347545362452),(1149,3416405),(1150,1711437685778686044),(1159,3320765255823988736044),(1165,3416373),(1188,140754603090142),(1200,2531625),(1215,9445868005352512290988),(1222,2810167),(1233,13422469189),(1238,106389641527147772021833753),(1246,232759326963731764562383650841),(1365,881448370804924718791872774153),(1388,812122821762932697843544301585),(1423,17114734776),(1448,309520676712101926535528972310),(1496,140203907399846),(1519,17114603736),(1528,16175079639),(1557,17181712597),(1579,140754603090110),(1614,1697280620208058318852),(1630,11437373172956055117849),(1641,89464347903039054343864345),(1642,2353026940507397740114492508250137),(1657,14020088509751603486811),(1661,2140029502325107515398),(1693,93091568245876895357747245)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1562890 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x23d2005c0630055 0x182c56c86f903de 0x1484288871307d6 0x1dc39986e30ebe) (w 0x17242e981230082 0x215442d89a3099a 0x3400b8bf110a6 0x24009885d0032)) (q (w 0x112007c4d70312 0x6c2a585730ae2 0x5c00484d7001e 0x2164009885d001a) (w 0xe42b8003000a 0x190433688f311ed 0x1b8401d86cc800b 0x464028816907a6))) (q (q (w 0x1864148871a801f 0x1f143db88df0c26 0x1ccc39b891b1156 0x50c08d40158ba6) (w 0x19345a882cf004a 0x1e6a00dc4c7023a 0x146c1c889ad0222 0x6c00b401d8b92)) (q (w 0x112c2e480030012 0x204a00dc00d003a 0x1e5c01f836b025a 0x190408e844b0036) (w 0xc26380250ba6 0x340048017059e 0xdac09680d28037 0x94320811d0f2e)))) (q (q (q (w 0x1f3200ec2cf098e 0x232c3998015079e 0x1443e786bd0dfe 0x17242e9816902ca) (w 0xd9200fc2cf004a 0x1e8c1c886350cba 0x246c45587cd0f6e 0x131c2e986e30dc2)) (q (w 0x33c00f40278b92 0x474326802702ca 0x33ea00fc01d098e 0x1b8445083070526) (w 0x406788a502ca 0x10fc0974001859e 0x1354007862f067a 0xa4c6798c9d0762))) (q (q (w 0x226c65e8307057a 0x1b8444788ab1142 0x190408e864d0dc6 0x131c01285c90ba6) (w 0x2aaa007c01d059e 0x232c3998015111e 0xb743e786bd0dfe 0x3c0b4816500a2)) (q (w 0x7c1a483430002 0x1724012801b003a 0x47432682cf098e 0x190400b800d0006) (w 0x214a000c5d30012 0x6000800f8032 0x81c170896119a5 0x4200ac5cf0562))))) (q (q (q (q (w 0xc004800d027e 0x243c1d883f88023 0x237c47e836d19f6 0x1f8c65e83070f6e) (w 0x1cec36584210eca 0x1e9c3d787ad08f6 0xb3c2dd806d0f62 0x131c320811d0c9a)) (q (w 0x6e32d85c90ba6 0x2054065834b0009 0x6c1c68791092e 0x138c5ef885f0cb6) (w 0xc004800d002e 0x131c66a40058ba6 0x6c00288548037 0xc32085d30b92))) (q (q (w 0x4442c800d0012 0x33c1eb40059062 0x54011800b0686 0x131c00287970052) (w 0xc08e864d059e 0x40048017001a 0x6009885d001e 0x1c5c2b0898d0fbd)) (q (w 0x45c06e811d0c9a 0x1b8439282e110a6 0x5c00c8009059e 0x1c0068003098a) (w 0xdb41b3855503a6 0x1c00184c5113a 0x232a002c017001a 0x16402887df131a)))) (q (q (q (w 0x1842005c11d0c9a 0x1d1c11185ed082a 0xec43f889bd059a 0x1f7c35b878d005a) (w 0x193424e84850e2e 0x22741b68367023a 0x196c26287db07f6 0x19040e987990aaa)) (q (w 0x19b2007c0dd019e 0x4632083491a76 0x474007800b02cd 0x1bfc38b86e10aaa) (w 0x1f6c39280110e2a 0xdb4167865b03a6 0x214c262889d06ce 0x3400b8009000a))) (q (q (w 0x1c00080030032 0x189c14480be800b 0x20d433082c508de 0x30ac00c8013001a) (w 0x33ea005c04d0d5a 0x225c1b3836d0692 0x1ce43968cbd060e 0x1440ed800b0c2a)) (q (w 0xb3c08b816702ca 0x190400b811d0c9a 0x3400184c70012 0x340048021000e) (w 0x1e3568c2b10be 0x215407084750b69 0x30ac00386e311f6 0x3426380090d5a)))))) (q (q (w 0x217c00288590006 0x64429800110b6 0x25fc2be8264800b 0x4c17d824f0296) (w 0xeb45d885f9163e 0x32f439c878d0942 0x152c0048c5706c6 0x5c08e86a51292)) (q (w 0x140068003098e 0x55c17d8b1f065a 0x1400b800905b2 0x214c000885b001a) (w 0x32 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  intro h28 h32 h64 h96 h113 h115 h116 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u51 := (R u115 Z2594 115)
  have u117 := (R u113 (R u101 (R u85 Z2745 85) 101) 113)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u114 := (R u121 (R u115 (R u113 Z2516 113) 115) 121)
  have u50 := (R (R (R Z4071 u32 32) u96 96) u114 114)
  have good : Claims4 f s1562890 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3925 u32 32) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,Z818,(R u101 Z1932 101),(R u115 Z2850 115)⟩,⟨Z184,(R u85 Z1107 85),Z2135,(R Z3210 u122 122)⟩,⟨Z503,(R Z1362 u28 28),(R u101 Z2304 101),Z3501⟩,⟨Z617,Z1599,Z2426,Z3713⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3965,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z934 u81 81) u114 114),(R u37 Z1971 37),(R Z2907 u116 116)⟩,⟨(R Z323 u5 5),(R u85 Z1166 85),Z2192,Z3292⟩,⟨Z528,Z1428,Z2346,Z3546⟩,⟨Z687,Z1751,Z2464,Z3762⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4038,(R u65 Z118 65),(R u65 Z118 65)⟩,Z990,Z2019,(R u57 Z2953 57)⟩,⟨(R u1 Z408 1),Z1221,Z2227,Z3328⟩,⟨Z551,Z1506,Z2373,Z3602⟩,⟨Z747,(R u115 Z1808 115),(R u50 Z2567 50),Z3827⟩⟩,⟨⟨⟨Z160,Z4103,Z160,Z160⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2049,(R u57 Z3117 57)⟩,⟨Z475,(R Z1310 u28 28),Z2260,Z3432⟩,⟨(R Z586 u28 28),(R Z1550 u96 96),Z2395,Z3654⟩,⟨Z782,(R Z1867 u116 116),(R Z2777 u53 53),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3931,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u50 Z896 50),(R u101 Z1936 101),Z2859⟩,⟨Z188,(R u85 Z1112 85),Z2141,(R Z3233 u64 64)⟩,⟨Z509,(R Z1366 u28 28),Z2329,Z3509⟩,⟨(R Z642 u5 5),(R Z1603 u96 96),Z2430,Z3719⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3971,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z959 u17 17) u51 51),(R u101 Z1986 101),(R u57 Z2915 57)⟩,⟨Z334,(R u85 Z1171 85),Z2196,(R u124 Z3301 124)⟩,⟨Z533,(R u124 Z1436 124),Z2358,Z3566⟩,⟨Z707,(R (R Z1761 u97 97) u114 114),Z2477,Z3776⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4054,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1013 u28 28),Z2026,(R u57 Z3011 57)⟩,⟨(R (R Z455 u89 89) u105 105),(R Z1232 u96 96),Z2234,Z3337⟩,⟨Z557,Z1518,Z2379,Z3610⟩,⟨Z760,Z1818,(R u50 Z2659 50),Z3832⟩⟩,⟨⟨⟨Z172,Z4113,Z172,Z172⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2054,Z3168⟩,⟨Z486,(R Z1314 u28 28),Z2264,Z3437⟩,⟨(R Z590 u28 28),Z1569,Z2406,Z3661⟩,⟨Z792,(R u37 Z1873 37),(R Z2803 u117 117),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3943,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u50 Z903 50),(R u101 Z1941 101),Z2875⟩,⟨Z193,(R u21 Z1133 21),Z2161,Z3237⟩,⟨Z516,Z1375,Z2335,Z3515⟩,⟨Z647,(R u50 Z1724 50),Z2444,Z3733⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4019 u32 32) u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,Z970,(R u101 Z1997 101),(R u57 Z2921 57)⟩,⟨Z353,Z1195,(R (R Z2217 u105 105) u123 123),Z3317⟩,⟨Z542,(R u21 Z1452 21),Z2365,Z3572⟩,⟨Z718,Z1774,Z2483,Z3783⟩⟩,⟨⟨⟨Z150,Z4064,Z150,Z150⟩,Z1023,Z2031,(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124)⟩,⟨Z463,(R u57 Z1242 57),Z2251,Z3353⟩,⟨Z561,(R Z1524 u32 32),Z2386,Z3632⟩,⟨Z766,Z1839,Z2753,Z3840⟩⟩,⟨⟨⟨Z176,Z4124,Z176,Z176⟩,(R u21 Z1080 21),Z2060,(R Z3182 u64 64)⟩,⟨Z492,(R (R Z1336 u89 89) u122 122),(R u124 Z2269 124),Z3456⟩,⟨Z598,Z1573,Z2414,Z3668⟩,⟨Z804,(R u101 Z1895 101),Z2815,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3952,(R u65 Z63 65),(R u65 Z63 65)⟩,Z923,(R u37 Z1961 37),(R Z2885 u64 64)⟩,⟨Z288,(R u85 Z1156 85),(R (R Z2168 u105 105) u122 122),(R (R Z3259 u123 123) u125 125)⟩,⟨Z520,(R (R Z1391 u89 89) u123 123),Z2342,Z3522⟩,⟨Z671,(R u50 Z1729 50),(R Z2458 u64 64),Z3758⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4025,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u115 Z981 115),Z2009,(R u57 Z2928 57)⟩,⟨Z401,Z1214,(R (R Z2222 u105 105) u123 123),Z3322⟩,⟨Z546,(R u85 Z1481 85),Z2369,Z3578⟩,⟨Z723,(R u115 Z1797 115),(R u50 Z2560 50),Z3823⟩⟩,⟨⟨⟨Z156,(R (R Z4070 u32 32) u96 96),Z156,Z156⟩,(R Z1039 u116 116),Z2044,(R u124 (R (R Z3103 u116 116) u123 123) 124)⟩,⟨Z471,Z1288,Z2256,Z3399⟩,⟨Z566,Z1543,Z2390,Z3649⟩,⟨Z775,Z1844,Z2767,Z3868⟩⟩,⟨⟨⟨Z180,Z4137,Z180,Z180⟩,(R u85 Z1103 85),(R u57 Z2074 57),(R (R Z3205 u122 122) u125 125)⟩,⟨Z498,(R Z1340 u122 122),(R u37 Z2281 37),Z3470⟩,⟨Z612,Z1595,Z2420,Z3707⟩,⟨Z810,(R u37 Z1907 37),(R u115 Z2837 115),Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3928,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z826 u96 96),(R u101 Z1933 101),(R u115 Z2851 115)⟩,⟨Z185,(R u85 Z1108 85),Z2138,Z3211⟩,⟨Z504,(R Z1363 u28 28),(R u101 Z2311 101),Z3505⟩,⟨Z618,(R Z1600 u96 96),Z2427,Z3715⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3966 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,Z936,(R u37 Z1974 37),(R Z2908 u116 116)⟩,⟨(R Z326 u5 5),(R u85 Z1167 85),Z2193,Z3293⟩,⟨Z529,(R u124 Z1429 124),Z2348,Z3547⟩,⟨Z694,Z1753,Z2469,Z3763⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4041,(R u65 Z126 65),(R u65 Z126 65)⟩,Z992,Z2022,(R u57 (R u50 Z2954 50) 57)⟩,⟨Z429,Z1224,Z2228,Z3331⟩,⟨Z554,Z1507,Z2374,Z3603⟩,⟨Z749,(R u115 Z1810 115),(R u115 (R u113 Z2632 113) 115),Z3828⟩⟩,⟨⟨⟨Z161,Z4104,Z161,Z161⟩,(R u85 Z1060 85),Z2050,(R u57 Z3118 57)⟩,⟨Z476,(R Z1311 u28 28),(R u124 Z2261 124),Z3433⟩,⟨Z587,Z1553,Z2399,Z3656⟩,⟨Z784,(R Z1868 u116 116),Z2793,Z3877⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3936,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u50 Z898 50),(R u101 Z1938 101),Z2862⟩,⟨Z189,Z1129,Z2142,(R Z3234 u64 64)⟩,⟨Z512,Z1367,Z2330,Z3510⟩,⟨(R Z643 u5 5),(R Z1604 u96 96),Z2432,Z3721⟩⟩,⟨⟨⟨Z87,Z3972,Z87,Z87⟩,(R (R Z962 u17 17) u51 51),(R u101 Z1987 101),(R u57 Z2917 57)⟩,⟨Z335,Z1180,Z2201,(R u124 Z3302 124)⟩,⟨Z534,(R u124 Z1440 124),Z2359,Z3568⟩,⟨Z710,(R (R Z1763 u97 97) u114 114),Z2480,Z3778⟩⟩,⟨⟨⟨Z139,Z4056,Z139,Z139⟩,(R Z1014 u28 28),Z2028,(R u57 Z3012 57)⟩,⟨Z459,(R Z1233 u96 96),Z2236,Z3339⟩,⟨Z558,Z1519,Z2382,Z3612⟩,⟨Z761,Z1825,(R u50 Z2660 50),Z3833⟩⟩,⟨⟨⟨Z173,Z4114,Z173,Z173⟩,Z1076,Z2055,(R Z3179 u64 64)⟩,⟨Z488,Z1325,(R u124 Z2265 124),Z3439⟩,⟨(R Z591 u28 28),Z1570,Z2409,Z3663⟩,⟨Z795,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2804 u114 114) u117 117),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3945,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z904 u17 17),Z1957,(R Z2880 u64 64)⟩,⟨(R Z272 u5 5),(R u21 Z1140 21),(R (R Z2164 u105 105) u122 122),Z3245⟩,⟨Z517,Z1384,Z2339,Z3517⟩,⟨Z648,(R u50 Z1726 50),Z2450,Z3746⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4022,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u115 Z971 115),(R u101 Z1998 101),(R u57 Z2922 57)⟩,⟨Z378,Z1201,(R (R Z2219 u105 105) u123 123),Z3318⟩,⟨Z543,(R u21 Z1456 21),Z2366,Z3574⟩,⟨Z719,(R (R Z1788 u33 33) u51 51),Z2486,Z3810⟩⟩,⟨⟨⟨Z151,(R (R Z4067 u32 32) u96 96),Z151,Z151⟩,Z1036,Z2034,(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124)⟩,⟨Z465,(R u57 Z1245 57),(R u124 Z2252 124),Z3375⟩,⟨Z562,Z1532,Z2387,Z3642⟩,⟨Z771,Z1840,(R u50 Z2764 50),Z3854⟩⟩,⟨⟨⟨Z177,Z4129,Z177,Z177⟩,(R u21 Z1081 21),Z2061,Z3183⟩,⟨Z495,(R (R Z1337 u89 89) u122 122),Z2271,Z3460⟩,⟨Z599,(R Z1577 u32 32),Z2415,Z3670⟩,⟨Z805,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2826,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3959,(R u65 Z64 65),(R u65 Z64 65)⟩,Z926,(R u37 Z1962 37),Z2893⟩,⟨Z291,(R u85 Z1157 85),(R Z2169 u122 122),(R (R Z3260 u123 123) u125 125)⟩,⟨Z521,(R (R Z1393 u89 89) u123 123),Z2343,Z3524⟩,⟨Z681,(R u50 Z1732 50),(R Z2459 u64 64),Z3759⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4030,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u115 Z982 115),Z2011,(R u57 (R Z2929 u49 49) 57)⟩,⟨Z403,Z1215,Z2223,Z3323⟩,⟨Z547,(R u85 Z1487 85),Z2370,Z3579⟩,⟨Z724,(R u115 Z1799 115),(R u50 (R Z2562 u49 49) 50),Z3824⟩⟩,⟨⟨⟨Z157,(R (R Z4075 u32 32) u96 96),Z157,Z157⟩,(R Z1040 u116 116),Z2046,(R u57 Z3106 57)⟩,⟨Z472,Z1293,(R u124 Z2257 124),Z3403⟩,⟨Z567,Z1544,Z2391,Z3651⟩,⟨Z777,Z1849,Z2768,Z3873⟩⟩,⟨⟨⟨Z181,Z4140,Z181,Z181⟩,(R u85 Z1104 85),(R u57 Z2076 57),(R (R Z3206 u122 122) u125 125)⟩,⟨Z499,Z1341,(R u37 Z2287 37),Z3475⟩,⟨Z613,Z1596,Z2421,Z3708⟩,⟨Z812,(R u37 Z1908 37),(R u115 Z2838 115),Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3929,(R u65 Z19 65),(R u65 Z19 65)⟩,Z883,(R u101 Z1934 101),Z2852⟩,⟨Z186,(R u85 Z1109 85),Z2139,Z3231⟩,⟨Z505,(R Z1364 u28 28),(R u101 Z2317 101),Z3506⟩,⟨Z619,(R Z1601 u96 96),Z2428,Z3716⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3969,(R u65 Z69 65),(R u65 Z69 65)⟩,Z941,Z1983,(R Z2910 u116 116)⟩,⟨Z331,(R u85 Z1168 85),Z2194,(R u124 Z3295 124)⟩,⟨Z531,(R u124 Z1430 124),Z2354,Z3563⟩,⟨Z697,Z1756,Z2471,Z3764⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4050 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,Z995,Z2023,(R u57 (R u50 Z2955 50) 57)⟩,⟨(R u65 Z434 65),Z1227,Z2230,Z3333⟩,⟨Z555,Z1510,Z2375,Z3604⟩,⟨Z750,(R u115 Z1811 115),(R u115 (R u113 Z2636 113) 115),Z3829⟩⟩,⟨⟨⟨Z163,Z4105,Z163,Z163⟩,(R u85 Z1062 85),Z2052,Z3158⟩,⟨Z478,(R Z1312 u28 28),Z2262,Z3434⟩,⟨(R Z588 u28 28),Z1565,Z2400,Z3658⟩,⟨Z788,(R Z1869 u116 116),Z2794,Z3878⟩⟩⟩,⟨⟨⟨⟨Z35,Z3939,Z35,Z35⟩,(R u50 Z899 50),(R u101 Z1939 101),Z2863⟩,⟨Z191,(R u21 Z1130 21),Z2143,(R Z3235 u64 64)⟩,⟨Z513,Z1372,Z2332,Z3512⟩,⟨(R Z644 u5 5),Z1712,Z2435,Z3722⟩⟩,⟨⟨⟨Z88,Z3977,Z88,Z88⟩,Z967,(R u101 Z1995 101),(R u57 Z2918 57)⟩,⟨Z336,Z1182,Z2205,(R u124 Z3307 124)⟩,⟨Z539,(R Z1441 u96 96),Z2361,Z3569⟩,⟨Z715,Z1765,Z2481,Z3780⟩⟩,⟨⟨⟨Z141,Z4061,Z141,Z141⟩,(R Z1015 u28 28),Z2029,(R u57 Z3015 57)⟩,⟨Z460,(R Z1234 u96 96),Z2238,Z3341⟩,⟨Z559,Z1520,Z2383,Z3613⟩,⟨Z762,Z1828,(R u50 Z2663 50),Z3835⟩⟩,⟨⟨⟨Z174,Z4115,Z174,Z174⟩,(R u21 Z1077 21),Z2056,(R Z3180 u64 64)⟩,⟨Z489,Z1326,(R u124 Z2266 124),Z3446⟩,⟨Z594,Z1571,Z2412,Z3665⟩,⟨(R Z798 u32 32),(R u101 Z1889 101),Z2806,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z3946 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,Z920,Z1958,(R Z2881 u64 64)⟩,⟨Z284,(R u21 Z1142 21),(R (R Z2166 u105 105) u122 122),Z3246⟩,⟨Z518,(R (R Z1389 u89 89) u123 123),Z2340,Z3519⟩,⟨(R Z665 u69 69),Z1727,(R Z2456 u64 64),Z3752⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4023,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u115 Z972 115),(R u101 Z1999 101),(R u57 Z2924 57)⟩,⟨Z379,(R Z1203 u32 32),(R (R Z2220 u105 105) u123 123),Z3319⟩,⟨Z544,(R u21 Z1467 21),Z2367,Z3575⟩,⟨Z720,(R (R Z1791 u33 33) u51 51),Z2487,Z3820⟩⟩,⟨⟨⟨Z154,(R (R Z4068 u32 32) u96 96),Z154,Z154⟩,(R Z1037 u116 116),Z2042,(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨Z469,(R u57 Z1248 57),Z2254,Z3385⟩,⟨Z563,Z1533,Z2388,Z3644⟩,⟨Z772,Z1842,(R u50 Z2765 50),Z3861⟩⟩,⟨⟨⟨Z178,Z4131,Z178,Z178⟩,(R u21 Z1083 21),(R u57 Z2067 57),(R Z3184 u64 64)⟩,⟨Z496,(R (R Z1338 u89 89) u122 122),Z2276,Z3465⟩,⟨Z600,Z1591,Z2417,Z3680⟩,⟨Z807,Z1905,(R (R Z2829 u51 51) u53 53),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3960,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z931 u81 81) u114 114),(R u37 Z1969 37),Z2894⟩,⟨Z293,(R u85 Z1158 85),Z2170,(R (R Z3263 u123 123) u125 125)⟩,⟨Z522,Z1422,Z2344,Z3525⟩,⟨Z683,(R Z1734 u33 33),(R Z2460 u64 64),Z3760⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4032,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z983 u81 81),Z2016,(R u57 (R u50 Z2951 50) 57)⟩,⟨Z404,Z1218,Z2224,Z3325⟩,⟨Z548,(R (R Z1496 u89 89) u125 125),Z2371,Z3598⟩,⟨Z734,Z1800,(R u50 (R Z2563 u49 49) 50),Z3825⟩⟩,⟨⟨⟨Z158,(R (R Z4077 u32 32) u96 96),Z158,Z158⟩,(R Z1041 u116 116),Z2047,(R u57 Z3111 57)⟩,⟨Z473,Z1305,Z2258,Z3424⟩,⟨Z570,Z1545,Z2392,Z3652⟩,⟨Z778,Z1853,(R u50 Z2770 50),Z3874⟩⟩,⟨⟨Z182,(R u85 Z1105 85),(R u57 Z2080 57),(R (R Z3207 u122 122) u125 125)⟩,⟨Z500,Z1353,(R u37 Z2296 37),Z3491⟩,⟨Z614,Z1597,Z2424,Z3710⟩,⟨Z814,(R u37 Z1910 37),(R u115 Z2839 115),Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3930,(R u65 Z21 65),(R u65 Z21 65)⟩,Z894,(R u101 Z1935 101),(R Z2856 u117 117)⟩,⟨Z187,(R u85 Z1111 85),Z2140,(R Z3232 u64 64)⟩,⟨Z507,(R Z1365 u28 28),(R (R Z2325 u105 105) u125 125),Z3508⟩,⟨(R Z639 u5 5),(R Z1602 u96 96),Z2429,Z3718⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3970,(R u65 Z70 65),(R u65 Z70 65)⟩,Z944,(R u101 Z1985 101),(R Z2911 u116 116)⟩,⟨Z333,(R u85 Z1170 85),Z2195,(R u124 Z3296 124)⟩,⟨Z532,(R u124 Z1435 124),Z2356,Z3564⟩,⟨Z704,(R (R Z1759 u97 97) u114 114),Z2475,Z3775⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4053,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1011 u28 28),Z2025,(R u57 Z2956 57)⟩,⟨(R u65 Z443 65),(R Z1230 u96 96),Z2232,Z3335⟩,⟨Z556,Z1517,Z2377,Z3608⟩,⟨Z756,(R Z1813 u97 97),(R (R (R u115 Z2645 115) u116 116) u123 123),Z3830⟩⟩,⟨⟨⟨Z164,Z4110,Z164,Z164⟩,(R u85 Z1066 85),Z2053,Z3167⟩,⟨Z479,Z1313,(R u124 Z2263 124),Z3436⟩,⟨(R Z589 u28 28),Z1566,Z2401,Z3660⟩,⟨Z790,(R Z1870 u116 116),(R (R Z2802 u114 114) u117 117),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3940,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u50 Z901 50),(R u101 Z1940 101),Z2869⟩,⟨Z192,(R u21 Z1131 21),Z2156,(R Z3236 u64 64)⟩,⟨Z515,Z1373,Z2333,Z3514⟩,⟨Z645,Z1723,Z2439,Z3724⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3979,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u115 Z969 115),(R u101 Z1996 101),(R u57 Z2919 57)⟩,⟨Z344,Z1189,Z2214,(R Z3314 u96 96)⟩,⟨Z541,(R u21 Z1449 21),Z2362,Z3570⟩,⟨Z717,Z1770,Z2482,Z3782⟩⟩,⟨⟨⟨Z149,Z4063,Z149,Z149⟩,Z1020,Z2030,(R u124 Z3097 124)⟩,⟨Z462,(R u57 Z1239 57),Z2241,Z3351⟩,⟨Z560,(R Z1521 u32 32),Z2385,Z3620⟩,⟨Z763,Z1831,Z2666,Z3839⟩⟩,⟨⟨⟨Z175,Z4122,Z175,Z175⟩,(R u21 Z1078 21),Z2057,(R Z3181 u64 64)⟩,⟨Z491,Z1331,(R u124 Z2268 124),Z3449⟩,⟨Z597,Z1572,Z2413,Z3666⟩,⟨(R Z801 u32 32),(R u101 Z1891 101),Z2814,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3949,(R u65 Z62 65),(R u65 Z62 65)⟩,Z921,(R u37 Z1959 37),(R Z2884 u64 64)⟩,⟨Z287,(R u21 Z1144 21),(R (R Z2167 u105 105) u122 122),(R (R Z3258 u123 123) u125 125)⟩,⟨Z519,(R (R Z1390 u89 89) u123 123),Z2341,Z3521⟩,⟨(R Z670 u69 69),(R u50 Z1728 50),Z2457,Z3756⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4024,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u115 Z980 115),(R u101 Z2000 101),(R u57 Z2925 57)⟩,⟨Z400,(R Z1206 u32 32),(R Z2221 u123 123),Z3321⟩,⟨Z545,(R u85 Z1475 85),Z2368,Z3577⟩,⟨Z721,Z1796,(R u50 Z2557 50),Z3821⟩⟩,⟨⟨⟨Z155,(R (R Z4069 u32 32) u96 96),Z155,Z155⟩,(R Z1038 u116 116),Z2043,(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124)⟩,⟨Z470,(R u57 Z1251 57),(R u124 Z2255 124),Z3388⟩,⟨Z565,Z1536,Z2389,Z3645⟩,⟨Z774,Z1843,(R u50 Z2766 50),Z3866⟩⟩,⟨⟨⟨Z179,Z4132,Z179,Z179⟩,(R u21 Z1085 21),(R u57 Z2070 57),Z3200⟩,⟨Z497,(R (R Z1339 u89 89) u122 122),(R u37 Z2278 37),Z3467⟩,⟨Z605,Z1592,Z2418,Z3694⟩,⟨Z808,(R u37 Z1906 37),(R (R Z2832 u51 51) u53 53),(R (R Z3903 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3963,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z932 u81 81) u114 114),(R u37 Z1970 37),(R Z2906 u116 116)⟩,⟨(R Z298 u69 69),(R u85 Z1159 85),Z2191,(R u124 Z3291 124)⟩,⟨Z525,(R u124 Z1424 124),Z2345,Z3545⟩,⟨Z684,Z1749,(R Z2461 u64 64),Z3761⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4035 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,Z989,Z2017,(R u57 Z2952 57)⟩,⟨Z405,Z1220,Z2225,Z3327⟩,⟨Z550,Z1500,Z2372,Z3601⟩,⟨Z743,(R u115 Z1801 115),(R u50 (R Z2565 u49 49) 50),Z3826⟩⟩,⟨⟨⟨Z159,(R (R Z4078 u32 32) u96 96),Z159,Z159⟩,(R u21 Z1044 21),Z2048,(R u57 Z3112 57)⟩,⟨Z474,(R Z1309 u28 28),(R u124 Z2259 124),Z3427⟩,⟨Z576,Z1546,Z2394,Z3653⟩,⟨Z781,(R Z1865 u116 116),(R u50 Z2771 50),Z3875⟩⟩,⟨⟨Z183,(R u85 Z1106 85),Z2117,(R (R Z3209 u122 122) u125 125)⟩,⟨Z502,Z1358,Z2299,Z3500⟩,⟨Z616,Z1598,Z2425,Z3712⟩,⟨Z816,(R u37 Z1911 37),(R u115 Z2849 115),Z3924⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
