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
private def s1558029 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1941739) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 120407194837147) (lf 3473717) (lf 120407194837147) (lf 120407194837147)) (node (lf 68723570810925) (lf 10469769244) (lf 68723570810925) (lf 68723570810925)) (node (lf 1744981) (lf 13422362678) (lf 1744981) (lf 1744981))) (node (node (lf 13221666949) (lf 1007715) (lf 13221666949) (lf 13221666949)) (node (lf 1351843) (lf 3408241) (lf 1351843) (lf 1351843)) (node (lf 125908377247941) (lf 327715) (lf 125908377247941) (lf 125908377247941)) (node (lf 6510256201) (lf 15301640259) (lf 6510256201) (lf 6510256201))) (node (node (lf 110510650499205) (lf 8523849851) (lf 110510650499205) (lf 110510650499205)) (node (lf 22542605918217) (lf 3441023) (lf 22542605918217) (lf 22542605918217)) (node (lf 114362699792520) (lf 15301640227) (lf 114362699792520) (lf 114362699792520)) (node (lf 121510666272924) (lf 14227865684) (lf 121510666272924) (lf 121510666272924))) (node (node (lf 46732801155093) (lf 3293443) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695639569) (lf 14362001432) (lf 62125695639569) (lf 62125695639569)) (node (lf 14966972615) (lf 917544) (lf 14966972615) (lf 14966972615)) (node (lf 107598678076773038304280644) (lf 15772450916) (lf 107598678076773038304280644) (lf 107598678076773038304280644)))) (node (node (node (lf 1597573) (lf 1941613) (lf 1597573) (lf 1597573)) (node (lf 122606218043535) (lf 3424567) (lf 122606218043535) (lf 122606218043535)) (node (lf 565315) (lf 10603487262) (lf 565315) (lf 565315)) (node (lf 117112082825364) (lf 15301640246) (lf 117112082825364) (lf 117112082825364))) (node (node (lf 11208302727) (lf 2056419) (lf 11208302727) (lf 11208302727)) (node (lf 1351717) (lf 3391859) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 1335350) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14967087323) (lf 1015875) (lf 14967087323) (lf 14967087323))) (node (node (lf 114358941237384) (lf 68726792364093) (lf 114358941237384) (lf 114358941237384)) (node (lf 10994736881380318609442) (lf 9664118800) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 1794253) (lf 917539) (lf 1794253) (lf 1794253)) (node (lf 69825498701855) (lf 14228111444) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 85771907383428) (lf 3522841) (lf 85771907383428) (lf 85771907383428)) (node (lf 12550824083) (lf 1925144) (lf 12550824083) (lf 12550824083)) (node (lf 1712209) (lf 548916) (lf 1712209) (lf 1712209)) (node (lf 107598678076773038304034852) (lf 917611) (lf 107598678076773038304034852) (lf 107598678076773038304034852)))) (node (node (node (lf 1335443) (lf 130307833036972) (lf 1335443) (lf 1335443)) (node (lf 122056462221454) (lf 3318163) (lf 122056462221454) (lf 122056462221454)) (node (lf 1630403) (lf 109961766567966) (lf 1630403) (lf 1630403)) (node (lf 122060220809366) (lf 1032246) (lf 122060220809366) (lf 122060220809366))) (node (node (lf 11208417415) (lf 8389566549) (lf 11208417415) (lf 11208417415)) (node (lf 94569074278532) (lf 3375485) (lf 94569074278532) (lf 94569074278532)) (node (lf 118210990497927) (lf 13422362659) (lf 118210990497927) (lf 118210990497927)) (node (lf 14967070875) (lf 116561655005256) (lf 14967070875) (lf 14967070875))) (node (node (lf 10403094675) (lf 14020088513050138345532) (lf 10403094675) (lf 10403094675)) (node (lf 1532067) (lf 286744) (lf 1532067) (lf 1532067)) (node (lf 14027432133) (lf 1032227) (lf 14027432133) (lf 14027432133)) (node (lf 122610177982670) (lf 14362214486) (lf 122610177982670) (lf 122610177982670))) (node (node (lf 118208171532435) (lf 3424553) (lf 118208171532435) (lf 118208171532435)) (node (lf 11363716799950764785684) (lf 10469269532) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 114912724066449) (lf 14362001460) (lf 114912724066449) (lf 114912724066449)) (node (lf 15235342503) (lf 1015920) (lf 15235342503) (lf 15235342503)))) (node (node (node (lf 10000343173) (lf 13577312604388730732592) (lf 10000343173) (lf 10000343173)) (node (lf 303139) (lf 3391845) (lf 303139) (lf 303139)) (node (lf 117111747322053) (lf 125354929586206) (lf 117111747322053) (lf 117111747322053)) (node (lf 5839167513) (lf 14362001475) (lf 5839167513) (lf 5839167513))) (node (node (lf 22541666164741) (lf 7852433461) (lf 22541666164741) (lf 22541666164741)) (node (lf 30239321546759) (lf 3539325) (lf 30239321546759) (lf 30239321546759)) (node (lf 7896134315035445444742) (lf 14362001443) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68725987057749) (lf 13422690376) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 29138736029715) (lf 14093884496544365527102) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452263) (lf 442392) (lf 16040452263) (lf 16040452263)) (node (lf 15906480325) (lf 548904) (lf 15906480325) (lf 15906480325)) (node (lf 12986944728738600452128) (lf 1925216) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 117657878806662) (lf 3309867) (lf 117657878806662) (lf 117657878806662)) (node (lf 11437512784544503578646) (lf 10469531676) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14295916691) (lf 1015860) (lf 14295916691) (lf 14295916691)) (lf 15973531814)))) (node (node (node (node (lf 1106053) (lf 1958123) (lf 1106053) (lf 1106053)) (node (lf 120407194820755) (lf 3522869) (lf 120407194820755) (lf 120407194820755)) (node (lf 68723570810909) (lf 125354795368476) (lf 68723570810909) (lf 68723570810909)) (node (lf 51132995510293) (lf 14227767350) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 13221798021) (lf 1007667) (lf 13221798021) (lf 13221798021)) (node (lf 1368227) (lf 3441009) (lf 1368227) (lf 1368227)) (node (lf 125908377182341) (lf 426019) (lf 125908377182341) (lf 125908377182341)) (node (lf 6510256153) (lf 15302418532) (lf 6510256153) (lf 6510256153))) (node (node (lf 86321394720901) (lf 8389615675) (lf 86321394720901) (lf 86321394720901)) (node (lf 57727112241161) (lf 3539327) (lf 57727112241161) (lf 57727112241161)) (node (lf 114362699776136) (lf 15302156388) (lf 114362699776136) (lf 114362699776136)) (node (lf 1826911) (lf 15772319828) (lf 1826911) (lf 1826911))) (node (node (lf 46732801122309) (lf 3449251) (lf 46732801122309) (lf 46732801122309)) (node (lf 3691421747) (lf 786456) (lf 3691421747) (lf 3691421747)) (node (lf 16040714439) (lf 1015848) (lf 16040714439) (lf 16040714439)) (node (lf 107598678076773038304280612) (lf 15301738596) (lf 107598678076773038304280612) (lf 107598678076773038304280612)))) (node (node (node (lf 1204359) (lf 68727060930661) (lf 1204359) (lf 1204359)) (node (lf 87421510402190) (lf 3473719) (lf 87421510402190) (lf 87421510402190)) (node (lf 680003) (lf 10603528222) (lf 680003) (lf 680003)) (node (lf 120960574849172) (lf 876598) (lf 120960574849172) (lf 120960574849172))) (node (node (lf 13355786375) (lf 1859795) (lf 13355786375) (lf 13355786375)) (node (lf 29140078370853) (lf 3252619) (lf 29140078370853) (lf 29140078370853)) (node (lf 118211393167559) (lf 1597475) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846135515) (lf 1597564) (lf 16846135515) (lf 16846135515))) (node (node (lf 114358941221000) (lf 14020088513050675347548) (lf 114358941221000) (lf 114358941221000)) (node (lf 1433773) (lf 9664708624) (lf 1433773) (lf 1433773)) (node (lf 1695939) (lf 1335408) (lf 1695939) (lf 1695939)) (node (lf 69825364418591) (lf 14362083414) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 1237015) (lf 3211559) (lf 1237015) (lf 1237015)) (node (lf 102266595197074) (lf 917528) (lf 102266595197074) (lf 102266595197074)) (node (lf 62128917192777) (lf 1597492) (lf 62128917192777) (lf 62128917192777)) (node (lf 129757741859012) (lf 1925232) (lf 129757741859012) (lf 129757741859012)))) (node (node (node (lf 1597587) (lf 1957999) (lf 1597587) (lf 1597587)) (node (lf 53328528793625) (lf 3375457) (lf 53328528793625) (lf 53328528793625)) (node (lf 1728707) (lf 116558836432926) (lf 1728707) (lf 1728707)) (node (lf 118211594469526) (lf 13422362691) (lf 118211594469526) (lf 118211594469526))) (node (node (lf 13355901063) (lf 8389566517) (lf 13355901063) (lf 13355901063)) (node (lf 125355399856260) (lf 3391869) (lf 125355399856260) (lf 125355399856260)) (node (lf 13490512007) (lf 13423108168) (lf 13490512007) (lf 13490512007)) (node (lf 14698569883) (lf 117661166649416) (lf 14698569883) (lf 14698569883))) (node (node (lf 12013707411) (lf 14020088509751603462204) (lf 12013707411) (lf 12013707411)) (node (lf 15906218149) (lf 1335320) (lf 15906218149) (lf 15906218149)) (node (lf 14832771277) (lf 1335422) (lf 14832771277) (lf 14832771277)) (node (lf 122610177982622) (lf 14362312790) (lf 122610177982622) (lf 122610177982622))) (node (node (lf 118208171532423) (lf 3457321) (lf 118208171532423) (lf 118208171532423)) (node (lf 11363716796102272647188) (lf 10469310492) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1728595) (lf 786484) (lf 1728595) (lf 1728595)) (node (lf 15973761222) (lf 1032304) (lf 15973761222) (lf 15973761222)))) (node (node (node (lf 11074084997) (lf 1007733) (lf 11074084997) (lf 11074084997)) (node (lf 319523) (lf 3424613) (lf 319523) (lf 319523)) (node (lf 125907840344261) (lf 10604118046) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510272585) (lf 14362894422) (lf 6510272585) (lf 6510272585))) (node (node (lf 22541666230281) (lf 8523800663) (lf 22541666230281) (lf 22541666230281)) (node (lf 10846892702916925472774) (lf 3359103) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1646665) (lf 14362632278) (lf 1646665) (lf 1646665)) (node (lf 68725987057693) (lf 13422788680) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 46732801122323) (lf 14093884494345342271550) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452239) (lf 548888) (lf 16040452239) (lf 16040452239)) (node (lf 15906611405) (lf 14362001448) (lf 15906611405) (lf 15906611405)) (node (lf 1859683) (lf 917600) (lf 1859683) (lf 1859683))) (node (node (lf 117658348609670) (lf 3375413) (lf 117658348609670) (lf 117658348609670)) (node (lf 11437512780695877238806) (lf 109961632350236) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14698602707) (lf 1032244) (lf 14698602707) (lf 14698602707)) (lf 62129454227529)))) (node (node (node (node (lf 1204357) (lf 1925347) (lf 1204357) (lf 1204357)) (node (lf 120956816408724) (lf 3359031) (lf 120956816408724) (lf 120956816408724)) (node (lf 69823216672799) (lf 10469900316) (lf 69823216672799) (lf 69823216672799)) (node (lf 120960574963908) (lf 14362001462) (lf 120960574963908) (lf 120960574963908))) (node (node (lf 1105927) (lf 811059) (lf 1105927) (lf 1105927)) (node (lf 1466531) (lf 3482023) (lf 1466531) (lf 1466531)) (node (lf 7822338331541218279556) (lf 1335348) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 5704851481) (lf 917571) (lf 5704851481) (lf 5704851481))) (node (node (lf 113810124955783) (lf 16846119099) (lf 113810124955783) (lf 113810124955783)) (node (lf 10920940888539839889416) (lf 9663873040) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1695949) (lf 1925155) (lf 1695949) (lf 1695949)) (node (lf 69825498701911) (lf 14227996756) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 117108525670547) (lf 3547567) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959857203) (lf 15301640216) (lf 3959857203) (lf 3959857203)) (node (lf 16040845519) (lf 1032232) (lf 16040845519) (lf 16040845519)) (node (lf 107598678058756990325784612) (lf 15301836900) (lf 107598678058756990325784612) (lf 107598678058756990325784612)))) (node (node (node (lf 1335431) (lf 68727060930605) (lf 1335431) (lf 1335431)) (node (lf 122056462254230) (lf 3522871) (lf 122056462254230) (lf 122056462254230)) (node (lf 811075) (lf 10603626526) (lf 811075) (lf 811075)) (node (lf 122609976533143) (lf 917558) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 10134610055) (lf 137454121795762) (lf 10134610055) (lf 10134610055)) (node (lf 55528894308389) (lf 3449251) (lf 55528894308389) (lf 55528894308389)) (node (lf 13893181639) (lf 1335363) (lf 13893181639) (lf 13893181639)) (node (lf 14832853147) (lf 1032259) (lf 14832853147) (lf 14832853147))) (node (node (lf 1204243) (lf 14020088513050675347516) (lf 1204243) (lf 1204243)) (node (lf 1532079) (lf 10469212184) (lf 1532079) (lf 1532079)) (node (lf 1794255) (lf 1015843) (lf 1794255) (lf 1794255)) (node (lf 122610245099679) (lf 125358687682646) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 30238650343447) (lf 3227943) (lf 30238650343447) (lf 30238650343447)) (node (lf 11363464594523139899412) (lf 1015832) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 62128917192721) (lf 13422362676) (lf 62128917192721) (lf 62128917192721)) (node (lf 129757741858980) (lf 1032299) (lf 129757741858980) (lf 129757741858980)))) (node (node (node (lf 873787397950718084) (lf 131407344681134) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 53328528744465) (lf 3408225) (lf 53328528744465) (lf 53328528744465)) (node (lf 1859779) (lf 117658348077086) (lf 1859779) (lf 1859779)) (node (lf 122060220711062) (lf 14227767363) (lf 122060220711062) (lf 122060220711062))) (node (node (lf 13356032135) (lf 7852564565) (lf 13356032135) (lf 13356032135)) (node (lf 1368103) (lf 3416479) (lf 1368103) (lf 1368103)) (node (lf 14430101703) (lf 14227767331) (lf 14430101703) (lf 14430101703)) (node (lf 9224371956933029675162) (lf 13422559304) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 12013723795) (lf 14093884496544902529118) (lf 12013723795) (lf 12013723795)) (node (lf 1433647) (lf 327704) (lf 1433647) (lf 1433647)) (node (lf 15906513101) (lf 426024) (lf 15906513101) (lf 15906513101)) (node (lf 122610177917086) (lf 14362329174) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 86871553228934) (lf 3195179) (lf 86871553228934) (lf 86871553228934)) (node (lf 11363716799950764670996) (lf 10469408796) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 14430150867) (lf 15301640244) (lf 14430150867) (lf 14430150867)) (node (lf 15973761190) (lf 1032316) (lf 15973761190) (lf 15973761190)))) (node (node (node (lf 13221568645) (lf 958515) (lf 13221568645) (lf 13221568645)) (node (lf 417827) (lf 3457381) (lf 417827) (lf 417827)) (node (lf 125908377215173) (lf 10604216350) (lf 125908377215173) (lf 125908377215173)) (node (lf 6510272537) (lf 786499) (lf 6510272537) (lf 6510272537))) (node (node (lf 40134926082057) (lf 8523800631) (lf 40134926082057) (lf 40134926082057)) (node (lf 10846928735012479320070) (lf 3383707) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114362699792580) (lf 786467) (lf 114362699792580) (lf 114362699792580)) (node (lf 121510733455517) (lf 13422805064) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 29139004497941) (lf 3227907) (lf 29139004497941) (lf 29139004497941)) (node (lf 62125695688745) (lf 13422362648) (lf 62125695688745) (lf 62125695688745)) (node (lf 14966989007) (lf 786472) (lf 14966989007) (lf 14966989007)) (node (lf 1876195) (lf 1015904) (lf 1876195) (lf 1876195))) (node (node (lf 10330320810210796666888) (lf 3391797) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11437512784544503480342) (lf 116558702215196) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14430134419) (lf 548918) (lf 14430134419) (lf 14430134419)) (lf 62129454227497)))) (node (node (node (node (lf 1335429) (lf 2056427) (lf 1335429) (lf 1335429)) (node (lf 120956816359564) (lf 3408183) (lf 120956816359564) (lf 120956816359564)) (node (lf 1597507) (lf 10470015004) (lf 1597507) (lf 1597507)) (node (lf 120960574963860) (lf 786486) (lf 120960574963860) (lf 120960574963860))) (node (node (lf 10134560903) (lf 111830139851395718072385586) (lf 10134560903) (lf 10134560903)) (node (lf 1859747) (lf 3359091) (lf 1859747) (lf 1859747)) (node (lf 8412634141899923931268) (lf 442403) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510157849) (lf 1597552) (lf 6510157849) (lf 6510157849))) (node (node (lf 114358941237388) (lf 138004414546106) (lf 114358941237388) (lf 114358941237388)) (node (lf 10920940892388331913224) (lf 9664102416) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1679555) (lf 1925283) (lf 1679555) (lf 1679555)) (node (lf 53332690001951) (lf 14228095060) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 117108525670533) (lf 3383707) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557187603) (lf 876568) (lf 3557187603) (lf 3557187603)) (node (lf 14966972559) (lf 442420) (lf 14966972559) (lf 14966972559)) (node (lf 107598678076771388835266596) (lf 15301853284) (lf 107598678076771388835266596) (lf 107598678076771388835266596)))) (node (node (node (lf 1597575) (lf 130307497500845) (lf 1597575) (lf 1597575)) (node (lf 122056462254222) (lf 3547567) (lf 122056462254222) (lf 122056462254222)) (node (lf 1614019) (lf 10603749406) (lf 1614019) (lf 1614019)) (node (lf 122060220809414) (lf 1015862) (lf 122060220809414) (lf 122060220809414))) (node (node (lf 11208351879) (lf 8389566565) (lf 11208351879) (lf 11208351879)) (node (lf 55528894341157) (lf 3219847) (lf 55528894341157) (lf 55528894341157)) (node (lf 14430052551) (lf 1597603) (lf 14430052551) (lf 14430052551)) (node (lf 16846151899) (lf 1597566) (lf 16846151899) (lf 16846151899))) (node (node (lf 10134659219) (lf 14020088513050675216444) (lf 10134659219) (lf 10134659219)) (node (lf 1925295) (lf 10603446296) (lf 1925295) (lf 1925295)) (node (lf 1053962173398220994) (lf 1335420) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 122609976598687) (lf 15772336214) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 47832447000599) (lf 3408169) (lf 47832447000599) (lf 47832447000599)) (node (lf 11363716799950764785700) (lf 1032216) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 114912858284177) (lf 14227767348) (lf 114912858284177) (lf 114912858284177)) (node (lf 125909249589412) (lf 1925246) (lf 125909249589412) (lf 125909249589412)))) (node (node (node (lf 9463472261) (lf 13577312605488510992464) (lf 9463472261) (lf 9463472261)) (node (lf 1335331) (lf 3375461) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 10603986974) (lf 1613893) (lf 1613893)) (node (lf 6510272597) (lf 14228676692) (lf 6510272597) (lf 6510272597))) (node (node (lf 1122313) (lf 7852564533) (lf 1122313) (lf 1122313)) (node (lf 30239724216359) (lf 3441021) (lf 30239724216359) (lf 30239724216359)) (node (lf 14430036103) (lf 14228414548) (lf 14430036103) (lf 14430036103)) (node (lf 1810525) (lf 15772221512) (lf 1810525) (lf 1810525))) (node (node (lf 1220629) (lf 14093884496544902398014) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 426008) (lf 3288719399) (lf 3288719399)) (node (lf 14832738501) (lf 442408) (lf 14832738501) (lf 14832738501)) (node (lf 122609909481630) (lf 15301640288) (lf 122609909481630) (lf 122609909481630))) (node (node (lf 117658348609682) (lf 3244331) (lf 117658348609682) (lf 117658348609682)) (node (lf 11437512784544503578662) (lf 10469425180) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698586323) (lf 917556) (lf 14698586323) (lf 14698586323)) (lf 15168225446))) (node (node (node (lf 11074183301) (lf 1007735) (lf 11074183301) (lf 11074183301)) (node (lf 811043) (lf 3539301) (lf 811043) (lf 811043)) (node (lf 117111478853765) (lf 10604232734) (lf 117111478853765) (lf 117111478853765)) (node (lf 5839069209) (lf 1597536) (lf 5839069209) (lf 5839069209))) (node (node (lf 110510650499207) (lf 2056315) (lf 110510650499207) (lf 110510650499207)) (node (lf 95668720124038) (lf 3408255) (lf 95668720124038) (lf 95668720124038)) (node (lf 110514207752328) (lf 1335392) (lf 110514207752328) (lf 110514207752328)) (node (lf 121510330736797) (lf 117661971955796) (lf 121510330736797) (lf 121510330736797))) (node (node (lf 29138736029701) (lf 3252619) (lf 29138736029701) (lf 29138736029701)) (node (lf 62125695672361) (lf 14227767320) (lf 62125695672361) (lf 62125695672361)) (node (lf 16040730831) (lf 876584) (lf 16040730831) (lf 16040730831)) (node (lf 1876069) (lf 1032288) (lf 1876069) (lf 1876069))) (node (node (lf 87421711769747) (lf 3424565) (lf 87421711769747) (lf 87421711769747)) (node (lf 68723570860085) (lf 117658213859356) (lf 68723570860085) (lf 68723570860085)) (node (lf 14698569875) (lf 1597494) (lf 14698569875) (lf 14698569875)) (lf 62129453998121)))))
set_option maxRecDepth 65536 in
private def p1558029 : Prog := (q (q (q (q (q (q (q (q (w 0x8f4082824104ad 0xa6615a829887ef 0xfda1fcc2bd0509 0xad415943fb8392) (w 0x8403280148567 0xaea1fec185030e 0xaf615882bb857a 0xa821ffc11f0311)) (q (w 0x85e10b824b0566 0x89a200c05d01e1 0x9fa153c267054e 0x4bc0c94403855a) (w 0x3d410e80ec880b 0x6f40df814e81db 0x4fc0a8814081eb 0x9f615a827c843b))) (q (q (w 0x322098c1310325 0x55c0a7427984f2 0x4b41d944078352 0x100c15b4409826a) (w 0x40c12780f10807 0x102e119805d0376 0xef207ac0f507f9 0xff6071840b0482)) (q (w 0x93a206c2ad056d 0xff41c044038806 0x3d417d83bb06da 0xedc09c83b102ea) (w 0xede01a80a30222 0x9041fec1bb049d 0x98c15b83d507a6 0xd6c05680ed04fe)))) (q (q (q (w 0x40c1e9440f846e 0x5dc0ad814e8823 0x2c400f81890316 0x4740f581ef01a6) (w 0x174208840f079a 0x103e1e780a306e2 0x62a208c1ab0459 0x540df811900ce)) (q (w 0x3d40bb8179029e 0xefc20782ff0827 0x10241db812f079e 0x28c08881a70346) (w 0xb841dbc1f1006a 0x101c0c343cf825e 0x6bc12344078312 0xb7a067c0cf019a))) (q (q (w 0x642204c2dd0342 0x3c40358057080e 0x98c142827f01f6 0x93c15882b704ce) (w 0x8f416681bb0206 0x3d4119824101c6 0xbb416b82d905de 0x444204817505d2)) (q (w 0x4d401a80b50146 0x3c61db83cf05c2 0x3c40cb819d05bd 0x5840d881d081eb) (w 0x7ba0e8c0910116 0x2b4172824f823a 0x91411642638152 0x6ec20180ee848b))))) (q (q (q (q (w 0xb3213fc2330206 0x38c120827f0826 0xb6417782ed04c6 0xb7409682d505ae) (w 0x66c0ce80f505d2 0xd4051811101e2 0xab414440f183e2 0x95c07b80f58582)) (q (w 0x7bc069821081ef 0xab413841f183d6 0xa1407d42578546 0x48c0f8426384ce) (w 0x72408280f684cf 0x9a207bc241047a 0x974000426984ca 0x994146425d84be))) (q (q (w 0x18407180f284bf 0x996132828284e3 0x78213bc2770191 0x2040da427f8442) (w 0x8f403680fc8103 0xa9413940fd820a 0x9ce0ba8190836b 0x212142c12303dd)) (q (w 0x82c125407f80fe 0x3de07180f6810b 0x83610681010499 0x7b2067c0cf0459) (w 0x50a0acc1ef02b2 0x8940f1401b8036 0xa6c144c0f30287 0xadc14782ad0506)))) (q (q (q (w 0x60c07942838572 0x92c0f181e9044a 0x8cc158827b052e 0x60e10581fd015a) (w 0xa6a146c1dd03ed 0x5f40c9428f881a 0xac60b182148547 0xa7214dc2ad0535)) (q (w 0xac0fb429d854a 0xa9609981408057 0xab616280e105d5 0x1de03d800b00ed) (w 0x91a03dc0a501d5 0x44409c40eb840e 0x4a608781288273 0x49a092c10f0249))) (q (q (w 0x28c05f4127821e 0x2fe10182148147 0x2c2100c2010421 0x28405940b18142) (w 0x2ce10182b08143 0x2ea05ec09b0179 0x8e413840bb8136 0x84611b8282840f)) (q (w 0x322000c2610001 0xaa411340c984ea 0xabc0644215856a 0x89e155826c8193) (w 0x52000c2910001 0x44c00a414b8296 0x43e08780148227 0x5211cc32b0029)))))) (q (q (q (q (q (w 0x44400a4107820e 0x45608a80148223 0x520a3c1470029 0xe5c00a42478746) (w 0x9b61d5801484c3 0x52138c3af0029 0xe6c00a4275874e 0xa461bf80148507)) (q (w 0x52154c39f0029 0x4c0a7401586d6 0xaae197814e8027 0x53a004c009029d) (w 0xd1c155400f801e 0x25e04b8238829f 0x452083c32d020d 0xd0c1234115814e))) (q (q (w 0x91e19b82608473 0x9c2130c34f04d9 0xd2c13a426d86a6 0x9d619d828284e3) (w 0xaa2141c3290521 0xc9400a4291867e 0xa260568288802b 0x3ba154c0ad03d1)) (q (w 0xadc132829b0286 0x7f4105824d0572 0x8620a1c233015a 0xec0b680c704ae) (w 0xa740f1403b81c2 0x3bc11080e18502 0x2b411b81fd0286 0x50e0a182230416)))) (q (q (q (w 0xacc0f182210495 0x9b212bc22f0532 0xaae1f78009001e 0x104004816f0095) (w 0x78c1a0404b8086 0x63a157c099013e 0x3e2158c175025e 0x82c0f0406d80da)) (q (w 0x42408683a10752 0x426039813081f3 0x78a01ec03d0189 0x9fc126413183b6) (w 0x4c007823883c3 0x5d420242398012 0x6240ab81c084ff 0x96c10f8258856b))) (q (q (w 0x9661098254843f 0x3f607e80f507f5 0x61c0c48157024d 0xfbc00982aa824f) (w 0x96e0ba818682af 0x1cc155c1370325 0x4c00782708583 0x73c0c7427187d6)) (q (w 0xfc0a0412b8256 0x7cc06c80a2858b 0x7409e42e983ee 0x4a409e401d8282) (w 0x5f60be8112864b 0x2fa195c24104a9 0x5c023432d82be 0x63409c40478092))))) (q (q (q (q (w 0xaa024c03302c2 0x3c40fa402b8052 0x7740f640f183e6 0x6360ee81ea8273) (w 0x84c197c1dd01e1 0x4bc09e433784aa 0x6140108186827b 0x19c08f818a8043)) (q (w 0xcee06980b0823f 0x4fa1a1c11d0311 0x741924347825e 0x41e0338106864b) (w 0x64a1a5c265053d 0x1b21a7c19102c2 0xad40c3435381c6 0xdae097821c856b))) (q (q (w 0x6421a9c10506a5 0xce0ba818f0066 0x3a1bfc1a30739 0x64c0ca815d02f6) (w 0xa40188141043a 0x876018819282f7 0xb6a107c20f0161 0x84c0fc4397834e)) (q (w 0x6b40c3421f843e 0x5e40c341ad8366 0xe6e0ee81ee8367 0xe7e1ce819d05b5) (w 0x3e21cbc3970739 0x41a07cc3a103fa 0x42407c834300ca 0xafc0ba83fb061e)))) (q (q (q (w 0x8541ca829705f2 0x8cc1bf82a70816 0xda411e824101c6 0x42c1d682db06b2) (w 0xe641ce837d021a 0x5ec0fb40f9873e 0xe4a083c12f05d2 0x3e61d4839701f2)) (q (w 0xe92085c1dd020d 0x4b40a040f981f2 0x7bc19d81ea821b 0x4c123417b8456) (w 0x7be1e1800f0012 0x6540c8813702f9 0xa5e01180b082fb 0x9c61f5800904e1))) (q (q (w 0x9c2153c05300f5 0xff2138c1bf037a 0xd0216dc2410206 0x4c04b42f983ca) (w 0x3ea04bc009001e 0x71412a406f80de 0x82c15742558482 0xabe19182330682)) (q (w 0xd140df81bd012d 0xd0c08b82f8812f 0xbe604f80990312 0xf604c809b0079) (w 0x8cc17c819f0661 0x7f41a442f98646 0xcc419083430682 0x3cc02b82f9033e))))))) (q (q (q (q (q (q (w 0x27410a817305a2 0xc8c119809f0132 0x27e14c827d066a 0x27e04f824106a1) (w 0x27404d806f064d 0x1be168809f050e 0xd34037819905a1 0x1bc11d835080df)) (q (w 0x4ac0d3833080df 0x15c1788187012e 0x90407983090816 0xcf41a8823301ee) (w 0x27404d8327069a 0x1bc19c81750132 0x4741a340978646 0xdc198834d055e))) (q (q (w 0x26404d80c5007a 0x6d403783390692 0xf604b8281053a 0x7fc1a0810b0661) (w 0xce41a2803d03fa 0xb44190834900de 0xcf40d182d0807b 0xaa201ec03d066a)) (q (w 0x8cc16d406f846e 0x26611b8288812f 0x75a04dc22f03c1 0x95204ec1d3029a) (w 0x13c151409f8476 0x3cc1a581e481ef 0xf8411c4173846e 0x7240e383d483a7)))) (q (q (q (w 0xc540e2831e838f 0xa6404c41c7838e 0x72601e825c8133 0x9e2000c03d0001) (w 0xf413b41d7807a 0xf601e80c883c3 0xd6a000c00103ad 0xa42064c3cd015a)) (q (w 0xf640098009001e 0x3ce05680f283af 0x8560f6829703d5 0xf6210ec0350439) (w 0x80e102820301e2 0x722072c0e501dd 0x932102c1e10172 0x9aa11cc24301fe))) (q (q (w 0x2f201ec0bb007a 0x2ee06280c701ae 0x2f606f80dd03c1 0x99a06bc0ff01c9) (w 0x80c0f840dd8406 0x26101800881bf 0x4a007c203001d 0x80c02540138406)) (q (w 0x39610181068097 0x52083c2030215 0x4c141410b8012 0x4c13041e18012) (w 0x4c007810a83e3 0x80e11180ee8217 0x7c6004800f03e1 0x7820f4c20b03d1))))) (q (q (q (q (w 0x77406f41e1801e 0x88e12c80f081bf 0x2ec06382270179 0x8a411f82228177) (w 0x89e01881f6818f 0x832055c0ab01dd 0x8bc0f440ef8466 0x216117808483d3)) (q (w 0x8360cc819705c5 0x3c00980090229 0x26613e80988477 0xa1411fc01f0315) (w 0x19c04342438246 0x77412740438086 0x1fe032807e849f 0x43a079c23701e5))) (q (q (w 0x4840a7800f0026 0x93c172414f8246 0x3a12ac0a9015a 0x1ba0a8c15102be) (w 0xa40a04259822e 0x5c40b7815684bb 0x99e08e818c84c3 0x28a102c0b70409)) (q (w 0xd60fa81f3006a 0x8b2051c23d06a5 0x63a052c0a5014e 0x86c12941f58456) (w 0x404055421b84a2 0x444089818e8157 0x94608181428227 0xb4a129c1b70109)))) (q (q (q (w 0x6bc158426b834e 0x5d405280d101d6 0x68c0ce824704ea 0x34003801105a6) (w 0x2003c26b0666 0xcfa000c05f00b2 0x36405f4007800e 0xba2006c1f703e6)) (q (w 0x460038111022a 0x3bc08080af0405 0x2400840a5846e 0x3460968324815f) (w 0xf9a075c11d0141 0xfcc104820b04ce 0x3b413282b90436 0xb2a02ec05d0206))) (q (q (w 0x82c050803b0096 0xd9405481df03fa 0xf9c08e80de8097 0xbbc1ef83f30096) (w 0x17418381bd037e 0xfd40db82ef0152 0x12c0d383bc8097 0xf7a025c3df05de)) (q (w 0x3aa02ec2ef034e 0x8fa054c1850042 0x4740bd40df8046 0x28606f80a10152) (w 0x28402ec05d0779 0x5d40c4404b8096 0x8c00f81888143 0x56c0c6401f82ea)))))) (q (q (q (q (q (w 0xf24025837a8153 0x6a40b0814e8097 0x37e0ba817d0326 0x3ae0f98165031d) (w 0x3b60b181650329 0x22077c22705d1 0x812004c1bf037a 0x6f40c3411581fe)) (q (w 0x5140a681c082b7 0x5140af80d082c3 0x94a068c1f3001a 0xaf404241638566) (w 0x44a0bdc24107ee 0x44e0be807300e2 0xdd20bec00300d1 0xacc15d8085066e))) (q (q (w 0xde412082950526 0x77e0ce82d68383 0x22403880470029 0x11e0c9818f00e6) (w 0xb1c1ba817b061a 0x5a40b68107025e 0xdb41b3837b06f2 0x68c1b78175034e)) (q (w 0xb5c0ef837106ee 0x11c0b8810a8113 0x4ac158812f039a 0x25418682c702ea) (w 0x70404481d90126 0x69c1b7836d06ee 0xd9c11e82d70346 0x11e0ef837106f6)))) (q (q (q (w 0x89406180c103c9 0x9a414c806d00fa 0xfec16182bf04be 0xc3407e81050126) (w 0xdd40358073045e 0x87409b828d0326 0x15c0328117002a 0x5d412d81850042)) (q (w 0x6e40dd836f05ea 0x5611e8379036e 0x70c15881a706d9 0x1b40d1836e80db) (w 0xdc41b38015008e 0xb5c1bd835503be 0x6bc116401586e6 0x11e02780530322))) (q (q (w 0x6ac06f80550459 0x5d402381870312 0x5d40c7405383ba 0x9cc027811080db) (w 0x202019c06d0066 0x2c0be4073837a 0x2060bf841080fb 0x7aa044c17f0489)) (q (w 0x6f403e4093829e 0x1f60bb8189030a 0x53c049820f0735 0x8cc11c409583ba) (w 0x1ce0bb80728183 0x3aa055c2330155 0x82c0f340c3826a 0x3ae120808481bf))))) (q (q (q (q (w 0x42e11981030801 0xf720b6c0650365 0x9fc17e4171832e 0x4cc162417b85f6) (w 0x5d4019812682fb 0x73c0e681d28067 0xf340ce83d68323 0x5c41e341918322)) (q (w 0x1fc008417187a6 0x424138802100ff 0x2084c1750256 0xf8c05680f301ae) (w 0xfa405c80b7020e 0x38c0558233074a 0xf8a000c361071a 0xf1403080f3020e))) (q (q (w 0x407e831b0212 0x38c205830506c2 0xe340ce83d10482 0x4240d183c48003) (w 0x9ec1fc80a30636 0xc140ce83d10002 0x9041c680e30816 0xffa000c3f107e6)) (q (w 0x4175406180ce 0x600a83b907b6 0xfda033c2110495 0x62a055c0a301ea) (w 0x2de0db824904b2 0x23604681670115 0xe6c0f681210401 0xb6205cc0b103ba)))) (q (q (q (w 0x35e1c28387033a 0x3d609b80ef0555 0xa0c029809503c1 0x5d407a80c30652) (w 0x7c142409583ba 0xb6200fc1dd012a 0x2561c183870346 0x2fa00fc0d7003e)) (q (w 0x8c0658125028a 0x4a011c1eb042a 0x48c05440898112 0x2a60ee824301ba) (w 0x102206bc2010429 0x10c03f40dd834e 0x1fe0d383868087 0x95c04c8057016d))) (q (q (w 0x4204cc0ad0532 0xba205bc11f02da 0xadc096829b0262 0x6fc0de808503c2) (w 0xd5c0fe80b7036e 0x7c1c4822f0416 0x39c02c80f2810b 0x2f414f81c904ca)) (q (w 0xe408b821900de 0x5f405d813f02d2 0x2140128133007e 0xb2417b826f0542) (w 0xec08180ff0132 0xe2c07c80ad0286 0xe24105835703fa 0xe041c68367003e)))))))) (q (q (q (q (q (q (q (w 0x9041c8401f80fe 0xb641c78387003e 0x8ac202401f812a 0xef40d282ee8073) (w 0x26004802080b3 0x364014832d0281 0xa60ee828d05d2 0x1fe1ea819905dd)) (q (w 0xfd410581fd01c1 0x540568001040e 0xbbc1b283e7046a 0x4ec00f80e503b6) (w 0x164083807f00b2 0x7f40f4405980fe 0xa04000829d07ea 0x15c07180ad01e6))) (q (q (w 0x6140c38015022e 0x4340ab407f82f2 0xc1c0de81bf04c2 0x2b401d81030596) (w 0x82c0fe814307be 0x417783f5002a 0x12c12783e70276 0x2161b280590792)) (q (w 0x93c1f3836500fe 0x1641e4813b0096 0x8840b94095803e 0x62402f811700ce) (w 0xc1c0628065040a 0x40407f810304de 0x82c0fe814304ae 0x2b400082ef07ea)))) (q (q (q (w 0xdc00a80e3046e 0x5e403f81b7012a 0xfb400f80f9009a 0x12c12783e70276) (w 0x1361b280590792 0xfe020803f04d9 0x76c0c3805702e5 0x98408b800d02ee)) (q (w 0x4cc0be813f02de 0xc1c01f8085016e 0x2b401d81030596 0x7f41ef814301c6) (w 0xbbc1fa80150416 0xf9c09d801f0002 0x1641e4804b049e 0x7a201dc04d06ca))) (q (q (w 0xfe05680f30696 0x61201dc03b00b9 0x5440a0404182ea 0xb92025c13f03f2) (w 0x136104820b0272 0xa202cc28f01d5 0xa60ee80350166 0x8840ed82bb0445)) (q (w 0x15c079817304f6 0x8f40c28187022e 0xd6056801f01c6 0x17607c81010229) (w 0x28202fc19b05c5 0xadc02b829b04b2 0x8bc12080eb00ce 0x10a03fc0ad0416))))) (q (q (q (q (w 0x1fc16781b70582 0x864156803b07f6 0x26416682a1057e 0x5d400a81430206) (w 0x7c10581a105be 0xb8c0b5805f05c2 0x10e16a82eb03fe 0x1b609a81cf00d9)) (q (w 0x2e2021c04305d9 0x30c05f40858196 0x85401180cb02ea 0x90410b8209009a) (w 0x17c170813b0076 0x77416a81ff02d6 0x10c172832f0426 0x8cc17182eb036e))) (q (q (w 0x43a011c2ed002a 0x3d4061814f008e 0x5d4020825b0486 0xb9401180dd03ba) (w 0x4ec16982e30086 0x172011c05f05c2 0x19a021c05b00c6 0x540fe80ad0416)) (q (w 0xb7416a810705ca 0xec12080230002 0xb8c17681b90462 0x11c10682e0808f) (w 0x60c0218262808f 0x540a1806b01c6 0x4bc172822b0326 0x834170810701ca)))) (q (q (q (w 0xb7416a82e7008e 0x7c11e80230002 0x10e176803b0482 0x7f403f81b70069) (w 0xac40ba82e50386 0x417682d5020e 0xb7c00a803b05c6 0x11e01182dd0086)) (q (w 0xd40f181b700b1 0x84c078822b03b6 0x50c04c82bf013e 0x71411981fd0416) (w 0x63406980b8806b 0xb9408e824f0152 0x95402382e1006a 0xec02182df002a))) (q (q (w 0x8c16e800105da 0x56a011c2e305aa 0xac152404382ee 0xe601c80e4808f) (w 0xae099802b027d 0x12e01380310095 0x3e009800f015d 0x3b2026c0ef0329)) (q (w 0x13202cc13501de 0x69c1d8404d83ea 0x7740ac405b8346 0x17e0d283b480bb) (w 0x1740aa801b0161 0x32c06b82150236 0x22200dc1dd0052 0x15c021402981d2)))))) (q (q (q (q (q (w 0x7f4081803f0602 0xf741ae83d70286 0x10e00f801501c6 0x28c02ec19d0629) (w 0x71c06382c304be 0xa9c028808b045a 0x8f400a8023009e 0xc52031c01f0076)) (q (w 0x71c0ce83d30156 0x61c0d681a9011e 0x3c405980db00c6 0x4bc000803b0086) (w 0x5408b8129001a 0x6c09d8023003e 0x4c0bf8029000a 0x624153808080c7))) (q (q (w 0xc2a033c17f030a 0xaec18983190306 0x8f40e3832b0156 0x154067407f8482) (w 0x1fc04181d1011e 0x3c410980bf01b6 0x5fc00a8023003e 0xf2a02ac1710076)) (q (w 0x39402a83c10332 0x18c033800101a2 0x4ec01180130052 0x5dc03040298036) (w 0x40c18081990782 0xf2c1ae83d70286 0x6c011801507ba 0x5dc208802080ab)))) (q (q (q (w 0x18c03f817080c7 0x33406d807b03a2 0x1540788213017e 0xec099811100f2) (w 0x1c007800d01ca 0x54011801f0002 0x36014801b0276 0x7cc0af804705d1)) (q (w 0xefa006c00d025a 0x3e01183cb0346 0x3c0cc819d0781 0x2ac18b400f8046) (w 0xf740eb81cd0076 0x70c00a8023003e 0xec05583128053 0x7c1e381ef039a))) (q (q (w 0x68c0e180150046 0x63c192815d0052 0x6c011800f025e 0x87a014c00d0456) (w 0x43c12f821d0586 0x840518105009e 0xec18e825b0082 0x8c00f81cd0352)) (q (w 0x11e0c781c3002a 0x405681fd0189 0xdc1458363036a 0x7e40a080a3016a) (w 0x5940ae803b063a 0xf9402381f10256 0x4ec011801f002a 0xde097818f080a))))) (q (q (q (q (w 0x61c14381630001 0x2d407b831901f6 0x1d411e82410156 0x594025803b03f2) (w 0x54071814d0256 0x1ac09d8023003e 0x4bc0c781c3080a 0xc2c0fe803e808f)) (q (w 0x15c08b83190002 0xec12d80410156 0x11c11d81cd0352 0x4bc0c781c3006e) (w 0x8c00f801501c6 0xde11580a70276 0x3cc060835f0079 0xacc10580fb014a))) (q (q (w 0xafc0c8825f04ca 0xcac06a80010586 0xec109832d047a 0x9c018814103f2) (w 0x7c071806b00ee 0x9400d80370276 0x61c02b81c30266 0xa4115823b0352)) (q (w 0x9600a8023001a 0x7e405f80db0115 0xbc04540318266 0x6c4012809d0062) (w 0x8ec00d8029006e 0x37c1e84025801a 0x2ac02e4031879a 0x2fc06d8091038e)))) (q (q (q (w 0xd201ec13303f2 0xc641858035815a 0x3f4048803f862a 0x10c01e80b5005e) (w 0x4ec00f803b0002 0x1f408b801b006e 0x5411d80290046 0x23a017c025001a)) (q (w 0xb40398069035a 0xc012802f00ee 0xa401b82290016 0x2e006823b0036) (w 0xbcc17f80350605 0x7c00a80e30816 0xc02012c2410046 0xf5c1ae802d84a2))) (q (q (w 0x401d8015004a 0x6c0068029006e 0x6f405b402f8276 0xa411d800b005e) (w 0xa3c037400b801a 0xd7410580eb03fa 0x324018402f87ae 0x8cc15b819d0536)) (q (w 0x3ac0ce83cc8063 0x5401d802f0062 0x6c01b81db0046 0x62408b80b7036e) (w 0x29c030814b00ca 0x3411580290016 0xc5c0e580aa805f 0x2ac01f40318796))))))) (q (q (q (q (q (w 0x8c00f8031038e 0x340148037002a 0x7e2018c03b0036 0x2440b2815d04ba) (w 0xbc0258031008a 0xbe005812d029a 0xc201ac13b0001 0x1a40278051011a)) (q (w 0xbc0b082b50042 0x8ac005814d006a 0x8a005c029001a 0x2c1e983dd033a) (w 0x6c0068029006e 0x8c0d183c68017 0x54c09e400d87ba 0xf4a010c1190082))) (q (q (w 0x8c0068021033a 0xaa006c00b07ba 0x6fc0c280b70456 0x5401680298232) (w 0x6c1eb800d0016 0xae09d800106ba 0x78c0ed80e5001d 0xf041038281053a)) (q (w 0x410581fd0056 0x7c1eb835d015a 0x8cc00d813b0046 0xea015c015001a) (w 0x6c0078029004a 0xac09d80010016 0x68c17e4001801a 0x6400b8153010e)))) (q (q (q (w 0x1c42058147003a 0x9c01d81d50482 0xe41b5804d0042 0x38c0038001025e) (w 0x514011801f002a 0xac006800b0292 0x2e011805b0003 0x2c006c00100bd)) (q (w 0x2e00583c10046 0x26c08b81b70081 0x40c10581fb0436 0x99415c8281053a) (w 0x5407183dd0216 0x41da8023003e 0x44c0e68092801f 0x9340ee80a90412))) (q (q (w 0x40c119800f07ae 0x90419f82650572 0xec051831700da 0xf74085827b07f2) (w 0x8c00a801f01c6 0x2e00583cb07b6 0x99415c80970075 0x7c00a80e30216)) (q (w 0x69c011400f8046 0x3c00bc0010776 0x1b403a400b8016 0x140018009069e) (w 0x21405f400382ea 0x5b40df8012800b 0x69c17d400980a6 0x164002400f8006))))) (q (q (q (w 0x160ee832f0152 0x4416081a70621 0x5ea008c17501ee 0x4440248065034e) (w 0xea009c181026e 0x70c00980110156 0x7c00a8033024e 0x1c0ba80010046)) (q (w 0x8c0078017000a 0x4011805b0002 0x3401140058016 0x30c0048290800f) (w 0xc040ba800301ea 0x1c0ee833f0782 0xc5c051803a8013 0xa4413d82c107f2))) (q (q (w 0xd7402b806501e6 0xf5c0ba8003024e 0x5407183c10602 0x1c0008023003e) (w 0xe00580050012 0xc1d981a70795 0x67c001c0010046 0x6741da40058046)) (w 0xc0008023000a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1558029 : (runProg 5 (evenMask 217) (s1558029,get4 s1558029 0) p1558029).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h64 h96 h115 h116 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u108 := (R u44 Z2223 44)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u115 Z3027 115) 121) 124)
  have u128 := (R u124 (R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123) 124)
  have u92 := (R u124 (R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123) 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have u5 := Z3893
  have u69 := Z3894
  have u91 := (R u124 (R u96 (R u92 Z1427 92) 96) 124)
  have u90 := (R u124 (R u96 (R u92 Z1433 92) 96) 124)
  have u84 := (R u124 (R u96 (R u92 Z1438 92) 96) 124)
  have u76 := (R u124 (R u96 (R u92 Z1439 92) 96) 124)
  have u95 := (R u128 (R u96 (R u92 Z1639 92) 96) 128)
  have u94 := (R u128 (R u96 (R u92 Z1645 92) 96) 128)
  have u88 := (R u128 (R u96 (R u92 Z1650 92) 96) 128)
  have u80 := (R u128 (R u96 (R u92 Z1651 92) 96) 128)
  have good : Claims4 f s1558029 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u101 (R u85 Z2736 85) 101),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z648,Z3568,Z648,Z648⟩,⟨Z1518,(R Z3952 u112 112),Z1518,Z1518⟩,⟨Z2117,(R Z4053 u91 91),Z2117,Z2117⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z2923 57),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z3827,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1755,(R Z3981 u84 84),Z1755,Z1755⟩,⟨(R u44 Z2234 44),Z4087,(R u44 Z2234 44),(R u44 Z2234 44)⟩⟩,⟨⟨Z180,(R u57 Z3106 57),Z180,Z180⟩,⟨Z992,Z3883,Z992,Z992⟩,⟨(R (R Z1869 u108 108) u116 116),Z4001,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R (R Z2379 u112 112) u126 126),(R Z4115 u112 112),(R (R Z2379 u112 112) u126 126),(R (R Z2379 u112 112) u126 126)⟩⟩,⟨⟨Z475,Z3325,Z475,Z475⟩,⟨Z1201,(R Z3930 u76 76),Z1201,Z1201⟩,⟨(R u101 Z1995 101),(R (R Z4030 u84 84) u120 120),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2562,Z4143,Z2562,Z2562⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z2753,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z768,Z3575,Z768,Z768⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3961,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2167 u108 108) u122 122),(R Z4057 u91 91),(R (R Z2167 u108 108) u122 122),(R (R Z2167 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z2939 121),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z883,Z3835,Z883,Z883⟩,⟨Z1763,(R Z3986 u91 91),Z1763,Z1763⟩,⟨(R u101 Z2304 101),(R Z4099 u126 126),(R u101 Z2304 101),(R u101 Z2304 101)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3178,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z3902 u91 91),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u101 Z1891 101),(R Z4009 u120 120),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2392,(R Z4123 u127 127),Z2392,Z2392⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3439,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u121 Z1280 121),(R Z3935 u76 76),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2011,(R Z4036 u90 90),Z2011,Z2011⟩,⟨Z2567,(R Z4154 u120 120),Z2567,Z2567⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z2803 u120 120) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z775 u80 80) u95 95),Z3756,(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3969,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z4064 u91 91) u127 127),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z2952 57),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z930 u84 84) u90 90),Z3873,(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨Z1800,Z3993,Z1800,Z1800⟩,⟨(R u101 Z2317 101),Z4103,(R u101 Z2317 101),(R u101 Z2317 101)⟩⟩,⟨⟨(R u65 Z437 65),(R Z3182 u64 64),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 Z1069 85),(R Z3920 u76 76),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u101 Z1932 101),(R Z4015 u127 127),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R (R Z2429 u112 112) u127 127),(R Z4129 u120 120),(R (R Z2429 u112 112) u127 127),(R (R Z2429 u112 112) u127 127)⟩⟩,⟨⟨Z551,Z3510,Z551,Z551⟩,⟨(R Z1311 u28 28),Z3941,(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2050,(R Z4040 u90 90),Z2050,Z2050⟩,⟨(R u115 Z2636 115),(R (R Z4163 u120 120) u126 126),(R u115 Z2636 115),(R u115 Z2636 115)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z2885 u64 64),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z3776,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1749,Z3973,Z1749,Z1749⟩,⟨(R u44 Z2227 44),Z4083,(R u44 Z2227 44),(R u44 Z2227 44)⟩⟩,⟨⟨Z155,(R u57 Z2956 57),Z155,Z155⟩,⟨Z944,Z3879,Z944,Z944⟩,⟨Z1813,Z3997,Z1813,Z1813⟩,⟨Z2341,(R Z4110 u120 120),Z2341,Z2341⟩⟩,⟨⟨Z462,(R Z3235 u64 64),Z462,Z462⟩,⟨(R u85 Z1168 85),(R (R Z3924 u76 76) u91 91),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u101 Z1937 101),(R Z4020 u84 84),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2459 u64 64),(R Z4136 u112 112),(R Z2459 u64 64),(R Z2459 u64 64)⟩⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z3524,(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨(R Z1364 u28 28),Z3947,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2100 121),(R (R Z4048 u90 90) u126 126),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R (R (R u115 Z2645 115) u116 116) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u101 (R u85 Z2742 85) 101),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z657,Z3570,Z657,Z657⟩,⟨Z1519,Z3953,Z1519,Z1519⟩,⟨Z2135,(R Z4054 u91 91),Z2135,Z2135⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z2925 57),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z3828,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1758,(R Z3983 u90 90),Z1758,Z1758⟩,⟨(R u44 Z2236 44),Z4088,(R u44 Z2236 44),(R u44 Z2236 44)⟩⟩,⟨⟨Z284,(R u57 Z3112 57),Z284,Z284⟩,⟨Z999,Z3886,Z999,Z999⟩,⟨(R (R Z1870 u108 108) u116 116),Z4002,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2382,Z4119,Z2382,Z2382⟩⟩,⟨⟨Z479,Z3333,Z479,Z479⟩,⟨(R u57 Z1239 57),(R (R Z3931 u76 76) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u101 Z1996 101),(R (R Z4032 u84 84) u126 126),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2563,(R Z4144 u120 120),Z2563,Z2563⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2764,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z771 u80 80) u95 95),Z3577,(R (R Z771 u80 80) u95 95),(R (R Z771 u80 80) u95 95)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z3963 u84 84),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R Z2169 u108 108) u122 122),(R Z4059 u91 91),(R (R Z2169 u108 108) u122 122),(R (R Z2169 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z118 65),(R u121 Z2942 121),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z894,Z3854,Z894,Z894⟩,⟨Z1796,Z3990,Z1796,Z1796⟩,⟨(R u101 Z2310 101),(R Z4100 u126 126),(R u101 Z2310 101),(R u101 Z2310 101)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z3179 u64 64),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u85 Z1060 85),(R Z3917 u127 127),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u101 Z1894 101),(R Z4010 u120 120),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2401,(R Z4124 u112 112),Z2401,Z2401⟩⟩,⟨⟨Z512,Z3500,Z512,Z512⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z3936 u76 76) u120 120),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2028,(R Z4037 u90 90),Z2028,Z2028⟩,⟨(R (R Z2588 u116 116) u122 122),(R Z4155 u120 120),(R (R Z2588 u116 116) u122 122),(R (R Z2588 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2806,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z784,Z3758,Z784,Z784⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3970,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2220 u108 108) u123 123),Z4079,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z2953 57),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z933 u84 84) u90 90),Z3874,(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨(R u115 Z1801 115),Z3994,(R u115 Z1801 115),(R u115 Z1801 115)⟩,⟨(R u101 Z2320 101),Z4104,(R u101 Z2320 101),(R u101 Z2320 101)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3184 u64 64),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u85 Z1109 85),(R Z3921 u76 76),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u101 Z1933 101),(R Z4016 u127 127),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R (R Z2431 u112 112) u127 127),(R Z4131 u126 126),(R (R Z2431 u112 112) u127 127),(R (R Z2431 u112 112) u127 127)⟩⟩,⟨⟨Z556,Z3512,Z556,Z556⟩,⟨(R Z1312 u28 28),(R Z3943 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2064,(R (R Z4041 u90 90) u112 112),Z2064,Z2064⟩,⟨(R (R (R u115 Z2641 115) u116 116) u123 123),(R (R Z4164 u120 120) u127 127),(R (R (R u115 Z2641 115) u116 116) u123 123),(R (R (R u115 Z2641 115) u116 116) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u57 Z2915 57),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z3778,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1750,(R Z3977 u120 120),Z1750,Z1750⟩,⟨(R u44 Z2228 44),Z4084,(R u44 Z2228 44),(R u44 Z2228 44)⟩⟩,⟨⟨Z158,(R u57 Z3011 57),Z158,Z158⟩,⟨(R Z959 u51 51),Z3880,(R Z959 u51 51),(R Z959 u51 51)⟩,⟨Z1818,Z3998,Z1818,Z1818⟩,⟨Z2345,(R Z4112 u126 126),Z2345,Z2345⟩⟩,⟨⟨Z469,(R Z3236 u64 64),Z469,Z469⟩,⟨(R u85 Z1171 85),(R Z3926 u76 76),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R u101 Z1939 101),(R Z4024 u84 84),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2488,(R (R Z4137 u112 112) u120 120),Z2488,Z2488⟩⟩,⟨⟨(R (R Z563 u76 76) u91 91),Z3563,(R (R Z563 u76 76) u91 91),(R (R Z563 u76 76) u91 91)⟩,⟨(R Z1365 u28 28),Z3949,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2102 121),(R (R Z4049 u90 90) u127 127),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2659⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u101 (R u85 Z2745 85) 101),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z720 u80 80) u94 94),Z3572,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨Z1572,(R Z3957 u120 120),Z1572,Z1572⟩,⟨(R (R Z2164 u108 108) u122 122),(R Z4055 u91 91),(R (R Z2164 u108 108) u122 122),(R (R Z2164 u108 108) u122 122)⟩⟩,⟨⟨Z88,(R u57 Z2927 57),Z88,Z88⟩,⟨(R u85 (R u65 Z873 65) 85),Z3830,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,⟨Z1760,(R Z3984 u90 90),Z1760,Z1760⟩,⟨(R u44 Z2238 44),(R Z4095 u120 120),(R u44 Z2238 44),(R u44 Z2238 44)⟩⟩,⟨⟨Z344,(R u121 Z3150 121),Z344,Z344⟩,⟨(R Z1013 u28 28),(R Z3895 u76 76),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R u101 Z1889 101),Z4006,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2388,(R Z4120 u120 120),Z2388,Z2388⟩⟩,⟨⟨Z492,Z3339,Z492,Z492⟩,⟨(R u57 Z1242 57),(R Z3932 u76 76),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u101 Z1998 101),(R (R Z4033 u84 84) u127 127),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2565,(R Z4146 u126 126),Z2565,Z2565⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2768,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z773 u80 80) u95 95),Z3579,(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z3964 u90 90),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2214,(R (R Z4061 u91 91) u120 120),Z2214,Z2214⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z898,Z3861,Z898,Z898⟩,⟨(R u115 Z1797 115),Z3991,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u101 Z2311 101),(R Z4101 u127 127),(R u101 Z2311 101),(R u101 Z2311 101)⟩⟩,⟨⟨Z406,(R Z3180 u64 64),Z406,Z406⟩,⟨(R u85 Z1066 85),(R Z3918 u76 76),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R u101 Z1895 101),(R Z4013 u126 126),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2421,Z4125,Z2421,Z2421⟩⟩,⟨⟨Z518,Z3501,Z518,Z518⟩,⟨(R Z1309 u28 28),(R (R Z3938 u76 76) u126 126),(R Z1309 u28 28),(R Z1309 u28 28)⟩,⟨Z2031,(R Z4038 u90 90),Z2031,Z2031⟩,⟨(R (R Z2589 u116 116) u122 122),(R Z4160 u127 127),(R (R Z2589 u116 116) u122 122),(R (R Z2589 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z2856 u120 120) u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z795,Z3759,Z795,Z795⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3971,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2221 u108 108) u123 123),Z4081,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z2954 57),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z936,Z3875,Z936,Z936⟩,⟨(R u115 Z1808 115),Z3995,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨Z2325,(R Z4105 u112 112),Z2325,Z2325⟩⟩,⟨⟨(R u65 Z446 65),(R Z3232 u64 64),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1129,(R (R Z3922 u76 76) u84 84),Z1129,Z1129⟩,⟨(R u101 Z1934 101),(R (R Z4017 u84 84) u90 90),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R (R Z2432 u112 112) u127 127),(R Z4132 u127 127),(R (R Z2432 u112 112) u127 127),(R (R Z2432 u112 112) u127 127)⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z3519,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R Z1314 u28 28),(R Z3944 u90 90),(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨(R u121 Z2093 121),(R Z4042 u90 90),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R (R u115 Z2642 115) u116 116) u123 123),(R (R Z4167 u126 126) u127 127),(R (R (R u115 Z2642 115) u116 116) u123 123),(R (R (R u115 Z2642 115) u116 116) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u57 Z2918 57),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z3780,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,⟨Z1752,(R Z3979 u126 126),Z1752,Z1752⟩,⟨(R u44 Z2230 44),(R Z4085 u112 112),(R u44 Z2230 44),(R u44 Z2230 44)⟩⟩,⟨⟨Z161,(R u57 Z3012 57),Z161,Z161⟩,⟨(R Z962 u51 51),Z3881,(R Z962 u51 51),(R Z962 u51 51)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z3999 u112 112),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2362,(R Z4113 u127 127),Z2362,Z2362⟩⟩,⟨⟨Z471,Z3321,Z471,Z471⟩,⟨Z1189,(R Z3928 u76 76),Z1189,Z1189⟩,⟨(R u101 Z1986 101),(R (R Z4025 u84 84) u112 112),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u121 (R u115 Z2516 115) 121),(R (R Z4139 u112 112) u126 126),(R u121 (R u115 Z2516 115) 121),(R u121 (R u115 Z2516 115) 121)⟩⟩,⟨⟨(R Z586 u28 28),Z3564,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R Z1366 u28 28),Z3950,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2106 121),(R Z4051 u91 91),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u101 (R u85 Z2746 85) 101),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z723 u80 80) u94 94),Z3574,(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,⟨Z1659,(R Z3960 u127 127),Z1659,Z1659⟩,⟨(R (R Z2166 u108 108) u122 122),(R (R Z4056 u91 91) u112 112),(R (R Z2166 u108 108) u122 122),(R (R Z2166 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z2929 57),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z3833,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1761,(R Z3985 u91 91),Z1761,Z1761⟩,⟨(R u44 Z2241 44),(R Z4096 u120 120),(R u44 Z2241 44),(R u44 Z2241 44)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z3155 u126 126) u127 127),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R Z1015 u28 28),(R Z3901 u90 90),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u101 Z1890 101),Z4008,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2389,(R Z4122 u126 126),Z2389,Z2389⟩⟩,⟨⟨Z503,Z3341,Z503,Z503⟩,⟨(R u57 Z1245 57),(R Z3934 u76 76),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u101 Z1999 101),(R (R Z4034 u90 90) u91 91),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2566,(R Z4147 u127 127),Z2566,Z2566⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2798,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z774 u80 80) u95 95),Z3620,(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3967,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z4063 u91 91) u126 126),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z2951 57),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z901,Z3868,Z901,Z901⟩,⟨(R u115 Z1799 115),Z3992,(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R u101 Z2316 101),(R Z4102 u127 127),(R u101 Z2316 101),(R u101 Z2316 101)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3181 u64 64),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 Z1068 85),(R Z3919 u76 76),(R u85 Z1068 85),(R u85 Z1068 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z4014 u126 126),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2426,Z4128,Z2426,Z2426⟩⟩,⟨⟨Z522,Z3509,Z522,Z522⟩,⟨(R Z1310 u28 28),(R (R Z3939 u76 76) u127 127),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z2044,(R Z4039 u90 90),Z2044,Z2044⟩,⟨(R (R Z2591 u116 116) u122 122),(R Z4161 u127 127),(R (R Z2591 u116 116) u122 122),(R (R Z2591 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z2880 u64 64),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z830,Z3775,Z830,Z830⟩,⟨Z1712,(R Z3972 u112 112),Z1712,Z1712⟩,⟨(R u44 Z2224 44),Z4082,(R u44 Z2224 44),(R u44 Z2224 44)⟩⟩,⟨⟨Z141,(R u57 Z2955 57),Z141,Z141⟩,⟨Z941,Z3876,Z941,Z941⟩,⟨(R u115 Z1811 115),Z3996,(R u115 Z1811 115),(R u115 Z1811 115)⟩,⟨Z2329,Z4109,Z2329,Z2329⟩⟩,⟨⟨Z459,(R Z3234 u64 64),Z459,Z459⟩,⟨(R u21 Z1130 21),(R (R Z3923 u76 76) u90 90),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R u101 Z1936 101),(R (R Z4018 u84 84) u91 91),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R (R Z2433 u112 112) u127 127),(R Z4133 u112 112),(R (R Z2433 u112 112) u127 127),(R (R Z2433 u112 112) u127 127)⟩⟩,⟨⟨(R (R Z561 u76 76) u91 91),Z3521,(R (R Z561 u76 76) u91 91),(R (R Z561 u76 76) u91 91)⟩,⟨(R Z1363 u28 28),(R Z3945 u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2096 121),(R (R Z4046 u90 90) u120 120),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R (R (R u115 Z2644 115) u116 116) u123 123)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u57 Z2919 57),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z3783,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1753,(R Z3980 u127 127),Z1753,Z1753⟩,⟨(R u44 Z2232 44),(R Z4086 u112 112),(R u44 Z2232 44),(R u44 Z2232 44)⟩⟩,⟨⟨Z174,Z3105,Z174,Z174⟩,⟨(R (R Z983 u84 84) u91 91),Z3882,(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z4000 u112 112),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2373,Z4114,Z2373,Z2373⟩⟩,⟨⟨Z473,Z3322,Z473,Z473⟩,⟨Z1195,(R Z3929 u76 76),Z1195,Z1195⟩,⟨(R u101 Z1987 101),(R Z4028 u84 84),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2541,(R (R Z4140 u112 112) u127 127),Z2541,Z2541⟩⟩,⟨⟨Z645,Z3566,Z645,Z645⟩,⟨Z1507,Z3951,Z1507,Z1507⟩,⟨(R u121 Z2109 121),(R Z4052 u91 91),(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z2666⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1558029 ok1558029)
